#!/usr/bin/env python3
"""Small, deterministic cross-checks for the C300 search and its data.
Research direction: Steve Altes and Remy Altes. Tests: Perplexity Computer.
"""
import argparse
import csv
import hashlib
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

from audit import N, decode_file, inspect, reconstruct, require

STEMS = (("reference", "Reference"), ("CageB", "CageB"), ("CageC", "CageC"), ("CageD", "CageD"))
WIENER = (601331, 572443, 554796, 528848)
ALL_STEMS = STEMS + (("Control", "Control"),)
PROFILE_PAIRS = {
    "reference": [(136,139)], "CageB": [(93,295),(97,299)],
    "CageC": [(141,149)], "CageD": [(145,148)], "Control": []
}
ROOT = Path("results")


def examples():
    seen = set()
    for (name, module), index in zip(ALL_STEMS, WIENER + (601076,)):
        t = ROOT / (name + ".tri")
        directory = ROOT / name
        g, faces = reconstruct(decode_file(t))
        require(g == decode_file(directory / "adjacency.txt"), "adjacency changed")
        require(faces == decode_file(directory / "faces.txt"), "faces changed")
        stats, _, _, _, d = inspect(decode_file(t), double=False)
        with (directory / "distances.csv").open() as f:
            require(d == [list(map(int, r)) for r in csv.reader(f)], "distances changed")
        totals = list(map(sum, d))
        with (directory / "transmissions.csv").open() as f:
            table = list(csv.DictReader(f))
        require(len(table) == N, "missing transmission")
        for v, r in enumerate(table):
            expected = [v, totals[v], totals.count(totals[v]), max(d[v])]
            require(list(map(int, r.values())) == expected, "incorrect vertex data")
        expected = 286 if name == "Control" else 288
        require(len(set(totals)) == expected and sum(totals) == 2*index, "wrong complexity or index")
        # Layer counts, independently of the Coq permutation of distance rows.
        layers = [Counter(row) for row in d]
        twins = [(i,j) for i in range(N) for j in range(i+1,N)
                 if totals[i] == totals[j] and layers[i] == layers[j]]
        require(twins == PROFILE_PAIRS[name], "changed distance-profile pairs")
        if name != "Control":
            seen.add(index)
            tags = {(totals[i], frozenset(totals[y] for y in g[i])) for i in range(N)}
            require(len(tags) == N, "ambiguous neighbor signature")
        else:
            require(len({sum(x*x for x in row) for row in d}) == N, "squared-sum collision")
        print(module, "score", expected, "W", index, "diameter", stats["diameter"],
              "equal unordered pairs", stats["equal_pairs"], "equal profiles", twins)
    require(len(seen) == 4, "not four distinct invariants")
    tri = decode_file(ROOT / "reference.tri")
    cases = [tri[1:], [tri[0]]+tri[0:-1], [[0, 0, 1]]+tri[1:],
             [tri[0][::-1]]+tri[1:], [[-1, 1, 9]]+tri[1:], [[152, 1, 9]]+tri[1:]]
    for bad in cases:
        try:
            reconstruct(bad)
        except ValueError:
            pass
        else:
            raise AssertionError("corrupted mesh accepted")
    print("Rejected all six deliberately damaged meshes.")


def logs():
    # Check the summaries without trusting or needing a giant raw key file.
    book = ROOT / "search"
    expected = json.loads((book / "overview.json").read_text())
    h, phases, rechecks, records = Counter(), 0, 0, 0
    for f in sorted((book / "logs").glob("*.log")):
        lines = f.read_text().splitlines()
        head, tail = lines[0].split(), lines[-1].split()
        require(tail[0] == "done", "incomplete phase")
        hs = Counter(dict(tuple(map(int, t.split(":"))) for t in lines[-2].split()[1:]))
        require(sum(hs.values()) == int(tail[4]) and max(hs) == int(tail[10]), "damaged phase")
        require(int(tail[4])+int(tail[6]) == int(head[12]), "wrong subtotal")
        h.update(hs)
        rechecks += int(tail[8])
        records += sum(line.startswith("record ") for line in lines)
        phases += 1
    with (book / "histogram.csv").open() as f:
        table = {int(r["score"]): int(r["presentations"]) for r in csv.DictReader(f)}
    require(all(h[i] == table[i] for i in range(N+1)), "wrong merged histogram")
    require(phases == expected["phases"] and sum(h.values()) == expected["presentations"]
            and rechecks == expected["cpp_bfs_rechecks"] and records == expected["record_events"]
            and h[300] == 0 and max(h) == 288 and h[288] == 71, "wrong campaign summary")
    by_name = {letter: reconstruct(decode_file(ROOT / (name+".tri")))[0]
               for letter, (name, _) in zip("ABCD", STEMS)}
    indexes = {}
    with (book / "peak_bijections.csv").open() as f:
        for row in csv.DictReader(f):
            key = (row["phase"], int(row["trial"]))
            require(key not in indexes, "duplicated peak key")
            indexes[key] = row
    classes = Counter()
    for f in (book / "logs").glob("*.peaks"):
        rows = decode_file(f)
        require(len(rows) % (N+1) == 0, "bad block size")
        for start in range(0, len(rows), N+1):
            trial, inner, left, right, score = rows[start]
            record = indexes.pop((f.stem, trial))
            require([int(record[h]) for h in ("inner","left","right","score")] ==
                    [inner,left,right,score], "wrong record ID")
            perm = [int(record[f"image_{i}"]) for i in range(N)]
            require(sorted(perm) == list(range(N)), "non-bijective")
            g = reconstruct(rows[start+1:start+1+N])[0]
            ref = by_name[record["cage"]]
            require(all(sorted(perm[j] for j in g[i]) == ref[perm[i]] for i in range(N)),
                    "not an isomorphism")
            classes[record["cage"]] += 1
    require(not indexes and classes == expected["peak_classes"] and sum(classes.values()) == h[288],
            "peak metadata mismatch")
    print("Verified 71 peak bijections and merged", phases, "logs:", sum(h.values()), "presentations.")


def compare_scanners(exe, scalar, root):
    import numpy as np
    from campaign import jobs, read_log, run
    wanted = {("full300", 9, 3), ("full300", 9, 2), ("full300", 10, 2),
              ("cone300", 14, 2), ("cone300", 15, 2)}
    for q in jobs():
        if q[:3] not in wanted:
            continue
        hist, all_keys = Counter(), []
        for phase in (0, 1, 2):
            p = root / f"p{phase}"
            run(exe, q, phase, p)
            row, partial, _ = read_log(p, q, phase)
            keys = np.fromfile(p.with_suffix(".u64"), dtype=np.uint64)
            if phase < 2:
                if row["scored"]:
                    saved = ROOT / "search" / "logs" / f"{q[0]}_{q[1]}-{q[2]}_{phase}.log"
                    require(saved.read_bytes() == p.with_suffix(".log").read_bytes(), "log changed")
                hist.update(partial)
                all_keys.append(keys)
            else:
                require(hist == partial, "direct and split-phase histograms disagree")
                require(np.array_equal(np.sort(np.concatenate(all_keys)), np.sort(keys)),
                        "direct and split-phase fingerprints disagree")
                if q[:3] in (("full300", 9, 3), ("full300", 9, 2)):
                    run(scalar, q, 2, root / "scalar")
                    require((root / "scalar.u64").read_bytes() == p.with_suffix(".u64").read_bytes(),
                            "scalar/vector mismatch")
        print("Cross-checked", q[:3], sum(hist.values()), "pairs.")


def regen(exe, root):
    from audit import formal_source, export
    from cohort import build
    raw = subprocess.check_output([str(exe), "--caps93"])
    require(raw == Path("samples/caps93.json").read_bytes(), "cap banks changed")
    build(json.loads(raw), root, root / "Batch.v")
    for file in ["reference.tri", "Control.tri", "family.json", "family.csv", "family_scores.csv",
                 "isomorphisms.csv", "Batch.v"]:
        require((root / file).read_bytes() ==
                (Path(file) if file.endswith(".v") else ROOT / file).read_bytes(), f"changed: {file}")
    for name, module in ALL_STEMS:
        p = ROOT / (name+".tri")
        bundle = inspect(decode_file(p), all_pairs=True)
        bundle[0]["tri_sha256"] = hashlib.sha256(p.read_bytes()).hexdigest()
        export(root / name, bundle)
        for f in (root / name).iterdir():
            require(f.read_bytes() == (ROOT / name / f.name).read_bytes(), f"changed: {f}")
        require(formal_source(*bundle) == Path(module+".v").read_text(), "Coq instance mismatch")
    print("Regenerated five audits, product certificates and family tables byte for byte.")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--scanners", action="store_true")
    p.add_argument("--regen", action="store_true")
    p.add_argument("--exe", type=Path, default=Path("search"))
    p.add_argument("--scalar", type=Path, default=Path("search_scalar"))
    args = p.parse_args()
    examples()
    logs()
    with tempfile.TemporaryDirectory() as tmp:
        if args.scanners:
            compare_scanners(args.exe.resolve(), args.scalar.resolve(), Path(tmp))
        if args.regen:
            regen(args.exe.resolve(), Path(tmp))
