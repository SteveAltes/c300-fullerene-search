#!/usr/bin/env python3
"""Replay the bounded search or reduce its two complementary sets of logs.

Direction: Steve Altes and Remy Altes. Code and self-review: Perplexity Computer.
"""
import argparse
import csv
import hashlib
import json
import shutil
import subprocess
from collections import Counter
from pathlib import Path

import numpy as np

from audit import N, decode_file, inspect, require
from cohort import isomorphism, rotation


def jobs():
    # Parameters are ordered as group, k, m, anchor, lo, hi, cone.
    for k in range(6, 15):
        for m in range(2 if k == 14 else 0, min(k-5, 4)):
            yield "full300", k, m, 1, 1, 108, 0
    for k in range(7, 13):
        for m in range(3 if k == 12 else 2, k//2 + 1):
            yield "mid300", k, m, 0, 45, 50, 0
    for k in range(14, 17):
        for m in range(1, k//2 + 1):
            yield "cone300", k, m, 0, 1, (152-k)//2, 1


def prefix(root, job, phase):
    group, k, m, *_ = job
    return (root if not phase else root / "comp300") / group / f"{k}-{m}"


def run(executable, job, phase, path):
    _, k, m, a, lo, hi, cone = job
    path.parent.mkdir(exist_ok=True, parents=True)
    cmd = [executable, k, m, path, a, lo, hi, 1, 1, cone, phase]
    print(" ".join(map(str, cmd)), flush=True)
    with path.with_suffix(".log").open("w") as out:
        subprocess.run(list(map(str, cmd)), stdout=out, check=True)


def read_log(path, job, phase):
    group, k, m, a, lo, hi, cone = job
    lines = path.with_suffix(".log").read_text().splitlines()
    require(len(lines) >= 3, f"incomplete: {path}")
    head, final = lines[0].split(), lines[-1].split()
    require(head[:8] == f"seam {k} {m} anchor {a} range {lo} {hi}".split(), "wrong grid")
    require(("cone" in head) == bool(cone), "wrong cap type")
    require(("complement" in head) == (phase == 1) and ("direct" in head) == (phase == 2),
            "wrong phase")
    require(final[:3] == ["done", str(k), str(m)], f"unfinished log: {path}")
    pairs = int(head[head.index("pairs")+1])
    scored, skipped, bfs, top, w, diameter = [int(final[t]) for t in (4, 6, 8, 10, 12, 14)]
    require(scored+skipped == pairs, "missing pairs")
    require(lines[-2].startswith("hist"), "missing histogram")
    hist = Counter(dict(tuple(map(int, p.split(":"))) for p in lines[-2].split()[1:]))
    require(sum(hist.values()) == scored and max(hist, default=-1) == top, "histogram")
    require(path.with_suffix(".u64").stat().st_size == 8*scored, "fingerprint length")
    sizes, old, omissions = {}, 0, 0
    for line in lines:
        if not line.startswith("size "):
            continue
        row = line.split()
        i, l, r = int(row[1]), int(row[3]), int(row[4])
        found, missed = int(row[row.index("done")+1]), int(row[row.index("skipped")+1])
        require(i not in sizes and found-old + missed-omissions == l*r, "size subtotal")
        sizes[i] = (l, r, found-old, missed-omissions)
        old, omissions = found, missed
    require((old, omissions) == (scored, skipped), "missing size group")
    return dict(group=group, k=k, m=m, anchor=a, lo=lo, hi=hi, cone=cone, phase=phase,
                pairs=pairs, scored=scored, skipped=skipped, bfs=bfs, top=top, wiener=w,
                diameter=diameter, left_size=int(final[16]), left=int(final[17]),
                right=int(final[18])), hist, sizes


def write_csv(path, data):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(data[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(data)


def mix(t):
    mask = (1 << 64) - 1
    x = t + 42
    x = ((x ^ (x >> 30)) * 0xbf58476d1ce4e5b9) & mask
    x = ((x ^ (x >> 27)) * 0x94d049bb133111eb) & mask
    return x ^ (x >> 31)


def signature(ts):
    return sum(map(mix, ts)) % (1 << 64)


def unique_inplace(keys):
    if not len(keys):
        return 0
    keys.sort()
    return int(1 + np.count_nonzero(keys[1:] != keys[:-1]))


def reference_set():
    refs = {}
    for label, name in zip("ABCD", ("reference", "CageB", "CageC", "CageD")):
        tris = decode_file(Path("results", name+".tri"))
        st, _, _, _, d = inspect(tris)
        require(st["distinct_transmissions"] == 288, f"changed certificate {name}")
        ts = list(map(sum, d))
        refs[tuple(sorted(ts))] = (label, (rotation(tris), ts))
    require(len(refs) == 4, "certificate invariants")
    return refs


def check_peaks(path, label, hist, keys, out, refs):
    n = sum(v for k, v in hist.items() if k >= 288)
    if not n:
        return []
    peakfile = path.with_suffix(".peaks")
    shutil.copyfile(peakfile, out / (label+".peaks"))
    lines = peakfile.read_text().splitlines()
    require(len(lines) == n*(N+1), "wrong number of high-score records")
    rows = []
    prev = 0
    for offset in range(0, len(lines), N+1):
        trial, i, l, r, count = map(int, lines[offset].split())
        require(prev < trial <= len(keys), "invalid high-score index")
        prev = trial
        tri = [list(map(int, line.split())) for line in lines[offset+1:offset+1+N]]
        st, _, _, _, d = inspect(tri)
        ts = list(map(sum, d))
        require(count == len(set(ts)) and keys[trial-1] == signature(ts), "high score mismatch")
        sig = tuple(sorted(ts))
        require(sig in refs, "new high-scoring class: inspect and certify it")
        name, ref = refs[sig]
        perm = isomorphism((rotation(tri), ts), ref)
        row = dict(phase=label, trial=trial, inner=i, left=l, right=r, score=count,
                   cage=name, wiener=st["wiener_index"])
        row.update({f"image_{v}": p for v, p in enumerate(perm)})
        rows.append(row)
    return rows


def reduce(root, out):
    logdir = out / "logs"
    logdir.mkdir(parents=True, exist_ok=True)
    total = sum(read_log(prefix(root, q, 0), q, 0)[0]["pairs"] for q in jobs())
    keys = np.empty(total, dtype=np.uint64)
    phases, runs, hist, pos = [], [], Counter(), 0
    refs, peaks = reference_set(), []
    for job in jobs():
        group, k, m, a, lo, hi, cone = job
        begin = pos
        results = Counter()
        r1, _, sizes = read_log(prefix(root, job, 0), job, 0)
        require(r1["pairs"] > 0, "no pairs")
        for phase in range(1 + (r1["skipped"] > 0)):
            path = prefix(root, job, phase)
            row, hh, groups = read_log(path, job, phase)
            if phase == 1:
                require({i: (l, r, y, x) for i, (l, r, x, y) in groups.items()} == sizes,
                        "passes not complementary by size")
            n = row["scored"]
            require(n > 0, "empty pass")
            data = keys[pos:pos+n]
            data[:] = np.memmap(path.with_suffix(".u64"), mode="r", dtype=np.uint64)
            row["fingerprint_sha256_le"] = hashlib.sha256(data.astype("<u8", copy=False)).hexdigest()
            label = f"{group}_{k}-{m}_{phase}"
            peaks.extend(check_peaks(path, label, hh, data, logdir, refs))
            for suffix in (".log", ".tri"):
                shutil.copyfile(path.with_suffix(suffix), logdir / (label+suffix))
            # Independently reconstruct and check every saved phase winner,
            # not merely the highest one across the campaign.
            audit, _, _, _, d = inspect(decode_file(path.with_suffix(".tri")))
            ts = [sum(r) for r in d]
            require((len(set(ts)), audit["wiener_index"], audit["diameter"]) ==
                    (row["top"], row["wiener"], row["diameter"]), f"record mismatch: {label}")
            records = [x.split() for x in path.with_suffix(".log").read_text().splitlines()
                       if x.startswith("record ")]
            row["records"] = len(records)
            require(data[int(records[-1][3])-1] == signature(ts), "misplaced winner")
            if (group, k, m, phase) == ("full300", 9, 3, 0):
                with Path("results/family_scores.csv").open() as f:
                    check = np.array([signature(list(map(int, t))) for t in list(csv.reader(f))[1:]],
                                     dtype=np.uint64)
                require(np.array_equal(data, check), "family fingerprint mismatch")
                expected = json.loads(Path("results/family.json").read_text())
                require({int(x): y for x, y in expected["histogram"].items()} == hh,
                        "family score histogram mismatch")
            results.update(hh)
            phases.append(row)
            pos += n
        require(pos-begin == r1["pairs"], "coverage mismatch")
        distinct = unique_inplace(keys[begin:pos])
        runs.append(dict(group=group, k=k, m=m, anchor=a, lo=lo, hi=hi, cone=cone,
                         presentations=pos-begin, fast=r1["scored"], direct=r1["skipped"],
                         fingerprints=distinct, best=max(results), at_best=results[max(results)]))
        hist.update(results)
    require(total == pos == sum(hist.values()), "total mismatch")
    best = max(hist)
    overview = dict(jobs=len(runs), phases=len(phases), presentations=pos,
                    scored_by_profiles=sum(x["fast"] for x in runs),
                    scored_by_closed_neighborhoods=sum(x["direct"] for x in runs),
                    unscored_presentations=total-pos,
                    global_distinct_multiset_fingerprints=unique_inplace(keys),
                    best_distinct_transmissions=best, presentations_at_best=hist[best],
                    peak_classes=dict(sorted(Counter(r["cage"] for r in peaks).items())),
                    presentations_at_300=hist[300], record_events=sum(x["records"] for x in phases),
                    cpp_bfs_rechecks=sum(x["bfs"] for x in phases),
                    independently_audited_phase_winners=len(phases))
    for group in ("full300", "mid300", "cone300"):
        rs = [r for r in runs if r["group"] == group]
        overview[group] = dict(jobs=len(rs), presentations=sum(r["presentations"] for r in rs),
                               best=max(r["best"] for r in rs))
    write_csv(out / "jobs.csv", runs)
    write_csv(out / "phases.csv", phases)
    write_csv(out / "peak_bijections.csv", peaks)
    write_csv(out / "histogram.csv", [dict(score=t, presentations=hist[t]) for t in range(301)])
    report = json.dumps(overview, indent=2)
    (out / "overview.json").write_text(report + "\n")
    print(report)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=Path("scratch"))
    p.add_argument("--out", type=Path, default=Path("replay"))
    p.add_argument("--exe", type=Path, default=Path("search"))
    p.add_argument("--reduce-only", action="store_true", help="use an existing campaign")
    p.add_argument("--list", action="store_true", help="show the exact job grid")
    args = p.parse_args()
    if args.list:
        for job in jobs():
            print(*job)
        return
    if not args.reduce_only:
        for job in jobs():
            path = prefix(args.root, job, 0)
            run(args.exe.resolve(), job, 0, path)
            if read_log(path, job, 0)[0]["skipped"]:
                run(args.exe.resolve(), job, 1, prefix(args.root, job, 1))
    reduce(args.root, args.out)


if __name__ == "__main__":
    main()
