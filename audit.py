#!/usr/bin/env python3
"""Audit a 300-vertex cage without the C++ generator or its distance cache.

Research direction: Steve Altes and Remy Altes.
Design, implementation, computation and self-review: Perplexity Computer.
"""
import argparse
import csv
import hashlib
import json
from collections import Counter, defaultdict, deque
from itertools import combinations, pairwise
from pathlib import Path

N, F = 300, 152


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cycle(p):
    return pairwise([*p, p[0]])


def orbit(step):
    """The directed link must be one cycle, not several disjoint ones."""
    start = min(step)
    v, res, seen = start, [], set()
    while v not in seen:
        require(v in step, "open link")
        seen.add(v)
        res.append(v)
        v = step[v]
    require(v == start and seen == set(step), "link is not a single cycle")
    return res


def reconstruct(triangles):
    require(len(triangles) == N, "wrong number of triangles")
    incident = {}
    links = [dict() for _ in range(F)]
    seen = set()
    for i, t in enumerate(triangles):
        require(len(t) == len(set(t)) == 3 and 0 <= min(t) <= max(t) < F,
                "invalid triangle")
        key = frozenset(t)
        require(key not in seen, "repeated triangle")
        seen.add(key)
        for j, a in enumerate(t):
            b, c = t[(j+1) % 3], t[(j+2) % 3]
            require((a, b) not in incident, "repeated directed dual edge")
            incident[a, b] = i
            links[a][b] = c
    require(all((b, a) in incident for a, b in incident), "unpaired dual edge")
    require(Counter(map(len, links)) == {5: 12, 6: 140}, "bad face sizes")

    # Reconstruct faces by walking around the vertices of the dual.
    faces = [[incident[a, b] for b in orbit(link)] for a, link in enumerate(links)]
    darts = Counter(d for face in faces for d in cycle(face))
    require(len(darts) == 900 and set(darts.values()) == {1}, "bad face darts")
    edges = {(incident[a, b], incident[b, a]) for a, b in incident}
    require(edges == set(darts), "dual and face descriptions disagree")
    g = [[] for _ in range(N)]
    for u, v in edges:
        require(u != v and (v, u) in edges, "loop or one-way edge")
        g[u].append(v)
    for ns in g:
        require(len(set(ns)) == len(ns) == 3, "not cubic and simple")
        ns.sort()
    require(N - len(darts)//2 + len(faces) == 2, "wrong Euler characteristic")
    require(all(len(set(f)) == len(f) for f in faces), "non-simple face")
    return g, faces


def rings_for_detours(g, faces):
    # The three faces incident at v give a cycle in G-v through all its
    # neighbors. Coq checks the actual paths, not this construction.
    steps = [dict() for _ in g]
    for face in faces:
        for x in face:
            for a, b in cycle(face):
                if x not in (a, b):
                    require(a not in steps[x], "non-simple ring")
                    steps[x][a] = b
    rings = [orbit(s) for s in steps]
    for x, r in enumerate(rings):
        require(x not in r and set(g[x]) <= set(r), "bad bypass")
        require(all(v in g[u] for u, v in cycle(r)), "not a bypass cycle")
    return rings


def distances(g, s):
    d = [-1] * N
    d[s] = 0
    q = deque([s])
    while q:
        v = q.popleft()
        for u in g[v]:
            if d[u] == -1:
                d[u] = d[v] + 1
                q.append(u)
    require(min(d) == 0, "disconnected")
    return d


def deletion_checks(g, all_pairs=False):
    # For every v, G-v must be connected with no articulation vertex.
    for banned in range(N):
        discovery, low = [-1] * N, [N] * N
        clock = 0

        def visit(u, parent):
            nonlocal clock
            discovery[u] = low[u] = clock
            clock += 1
            children = 0
            for v in g[u]:
                if v == banned or v == parent:
                    continue
                if discovery[v] < 0:
                    children += 1
                    visit(v, u)
                    if parent != -1 and low[v] >= discovery[u]:
                        raise ValueError(f"separating pair: {banned}, {u}")
                    low[u] = min(low[u], low[v])
                else:
                    low[u] = min(low[u], discovery[v])
            require(parent != -1 or children <= 1, "separating root")
        visit(int(banned == 0), -1)
        require(clock == N-1, "separating vertex")

    if all_pairs:
        # Separate, deliberately literal check of all 44,850 deletions.
        for a, b in combinations(range(N), 2):
            start = next(x for x in range(3) if x not in (a, b))
            seen = bytearray(N)
            seen[a] = seen[b] = seen[start] = 1
            todo = [start]
            for u in todo:
                for v in g[u]:
                    if not seen[v]:
                        seen[v] = 1
                        todo.append(v)
            require(len(todo) == N-2, f"disconnected after removing {a}, {b}")


def floyd(g, d):
    import numpy as np
    # No infinities or floating point: every possible finite shortest
    # distance is below 300. The largest candidate addition is 600.
    a = np.full((N, N), N, dtype=np.int32)
    np.fill_diagonal(a, 0)
    for x, ys in enumerate(g):
        a[x, ys] = 1
    for k in range(N):
        np.minimum(a, a[:, k, None] + a[k, None, :], out=a)
    require(np.array_equal(a, np.asarray(d)), "Floyd-Warshall disagrees with BFS")


def inspect(triangles, *, double=True, all_pairs=False):
    g, faces = reconstruct(triangles)
    rings = rings_for_detours(g, faces)
    d = [distances(g, v) for v in range(N)]
    if double:
        floyd(g, d)
    deletion_checks(g, all_pairs)
    sums = list(map(sum, d))
    require(sum(sums) % 2 == 0, "odd total transmission")
    groups = defaultdict(list)
    for i, t in enumerate(sums):
        groups[t].append(i)
    ties = {t: groups[t] for t in sorted(groups) if len(groups[t]) > 1}
    pent = {v for v, f in enumerate(faces) if len(f) == 5}
    contacts = {tuple(sorted((x, y))) for tri in triangles for x, y in cycle(tri)
                if x in pent and y in pent}
    stats = dict(vertices=N, edges=450, pentagons=12, hexagons=140,
                 euler_characteristic=2, pentagon_adjacencies=len(contacts),
                 connected=True, articulation_checks=N,
                 explicit_pair_deletions=N*(N-1)//2 if all_pairs else 0,
                 bfs_sources=N, integer_floyd_warshall=double,
                 diameter=max(map(max, d)), wiener_index=sum(sums)//2,
                 min_transmission=min(sums), max_transmission=max(sums),
                 distinct_transmissions=len(groups), excess_vertices=N-len(groups),
                 singleton_vertices=sum(len(v) == 1 for v in groups.values()),
                 equal_pairs=sum(len(v)*(len(v)-1)//2 for v in ties.values()),
                 multiplicities=dict(sorted(Counter(map(len, groups.values())).items())),
                 ties=ties)
    return stats, g, faces, rings, d


def matrix_text(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)


def decode_file(path):
    return [list(map(int, s.split())) for s in path.read_text().splitlines()]


def nat_rows(rows):
    return "[\n " + ";\n ".join("[" + ";".join(map(str, r)) + "]" for r in rows) + "\n]"


def label_string(d):
    # Coq subtracts 48 from the character code. Only printable ASCII.
    require(0 <= min(d) <= max(d) <= 78, "distance encoding out of range")
    return '"' + ''.join(chr(48+x) for x in d) + '"'


def formal_source(stats, g, faces, rings, d):
    rows = "[\n " + ";\n ".join(map(label_string, d)) + "\n]"
    score = stats["distinct_transmissions"]
    lines = [
        "(* Generated by audit.py. Direction: Steve Altes and Remy Altes.",
        "   Computation, code and proofs: Perplexity Computer. *)",
        "From Coq Require Import List String.",
        "Require Import Certificate.",
        "Import ListNotations.",
        "Open Scope string_scope.",
        "Definition G : Graph := lookupRows " + nat_rows(g) + ".",
        "Definition Faces : list (list nat) := " + nat_rows(faces) + ".",
        "Definition Rings : Graph := lookupRows " + nat_rows(rings) + ".",
        "Definition D : Labels := unpack " + rows + ".",
        "Lemma graph_checks : cubicb G = true.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Lemma face_checks : faceb G Faces = true.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Lemma detour_checks : bypassb G Rings = true.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Lemma distance_checks : matrixb G D = true.",
        "Proof. vm_compute. reflexivity. Qed.",
        "Theorem certified_cage : Cubic G /\\ ThreeConnected G /\\ faceb G Faces = true.",
        "Proof. exact (cage_sound G D Rings Faces graph_checks distance_checks detour_checks face_checks). Qed.",
        "Theorem certified_distances : Exact G D.",
        "Proof. exact (matrix_sound G D graph_checks distance_checks). Qed.",
        "Theorem certified_transmissions : Transmissions G (totals D).",
        "Proof. exact (exact_totals G D certified_distances). Qed.",
        "Theorem certified_count : forall t, Transmissions G t -> complexity t = " + str(score) + ".",
        "Proof. apply (count_sound G D " + str(score) + " certified_distances). vm_compute. reflexivity. Qed.",
        "Print Assumptions certified_cage.",
        "Print Assumptions certified_distances.",
        "Print Assumptions certified_transmissions.",
        "Print Assumptions certified_count.",
    ]
    if stats["ties"]:
        val = min(stats["ties"])
        a, b = stats["ties"][val][:2]
        lines += [
            f"Theorem certified_tie : forall t, Transmissions G t -> t {a} = {val} /\\ t {b} = {val}.",
            "Proof.",
            "  intros t H. split.",
            f"  - rewrite (unique_total G t (totals D) H certified_transmissions {a} ltac:(repeat constructor)).",
            "    vm_compute. reflexivity.",
            f"  - rewrite (unique_total G t (totals D) H certified_transmissions {b} ltac:(repeat constructor)).",
            "    vm_compute. reflexivity.",
            "Qed.",
            "Theorem not_irregular : ~ Irregular G.",
            "Proof.",
            "  intros [t [H Hi]]. destruct (certified_tie t H) as [Hu Hv].",
            f"  assert ({a} = {b}) by (apply Hi; [repeat constructor | repeat constructor | now rewrite Hu, Hv]).",
            "  discriminate.",
            "Qed.",
            "Print Assumptions certified_tie.",
            "Print Assumptions not_irregular.",
        ]
    else:
        lines += [
            "Theorem is_irregular : Irregular G.",
            "Proof. apply (full_score G (totals D) certified_transmissions).",
            "  exact (certified_count (totals D) certified_transmissions). Qed.",
            "Print Assumptions is_irregular.",
        ]
    return "\n".join(lines) + "\n"


def export(folder, bundle):
    folder.mkdir(exist_ok=True, parents=True)
    stats, g, faces, _, d = bundle
    (folder / "adjacency.txt").write_text(matrix_text(g))
    (folder / "faces.txt").write_text(matrix_text(faces))
    (folder / "audit.json").write_text(json.dumps(stats, indent=2) + "\n")
    with (folder / "distances.csv").open("w", newline="") as out:
        csv.writer(out, lineterminator="\n").writerows(d)
    sums = list(map(sum, d))
    counts = Counter(sums)
    with (folder / "transmissions.csv").open("w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["vertex", "transmission", "multiplicity", "eccentricity"])
        w.writerows((i, v, counts[v], max(d[i])) for i, v in enumerate(sums))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tri", type=Path)
    parser.add_argument("--out", type=Path, help="directory for the audit outputs")
    parser.add_argument("--coq", type=Path, help="write a Coq instance here")
    parser.add_argument("--pairs", action="store_true", help="also delete each pair literally")
    parser.add_argument("--bfs-only", action="store_true", help="omit the second APSP method (NumPy)")
    args = parser.parse_args()
    bundle = inspect(decode_file(args.tri), double=not args.bfs_only, all_pairs=args.pairs)
    bundle[0]["tri_sha256"] = hashlib.sha256(args.tri.read_bytes()).hexdigest()
    if args.out:
        export(args.out, bundle)
    if args.coq:
        args.coq.write_text(formal_source(*bundle))
    print(json.dumps(bundle[0], indent=2))


if __name__ == "__main__":
    main()
