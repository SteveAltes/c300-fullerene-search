#!/usr/bin/env python3
"""Read just a neighbor list. No search code, Coq, graph library or NumPy.
Research direction: Steve Altes and Remy Altes. Code: Perplexity Computer.
"""
from collections import Counter
from pathlib import Path
import sys


def check(path):
    # Row i names the three neighbors of vertex i. Work with sets of newly
    # reached vertices at each radius rather than a stored distance matrix.
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    vertices = set(range(300))
    if len(rows) != 300:
        raise ValueError("expected 300 rows")
    for v, row in enumerate(rows):
        if len(row) != 3 or len(set(row)) != 3 or v in row or not set(row) <= vertices:
            raise ValueError(f"invalid row {v}")
        if any(v not in rows[w] for w in row):
            raise ValueError(f"edge not reciprocated at {v}")
    layers, totals, squares = [], [], []
    for v in range(300):
        reached, front, sizes = set(), {v}, []
        while front:
            sizes.append(len(front))
            reached.update(front)
            front = {w for u in front for w in rows[u]} - reached
        if reached != vertices:
            raise ValueError("disconnected")
        layers.append(tuple(sizes))
        totals.append(sum(r*c for r, c in enumerate(sizes)))
        squares.append(sum(r*r*c for r, c in enumerate(sizes)))
    groups = Counter(totals)
    print(path.parent.name, "ordinary", len(groups), "W", sum(totals)//2,
          "profiles", len(set(layers)), "squared", len(set(squares)))
    print("  value multiplicities:", dict(sorted(Counter(groups.values()).items())))
    print("  identical profiles:", [(i, j) for i in range(300)
                                     for j in range(i+1, 300) if layers[i] == layers[j]])
    if len(groups) < 300:
        k = min(t for t in groups if groups[t] > 1)
        print("  tie:", k, "at", [v for v in range(300) if totals[v] == k])


if __name__ == "__main__":
    files = [Path(s) for s in sys.argv[1:]] or [
        Path("results", name, "adjacency.txt")
        for name in ("reference", "CageB", "CageC", "CageD", "Control")]
    for f in files:
        check(f)
