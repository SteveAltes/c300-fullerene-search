#!/usr/bin/env python3
"""Optional NetworkX check from adjacency alone, plus a graph6 round trip.
Direction: Steve Altes and Remy Altes. Code and tests: Perplexity Computer.
"""
from collections import Counter
from pathlib import Path
import argparse
import csv
import networkx as nx

STEMS = ("reference", "CageB", "CageC", "CageD", "Control")
ARCHIVE = Path("results/cages.g6")


def need(test, msg):
    if not test:
        raise ValueError(msg)


def cycle_edges(face):
    return frozenset(tuple(sorted((u, v))) for u, v in zip(face, face[1:] + face[:1]))


def check(stem):
    directory = Path("results") / stem
    rows = (directory / "adjacency.txt").read_text().splitlines()
    graph = nx.Graph()
    graph.add_nodes_from(range(300))
    arcs = [(v, int(w)) for v, row in enumerate(rows) for w in row.split()]
    need(len(rows) == 300 and len(arcs) == len(set(arcs)) == 900, "wrong row data")
    graph.add_edges_from(arcs)
    need(len(graph) == 300 and graph.number_of_edges() == 450 and
         nx.number_of_selfloops(graph) == 0 and set(dict(graph.degree).values()) == {3},
         "not simple cubic")
    kappa = nx.node_connectivity(graph)
    need(kappa == 3, "vertex connectivity failed")
    # Derive a new embedding without reading the proposed faces or dual.
    planar, embedding = nx.check_planarity(graph)
    need(planar, "not planar")
    embedding.check_structure()
    used, faces = set(), []
    for u, v in arcs:
        if (u, v) not in used:
            faces.append(embedding.traverse_face(u, v, used))
    need(used == set(arcs) and Counter(map(len, faces)) == {5: 12, 6: 140}
         and all(len(set(f)) == len(f) for f in faces), "bad facial structure")
    proposed = [list(map(int, line.split())) for line in
                (directory / "faces.txt").read_text().splitlines()]
    need(Counter(map(cycle_edges, faces)) == Counter(map(cycle_edges, proposed)),
         "reconstructed faces disagree up to cyclic order and reversal")
    full = dict(nx.all_pairs_shortest_path_length(graph))
    with (directory / "distances.csv").open() as f:
        matrix = [list(map(int, r)) for r in csv.reader(f)]
    need(len(matrix) == 300 and
         all([full[i][j] for j in range(300)] == matrix[i] for i in range(300)),
         "distance matrix mismatch")
    totals = [sum(full[i].values()) for i in range(300)]
    need(len(set(totals)) == (286 if stem == "Control" else 288), "unexpected score")
    b = nx.to_graph6_bytes(graph, nodes=list(range(300)), header=False)
    back = nx.from_graph6_bytes(b.strip())
    need(nx.utils.graphs_equal(graph, back), "graph6 changed a labeled edge")
    print(stem, "planar, connectivity", kappa, "12 pentagons, 140 hexagons,",
          "all faces and 90000 distances agree, score", len(set(totals)),
          "W", sum(totals)//2)
    return b


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="rebuild results/cages.g6")
    args = parser.parse_args()
    print("NetworkX", nx.__version__)
    data = b"".join(check(stem) for stem in STEMS)
    if args.export:
        ARCHIVE.write_bytes(data)
    need(ARCHIVE.read_bytes() == data, "graph6 archive mismatch")
    print("Five labeled graph6 round trips and archive comparison passed.")
