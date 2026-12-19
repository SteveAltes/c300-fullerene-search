# A search for transmission-irregular fullerenes on 300 vertices

[Read the paper](research-note.md) · [One-page summary](C300-executive-summary.md) · [LaTeX](research-note.tex) · [Download the full package](C300-Fullerene-Search.zip?raw=1) · [Formal checks](kernel.log) · [Self-review](REVIEW.md) · [AI disclosure](AI-Disclosure.md)

## Executive summary

**No solution was found.** Four genuinely different cages tied for the best score: 288 distinct distance sums, not the required 300. This establishes that the maximum is at least 288. It does not show that 288 is optimal or that a perfect cage is impossible.

### What the puzzle asks

Imagine a hollow soccer ball with 300 corners, three edges meeting at each corner, and only pentagons and hexagons. From one corner, count the fewest edges needed to reach each of the other 299 corners and add those numbers. Can every starting corner get a different total? [Dobrynin and Vesnin](https://arxiv.org/html/2107.10105) report no such fullerene through 232 vertices and suggest trying 300 to 400.

### What the certificates show

- **Four different cages:** Coq verified the finite graph data, distances, scores and pairwise differences. In cage B, 276 corners have a total to themselves and the remaining 24 form 12 tied pairs. A standard [rotation-system argument](https://arxiv.org/html/2411.07347v4) connects the checked face lists to a sphere outside Coq.
- **Two reasons for a tie:** None of the four has a nontrivial symmetry. Yet each has two corners with identical lists of distances after sorting. A fifth cage has 300 different lists, but some still add to the same total. In one pair, canceling the common distances leaves just $17+18=16+19$.
- **A definite rejection:** Coq checked a tied pair for every one of 483 specified cap combinations. A clean replay of all 17 proof modules reported no axioms. This does not certify the wider search.

### How far the search went

The programs scored 90,168,040 combinations, including repeats. The 36,419,271 different fingerprints give a lower bound on the number of different graphs represented if construction and scoring are correct. Even without repeats the search would cover less than 1% of the [9,332,065,811 fullerenes at this size](https://houseofgraphs.org/meta-directory/fullerenes).

### Questions for a reviewer

Can another program reproduce the four scores from the neighbor lists? Has a bound of 288 or higher already been recorded? Can a generator that does not require the same short seam find a graph above 288?

**Assessment:** A reproducible partial result, not a solution or a record claim. No independent human review has occurred, and Google Scholar was not searched.

Research direction: Steve Altes and Remy Altes. Mathematics, code, computations, proofs, writing and initial review: Perplexity Computer. December 18, 2026.

## What was checked

The transmission of a vertex is the sum of its shortest-path distances to all vertices, counting one edge as one step. A graph is transmission-irregular if every vertex has a different sum. This is the ordinary Wiener complexity question in [Dobrynin and Vesnin, Problem 1](https://www.mdpi.com/2227-7390/7/11/1071/), not the variant that squares the distances. Their [follow-up](https://arxiv.org/html/2107.10105) motivates trying this size without predicting that size 300 must work.

| Claim | Evidence and scope |
|---|---|
| Four different cages have complexity 288 | [`Four.four_examples`](Four.v#L69) proves the finite graph, face, distance, count and nonisomorphism statements. An ordinary rotation-system argument gives the spherical embedding. |
| These four graphs have no nonidentity automorphism | [`Rigidity.all_rigid`](Rigidity.v#L63) proves this using the transmissions at each vertex and its neighbors. |
| At least one pair in each has matching distance lists after sorting | [`Profiles.peak_profile_ties`](Profiles.v#L70) and `Profiles.every_weight_tied`. Any common natural-number weight function of distance leaves such a tie. |
| A fifth graph separates all vertices by squared distances, not ordinary distances | [`Contrast.control_contrast`](Contrast.v#L44) and `Contrast.control_squares`. The graph is number 70 in the formal family. |
| Every one of 483 specified products fails the ordinary test | [`Batch.family_size` and `Batch.family_rejected`](Batch.v#L895). Coq constructs the products from the encoded banks, checks the two proposed rows in each and proves a tie. |
| Those 483 presentations represent exactly 438 graphs up to isomorphism | Computational check of whole transmission multisets and 45 explicit vertex bijections, not a Coq theorem. |
| 90,168,040 presentations scored, none above 288 | [C++ search](search.cpp) with separate [Python checks](tests.py), **not** a Coq proof of all trials. The 483 cases are included, not added on top. |

The graph family in Coq is the one encoded in [Batch.v](Batch.v). The wider search favors constructions with short separating seams. See the [search totals](overview.json) and [score histogram](histogram.csv). No theorem asserts completeness of cap generation, equates the C++ program with Coq, or turns a negative search result into a theorem about every 300-vertex fullerene.

## Inspect a graph in a minute

From a fresh clone, run these commands with Python 3.10 or later. No Coq installation, network access or third-party Python packages are needed for this check.

```sh
python3 unpack.py
python3 check_rows.py
python3 check_rows.py results/CageB/adjacency.txt
```

[unpack.py](unpack.py) verifies the original archive and its 298 checksums, then restores `results/` and `samples/` without replacing edited files. It is equivalent to `make data`. If you extracted the original [ZIP](C300-Fullerene-Search.zip?raw=1) instead of cloning, go to `C300-Fullerene-Search/` and skip the first command.

The [standalone check](check_rows.py) reads only the three neighbors of each vertex. It checks reciprocity and connectivity, then counts vertices at successive distances using sets. It imports neither the search engine nor its auditor. It does not test the embedding or prove the result.

For use with other graph software, [cages.g6](cages.g6) is a direct copy of `results/cages.g6`. It contains five [graph6](https://users.cecs.anu.edu.au/~bdm/data/formats.html) lines in order A, B, C, D, comparison. The optional `python3 library_check.py` test, run with NetworkX 3.7, starts with just the neighbor lists. It uses a [separate planarity algorithm](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.planarity.check_planarity.html), walks the new embedding and checks all facial cycles against the proposed ones up to rotation and reversal. It also verifies vertex connectivity, every matrix entry and all five graph6 round trips. Use `--export` only to rebuild that file.

| Graph | Directory in `results/` | Ordinary sums | Singleton values | Doubles | Triples | Quadruples | Wiener index | Diameter |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| A | `reference` | 288 | 277 | 10 | 1 | 0 | 601,331 | 36 |
| B | `CageB` | 288 | 276 | 12 | 0 | 0 | 572,443 | 35 |
| C | `CageC` | 288 | 279 | 7 | 1 | 1 | 554,796 | 33 |
| D | `CageD` | 288 | 278 | 8 | 2 | 0 | 528,848 | 31 |
| Comparison | `Control` | 286 | 273 | 12 | 1 | 0 | 601,076 | 36 |

Each multiplicity column counts values, not vertices. For instance, B has 276 vertices with a unique total and 24 vertices in 12 tied pairs. In A, vertices 142, 155 and 157 each total 3,191. None of these five graphs satisfies the isolated-pentagon rule, which is not required here.

## Replay and verification

From a GitHub checkout, `make quick` verifies and extracts the data before running the short checks. `make formal` uses the 17 Coq source files directly and does not need the ZIP. For the individual commands that read `results/` or `samples/`, run `make data` first.

The tested environment was Linux x86-64, Coq 8.20.1 with OCaml 5.4.0, g++ 15.2.0, Python 3.14.8 and NumPy 2.5.5. The Coq files use only the Coq standard library. A C++17 compiler with GCC-compatible builtins suffices for the scalar search. The default native build uses AVX-512 vector population count only when enabled by the compiler. Assertions are required.

| Command | Purpose |
|---|---|
| `sha256sum -c SHA256SUMS` | Check the GitHub edition before modifying it. The ZIP has its own manifest for the original package. |
| `make data` | Verify the original archive and supplied source copies. Restore the 269 files under `results/` and `samples/`. |
| `make quick` | Python standard library only. Check the five graphs, deliberately invalid meshes, the merged histogram and 71 saved peak maps. |
| `make -j2 formal` | Build all Coq modules in dependency order and run `coqchk -bytecode-compiler yes -o`. Use `make formal` for less simultaneous memory use. |
| `make test` | Compile native and scalar search binaries. Compare split and direct scoring on five jobs, plus scalar versus native on two. Requires NumPy. |
| `make regen` | Regenerate both cap banks, the product certificates, the graph audits and the generated Coq files in a temporary directory and compare with the distribution. Requires NumPy. |
| `make check` | Formal proof replay, scanner tests and regeneration. Excludes the large campaign. |
| `python3 campaign.py --list` | Print the entire parameter grid without searching. |
| `make campaign` | Optional large replay. Writes `scratch/` and `replay/`, scores the recorded grid, then compares the new search outputs with `results/search/`. Use a fresh directory for this run. |

No downloaded executable or precompiled proof is required. Expect many lines from `coqchk`. Look for `Modules were successfully checked` and `Axioms: <none>` at the end. The [saved kernel check excerpts](kernel.log) are evidence of the run, not substitutes for replay. The full campaign needs about 721 MB for fingerprint data alone, further space for other outputs and several GB of available RAM. Use the supplied grid rather than assuming arbitrary larger jobs will fit.

### A single certified example

These commands are intended for a fresh checkout with `make data` already run. The two comparisons check that the independent mesh audit reproduces the distributed graph data and the concrete Coq definitions:

```sh
coqc Certificate.v
python3 audit.py results/CageB.tri --pairs --out demo --coq Demo.v
diff -r results/CageB demo
cmp Demo.v CageB.v
coqc Demo.v
coqchk -bytecode-compiler yes -o Certificate Demo
```

For a new 300-triangle file, replace the input and omit the two comparisons. A candidate with no ordinary tie causes `audit.py` to generate an `is_irregular` theorem using `Certificate.full_score`. A losing candidate instead gets a specific tie and a `not_irregular` theorem. In either case, the graph and distances are checked from the concrete definitions, not by importing the program's verdict. The printable row encoding supports distances 0 through 78 and rejects larger entries rather than truncating them.

### A small search

The following example uses the restored cap banks. It compares the generated graph and product witnesses with the distributed data.

```sh
make search
./search 9 3 demo93 1 1 108 1 1 0 0
./search --caps93 | cmp - samples/caps93.json
python3 cohort.py --out rebuilt --coq RebuiltBatch.v
cmp RebuiltBatch.v Batch.v
cmp rebuilt/reference.tri results/reference.tri
cmp demo93.tri results/reference.tri
```

The positional arguments are `k m output_prefix anchor lo hi detail signatures cone phase`. Phase 0 uses compatible cap metrics, 1 handles the complement, and 2 scores every pair by closed-neighborhood iteration. Phase 0 alone does not generally cover a job. In the 9,3 anchored job all 483 products are compatible. The two banks are exported before that test.

## How the search works

Each row of a `.tri` file is an oriented triangular face of the dual, hence a vertex of the cubic graph. The 300 rows use dual vertex IDs 0 to 151. Two cubic vertices are adjacent when their triangles share an edge with opposite orientations. The ordered neighbor and face lists in the audit directories use zero-based cubic vertex IDs. Family cases and trial counters are one-based. Cap indices within their banks are zero-based.

The builder starts with a boundary of length $k$. On an ordinary side, the remaining spokes at position $j$ number $2+[j=m]-[j=0]$. The matching on the other side is $j\mapsto m-j\bmod k$, so each boundary vertex has final degree six. Six degree-five vertices lie in each interior. In the second construction each side starts with $2-[j=0]$. Five degree-five vertices lie in each interior and two on the seam. Here $m\ne0$. A disk with $i$ internal vertices has $2i+k-2$ triangles. Opposite interiors sum to $152-k$.

The builder removes forced ears and otherwise adds a vertex along a selected front edge. It does not branch over all possible chords. With `anchor=1` the first new vertex on the left must be degree five. Limited seam patterns, sizes, anchors and branch choices exclude other possibilities. The group name `full300` is a historical label for the anchored jobs, **not** a claim of full coverage.

| Jobs | Grid summary | Presentations | Best |
|---|---|---:|---:|
| 28 anchored | Selected ordinary seams, $6\le k\le14$, left interior 1 to 108 | 67,910,383 | 288 |
| 20 middle | Selected ordinary seams, $7\le k\le12$, left interior 45 to 50 | 14,980,762 | 288 |
| 22 cone | Two seam pentagons, $14\le k\le16$, left no larger than right | 7,276,895 | 283 |

The profile method scored 81,160,470 presentations and the direct complement 9,007,570. The direct recurrence intersects unreached sets over each vertex and its three neighbors. The proof of the metric shortcut, the exact job ranges and the failure modes are in `research-note.tex`, `campaign.py` and `REVIEW.md`.

There were 36,419,271 distinct 64-bit fingerprints of transmission multisets. Assuming valid generated graphs and correct scoring, this is a **lower bound** on the represented isomorphism classes. Fingerprints can collide and even exact transmission multisets need not identify a graph. No fingerprints are used in the Coq proof. All 71 presentations with score 288 have explicit graph bijections to A, B, C or D, with counts 13, 30, 14 and 14. These maps are checked as edge-preserving permutations, not inferred from their fingerprints.

## Reading the files

The [299-file archive](C300-Fullerene-Search.zip?raw=1) is the original research package, unchanged. Its SHA-256 is `306fcae0f47431357426c0edc25c368982420f23266591d4b607b52fd4b0ec12`. The 17 proof modules, C++ and Python research programs and LaTeX source at the repository root are byte-for-byte copies of their archived counterparts. This GitHub edition adds a readable manuscript, linked documentation, citation metadata, selected results and automatic data unpacking.

- **Executive summary and manuscript:** [The summary](C300-executive-summary.md) gives the outcome, the [paper](research-note.md) gives the argument, and the [self-review](REVIEW.md) gives the adversarial assessment and literature limits. Build the note with two runs of `pdflatex research-note.tex`.
- **Finite proofs:** `Certificate.v` defines walks, exact distances, transmissions, the score, cubic graphs, deletion connectivity and the face checker. `MapProof.v` derives the face propositions. `Invariants.v` proves relabeling invariance. `Bound.v`, `Four.v`, `Rigidity.v` and `Profiles.v` use the four concrete instances. `Contrast.v` uses `Control.v`. `Stress.v` contains negative tests.
- **Product search:** `Family.v` defines port gluing, tie witnesses and the rejection theorem. `Batch.v` contains the banks and witnesses. `Link.v` identifies graph A as case 342. `samples/caps93.json` holds the raw cap triangles.
- **Graph audits:** Each `results/NAME.tri` has a neighboring `results/NAME/` directory. It contains `adjacency.txt`, `faces.txt`, `distances.csv`, `transmissions.csv` and `audit.json`. Matrix rows and columns are in vertex order. Each audit includes the SHA-256 of its triangle file.
- **Family evidence:** `results/family.csv` locates each product and one tie. `family_scores.csv` stores all 300 transmissions for each case. `isomorphisms.csv` gives the 45 maps to earlier representatives. `family.json` aggregates the data.
- **Wider experiment:** `results/search/` contains the job and phase tables, overview, score histogram, peak bijections and 107 logs with winners. A `.peaks` block contains a five-integer header followed by 300 triangles. Raw `.u64` streams are omitted and can be regenerated. Their little-endian SHA-256 digests are recorded in `phases.csv`.
- **Verification:** `results/checks/` contains selected transcripts. `SHA256SUMS` covers the distributed source and data files, excluding the manifest itself.

The spherical interpretation uses the standard [rotation-system construction and Euler formula, Sections 3.2 to 3.4](https://arxiv.org/html/2411.07347v4). The [House of Graphs census](https://houseofgraphs.org/meta-directory/fullerenes) lists 9,332,065,811 fullerenes of order 300. Even if every presentation were different, this search would cover less than one percent. No chemical stability, synthesis, priority or global record is claimed. [Corrections and references to prior work](https://github.com/SteveAltes/c300-fullerene-search/issues) are welcome.
