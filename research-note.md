# Ordinary transmission ties in four asymmetric 300-vertex fullerenes

[LaTeX source](research-note.tex) · [Full reproducibility package](C300-Fullerene-Search.zip?raw=1) · [Verification instructions](README.md#replay-and-verification) · [Self-review](REVIEW.md)

Research direction: Steve Altes and Remy Altes. Mathematics, computation, formal verification and writing: Perplexity Computer. December 18, 2026. Working note, not peer reviewed.

## Abstract

We give four pairwise nonisomorphic fullerenes on 300 vertices with 288 distinct ordinary transmissions. Each graph has trivial automorphism group, yet in each graph at least two vertices have identical distance multisets. In a fifth fullerene the sums of squared distances distinguish all vertices but ordinary transmissions take only 286 values. We give Coq certificates for these finite statements and for the failure of all 483 presentations in an explicitly listed cap family. We also report a larger, nonexhaustive computation. Neither an example with 300 distinct ordinary transmissions nor a proof of its impossibility is obtained.

**MSC 2020:** 05C12, 05C09, 05C92.

**Keywords:** fullerene, Wiener complexity, distance multiset, transmission irregularity, finite certificates.

## Question and conclusions

Consider finite simple undirected graphs. A fullerene here is a 3-connected cubic graph with a cellular embedding in the sphere whose faces are pentagons and hexagons. Adjacent pentagons are permitted. For a connected graph $G=(V,E)$, write $d(x,y)$ for the minimum number of edges in a walk from $x$ to $y$. Define

$$
T(x)=\sum_{y\in V}d(x,y),\qquad C_{\mathrm{W}}(G)=\lvert\lbrace T(x):x\in V\rbrace\rvert,\qquad W(G)=\tfrac12\sum_{x\in V}T(x).
$$

Here $W$ is the Wiener index, not the Wiener complexity $C_{\mathrm{W}}$. The graph is transmission-irregular if $C_{\mathrm{W}}(G)=\lvert V\rvert$. Dobrynin and Vesnin ask whether such a fullerene exists and, if so, what its minimum order is ([Dobrynin and Vesnin, Problem 1 (2019)](https://www.mdpi.com/2227-7390/7/11/1071/)). Their later paper reports no examples through order 232 and suggests orders 300 to 400 as a possible range. It also investigates different weights on distance ([Dobrynin and Vesnin, introduction and Problem 1 (2021)](https://arxiv.org/html/2107.10105)). The range is a suggestion, not a theorem or a prediction at order 300.

Let $\mathcal F_{300}$ denote the fullerenes of order 300, and let $M_{300}=\max_{G\in\mathcal F_{300}}C_{\mathrm{W}}(G)$. A distance profile $\mathcal{H}(x)$ is the multiset of the 300 distances from $x$, including zero. Equivalently, it is the sequence $h_x(r)=\lvert\lbrace y:d(x,y)=r\rbrace\rvert$ for $0\le r\le299$. Write $Q(x)=\sum_y d(x,y)^2$.

**Theorem 1.** There are four pairwise nonisomorphic graphs $A,B,C,D$ in $\mathcal F_{300}$ with $C_{\mathrm{W}}=288$ and trivial automorphism group. In each there exist distinct $x,y$ with $\mathcal{H}(x)=\mathcal{H}(y)$. In particular $288\le M_{300}\le300$, where the upper bound is just the number of vertices.

**Theorem 2.** There is a graph $E_0\in\mathcal F_{300}$ with injective $Q$ and thus injective $\mathcal{H}$, but with $C_{\mathrm{W}}(E_0)=286$. In particular, the necessary condition that all distance profiles differ is not sufficient at order 300.

**Theorem 3.** The list formed by the seven Cartesian products of the encoded cap banks specified in [Finite cap products](#finite-cap-products) has length 483. Every member is a connected simple cubic graph on 300 vertices with a repeated ordinary transmission. Members 70 and 342, counting from 1, are $E_0$ and $A$ with the stated vertex labels.

The contribution is the explicit examples and checkable finite search. We do not claim priority for the numerical bound or the underlying phenomena. Earlier work already compared distance sums, distance-degree sequences and topological equivalence classes of fullerene vertices ([Ivanciuc, Laidboeur and Cabrol-Bass (1997), abstract and data](https://pubs.acs.org/doi/pdf/10.1021/ci960120j)). Equality of distance profiles is also called Hosoya equivalence ([On Properties of Distance-Based Entropies on Fullerene Graphs](https://pmc.ncbi.nlm.nih.gov/articles/PMC7514971/)). The existence of transmission-irregular cubic graphs at even orders at least 22 does not supply the required facial structure ([Bezhaev and Dobrynin (2022)](https://www.mdpi.com/2227-7390/10/15/2741/pdf)).

## Verifying the five finite examples

The [data supplement](C300-Fullerene-Search.zip?raw=1) is part of the specification. For each stem in Table 1, the line numbered $v$ of `results/STEM/adjacency.txt` lists the neighbors of $v$, starting with line 0. Each line of `faces.txt` is an oriented cyclic list. Alternatively, in the corresponding `.tri` file, each of the 300 rows is an oriented triangle on labels $0,\ldots,151$. Oppositely directed copies of an edge in two triangles give adjacent cubic vertices. No geometric coordinates or chemical assumptions enter the construction.

| Graph | Stem | Distinct sums | $m_1$ | $m_2$ | $m_3$ | $m_4$ | $W$ | Diam. |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $A$ | `reference` | 288 | 277 | 10 | 1 | 0 | 601331 | 36 |
| $B$ | `CageB` | 288 | 276 | 12 | 0 | 0 | 572443 | 35 |
| $C$ | `CageC` | 288 | 279 | 7 | 1 | 1 | 554796 | 33 |
| $D$ | `CageD` | 288 | 278 | 8 | 2 | 0 | 528848 | 31 |
| $E_0$ | `Control` | 286 | 273 | 12 | 1 | 0 | 601076 | 36 |

**Table 1.** Exact data from the instances. Here $m_j$ counts values of $T$ occurring exactly $j$ times. No value occurs more than four times. The diameters are reported from the separate distance audits.

### The distance certificate

The common vertex set is $\mathcal{V}=\lbrace 0,\ldots,299\rbrace$. Each adjacency row has exactly three different entries in $\mathcal{V}$, none equal to the row index, and each adjacency is reciprocated. For each source $s$, the certificate supplies natural labels $a_s(x)$ for $x\in\mathcal{V}$. The checker requires $a_s(s)=0$, no other zero, and, if $a_s(x)=j\gt 0$,

$$
a_s(y)\ge j-1\quad\text{for every }y\sim x,\qquad a_s(y)=j-1\quad\text{for at least one }y\sim x.
$$

**Lemma 4.** An accepted row consists of exact distances to its source.

**Proof.** Follow a neighbor of label one less until reaching zero. This constructs a walk to $s$ of length $a_s(x)$. Conversely each step of any walk can decrease the label by at most one. A walk from $x$ ending at zero must have length at least $a_s(x)$. The two bounds coincide.

An accepted row also witnesses connectedness. For a complete matrix, sum each row and remove repeated sums before taking the length. The Coq checker uses unbounded naturals, with an injective conversion to binary naturals for equality tests. In particular, no hash is used for the score. The exact rows are independently recomputable from the input alone. For example, begin with the set $\lbrace s\rbrace$, and replace each current layer by all its neighbors not already visited. The first layer in which a vertex is reached is precisely its distance, by induction on the layer index. Thus $T(s)=\sum_r r h_s(r)$.

### Connectivity and the facial data

For each vertex $x$ and distinct neighbors $u,v$ the certificate specifies two walks from $u$ to $v$ that avoid $x$ and have disjoint sets of internal vertices. The checker tests the edges and the disjointness. To delete $x$, replace each passage through $x$ in a path between surviving vertices by one of these detours. To delete two vertices, first delete the other vertex $z$ by this argument. In a path in $G-z$ any passage through $x$ has endpoints distinct from $z$. At least one of the two detours avoids $z$, so the resulting walk avoids both deleted vertices. This proves 3-connectivity, including the cases of fewer than two deletions.

The 152 supplied faces are simple cycles, twelve of length five and 140 of length six. Their consecutive ordered vertex pairs, including each last-to-first pair, use every directed edge exactly once. These are finite propositions in `MapProof.FaceSystem`.

**Topological step, outside Coq.** At a vertex $v$, passage along a face sends the incoming neighbor to the outgoing neighbor. Unique use of each dart makes this a permutation of the three neighbors. A simple face of length at least three precludes a fixed point, so the permutation is one 3-cycle. Thus the face lists define a rotation system, not several unrelated links at the same vertex. Gluing one oriented polygon per face along the opposite darts gives a connected closed orientable surface with these facial walks. There are $3\cdot300/2=450$ edges and hence

$$
2-2g=300-450+152=2.
$$

The surface is the sphere. This uses the rotation-system construction and the Euler formula for a connected orientable cellular embedding, whose hypotheses have just been checked ([Metzger and Ulrigg, Sections 3.2 to 3.4](https://arxiv.org/html/2411.07347v4)). The Coq development does not assume a surface axiom or formalize the classification of surfaces.

### Why the ties are not symmetries

**Proof of Theorem 1.** The four instances in `Reference.v`, `CageB.v`, `CageC.v` and `CageD.v` pass all the preceding finite tests. Lemma 4 and the distinct-row-sum computations give the first four scores in Table 1. As checks, $\sum_j m_j=288$ and $\sum_j j m_j=300$ in each row. A graph isomorphism and its inverse map walks to walks of the same length, so distances and the sum of all transmissions are invariant. The four different Wiener indices therefore exclude all six possible identifications.

For rigidity, an automorphism taking $x$ to $y$ must satisfy

$$
T(x)=T(y),\qquad \lbrace T(u):u\sim x\rbrace\subseteq\lbrace T(v):v\sim y\rbrace.
$$

In each instance the checker evaluates these two conditions over every ordered pair of vertices and proves they imply $x=y$. This suffices: the reverse inclusion need not be tested for that implication. Thus every vertex is fixed.

For the indicated pairs below, the distance rows have matching multisets. The certificate applies an insertion procedure to each row, proves that the procedure preserves the input up to permutation and checks equality of its two outputs. Transitivity of permutation gives the claimed equality, without any supposition about the correctness of the ordering algorithm.

| Graph | $x$ | $y$ | $T(x)=T(y)$ |
| :--- | ---: | ---: | ---: |
| $A$ | 136 | 139 | 3199 |
| $B$ | 93 | 295 | 5166 |
| $B$ | 97 | 299 | 5250 |
| $C$ | 141 | 149 | 2998 |
| $D$ | 145 | 148 | 2912 |

For example, in $A$ the two neighbor-transmission sets at vertices 136 and 139 are respectively $\lbrace 3191,3205,3225\rbrace$ and $\lbrace 3185,3203,3231\rbrace$. The two rooted distance lists agree but the vertices cannot be exchanged. The formal conclusions are `Four.four_examples`, `Rigidity.all_rigid` and `Profiles.peak_profile_ties`.

For any common function $w:\mathbb{N}\to\mathbb{N}$, permutation of a row leaves $\sum_z w(d(x,z))$ unchanged. This is the formal theorem `Profiles.every_weight_tied`. It is a statement about weights that depend only on distance, not about arbitrary vertex-dependent perturbations. In particular, changing a power of the distance cannot remove all ties from any one of these four graphs.

**Proof of Theorem 2.** The same graph, face and row checks apply to `Control.v`. Direct evaluation yields 286 different values of $T$. On the same certified rows, summing the squares in binary natural arithmetic yields 300 different values of $Q$. If two rows were permutations, their square sums would agree, so all profiles are different. This is checked by `Contrast.control_contrast` and `Contrast.control_squares`.

The first ordinary tie gives a short illustration. Let $\uplus$ denote addition of multisets. With the supplied vertex numbering,

$$
\mathcal{H}(148)\uplus\lbrace 16,19\rbrace=\mathcal{H}(153)\uplus\lbrace 17,18\rbrace.
$$

Equivalently, after cancellation the row at 148 has 17 and 18 in place of 16 and 19 at 153. Since $17+18=16+19=35$, both totals are 3,185. The square sums are 40,351 and 40,355. The row permutation and these numbers are checked by `balanced_pair`, the concrete `certified_tie` and `two_moments`. Distinct multisets alone therefore cannot certify the original target.

## Finite cap products

The Coq object `Batch.banks` gives two ordered lists of caps for each of seven interior sizes. A cap consists of nine port indices and one adjacency triple per vertex. A number below 300 refers to a vertex of the final graph. The token $300+j$ refers to port $j$ in the opposite cap, $0\le j\lt 9$. Assemble the left triples followed by the right triples after those substitutions. Order the products by the listed sizes, then by the left index, then by the right index.

| Left internal dual vertices | 11 | 12 | 13 | 14 | 15 | 16 | 18 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Left caps | 1 | 2 | 2 | 2 | 1 | 1 | 1 |
| Right caps | 56 | 42 | 49 | 56 | 42 | 49 | 42 |
| Products | 56 | 84 | 98 | 112 | 42 | 49 | 42 |

**Proof of Theorem 3.** The indicated product lengths sum to 483. For each product the checker verifies reciprocity, simplicity, degree three, and two valid and unequal source indices $x,y$. It checks the two supplied rows by Lemma 4 and checks equality of their sums. A valid row witnesses connectedness, and uniqueness of the shortest length forces the indicated sums in every exact assignment. Hence the transmission map cannot be injective. The recursive list checker accepts only when both lists end together. Induction gives rejection for every product, not just an initial segment. The finite evaluations are `Batch.family_size` and `Batch.search_check`, applied to `Family.scan_sound`. Evaluation of the two indexed lookups gives the stated adjacency functions, as checked in `Link.v` and `Contrast.v`.

No topology is required to refute a proposed transmission-irregular example. The family theorem does not formally prove that every product is a fullerene. In a separate computation, `cohort.py` expands the raw triangles in `samples/caps93.json`, checks their oriented links and facial data, and recomputes all 300 distance rows per product. There are 438 different exact sorted transmission lists. Different lists imply nonisomorphic graphs. For the remaining 45 products, the program gives explicit edge-preserving bijections to earlier representatives, proving the matching computational upper count without assuming that a transmission list is a complete invariant. Of the 438 representatives, 68 separate all profiles and 41 separate all square sums. These counts are computational, not part of Theorem 3.

## The larger computation

### Generation and selection bias

This is a restricted construction, not an isomorph-free enumeration. The dual of a cubic sphere map on 300 vertices has 152 vertices and 300 triangular faces. Build two triangulated disks with a common boundary of length $k$. With $i$ interior vertices one disk has $2i+k-2$ triangles, by Euler's formula for a disk and counting edge incidences. Opposite interior sizes therefore add to $152-k$.

Boundary vertex $j$ has two boundary edges. For an ordinary disk request $2+[j=m]-[j=0]$ additional spokes at that vertex, where brackets denote truth values 0 or 1. Use six interior vertices of degree five and give the others degree six. Identify the second boundary by $j\mapsto m-j\pmod{k}$. The opposite spoke counts sum to four at each glued vertex. In a second construction each disk asks for $2-[j=0]$ spokes and five interior degree-five vertices. For $m\ne0$ this leaves two pentagons on the seam, at 0 and $m$.

The builder closes forced ears. When no ear is forced it chooses a front edge of minimum total residual demand and attaches a fresh vertex. In particular, it does not branch over arbitrary chords. Some jobs also require the first new vertex on the left to be degree five. These choices deliberately restrict the search. The cap idea is not new ([Goedgebeur and McKay on caps and patches](https://arxiv.org/html/1501.02680v2)).

### A sufficient test for exact distance composition

After passing to cubic adjacency, the two sides $L,R$ have ports $\ell_j,r_j$ joined by unit edges $\ell_j r_j$. Let $d_L,d_R$ be the unaugmented internal distances. For fixed lists of opposite caps of matching sizes, augment $L$ by virtual port edges of weights

$$
2+\max_{R'}d_{R'}(r_i,r_j)
$$

for each pair $i,j$, and similarly augment $R$. Write $\widehat d_L,\widehat d_R$ for the resulting shortest-path metrics. The maxima need not be jointly attained by one disk.

**Lemma 5.** If for every $i,j$ one has $\bigl\lvert \widehat d_L(\ell_i,\ell_j)-\widehat d_R(r_i,r_j)\bigr\rvert\le2$, then the joined graph has these metrics on the respective sides. For $x\in L,y\in R$, its distance is

$$
d(x,y)=1+\min_j\lbrace \widehat d_L(x,\ell_j)+\widehat d_R(r_j,y)\rbrace.
$$

**Proof.** Every virtual edge is at least as long as an available excursion in the joined graph, so a path using virtual edges cannot undercut its true distance. Conversely, take a joined walk with both endpoints in $L$. Each maximal excursion through $R$ costs at least $2+d_R(r_i,r_j)\ge 2+\widehat d_R(r_i,r_j)\ge \widehat d_L(\ell_i,\ell_j)$. Replace it by a shortest augmented path in $L$. This gives the reverse inequality. Interchanging the sides proves the other equality. For opposite endpoints, split a shortest walk at its first crossing. Its prefix and suffix are bounded below by the corresponding same-side metrics. Conversely use paths realizing those metrics and the indicated crossing edge.

The implementation computes the augmented port closure, normalizes each vertex's vector of port distances by subtracting its minimum, and precomputes the opposite-side sum for each such vector. Identical vectors can reuse a sum. This is a port-distance vector, not the full distance multiset $\mathcal{H}$. Lemma 5 justifies the mathematics of this shortcut, not a formal verification of the C++ implementation.

For all other pairs the engine computes distances directly. Let $N[v]$ consist of $v$ and its neighbors and put

$$
U_0(v)=V\setminus\lbrace v\rbrace,\qquad U_{r+1}(v)=\bigcap_{u\in N[v]}U_r(u).
$$

Induction gives $U_r(v)=\lbrace z:d(v,z)\gt r\rbrace$, since a walk of length at most $r+1$ either stays at $v$ or takes a first step to a neighbor. Each target $z$ contributes once for each nonnegative integer $r\lt d(v,z)$, proving $T(v)=\sum_{r\ge0}\lvert U_r(v)\rvert$. The computation stops when all the sets are empty.

### Results and limits

| Construction | Jobs | Presentations | Best score |
| :--- | ---: | ---: | ---: |
| Anchored ordinary disks | 28 | 67,910,383 | 288 |
| Ordinary disks, left interior 45 to 50 | 20 | 14,980,762 | 288 |
| Two pentagons on seam | 22 | 7,276,895 | 283 |
| Combined | 70 | 90,168,040 | 288 |

Of these, 81,160,470 used the metric test and 9,007,570 used the direct complement. For each nonempty pass the saved winner was reconstructed separately, for 107 audits. Every presentation reaching 288 was saved. The 71 such presentations map to $A,B,C,D$ with counts 13, 30, 14 and 14, respectively. The data supply the actual maps and a test of all their adjacencies.

For a deterministic 64-bit mixing function $b$ specified in `campaign.py`, the recorded fingerprint is $\sum_v b(T(v))\pmod{2^{64}}$. Isomorphic graphs have equal fingerprints. The 36,419,271 different fingerprints therefore give a lower bound on the number of isomorphism types represented, conditional on valid graph construction and correct scoring. Equality does not prove isomorphism. The global fingerprint count is not the sum of per-job counts. In particular, 90,168,040 is not a count of nonisomorphic cages. The census lists 9,332,065,811 fullerenes on 300 vertices ([House of Graphs, 300 vertices, all fullerenes](https://houseofgraphs.org/meta-directory/fullerenes)). Even without repeats these trials would cover less than one percent. They are not a random sample. Neither a frequency estimate for the population nor an improved upper bound follows.

## Reproduction, falsification and outlook

In a GitHub checkout, run `make data` once to restore the archived results and samples. The original ZIP already contains them. Use `python3 check_rows.py` to reconstruct layer counts from neighbor lists alone. Use `make formal` to compile and replay the Coq development, `make test` for direct versus split scoring and `make regen` to regenerate the data-dependent proofs and audits. The numerical audit uses breadth-first search and, for the five complete instances, integer Floyd-Warshall and explicit deletion of each of the $\binom{300}{2}=44{,}850$ vertex pairs. Deliberately corrupted inputs are tested in `Stress.v` and `tests.py`. Starting from adjacency alone, a separate NetworkX 3.7 check recovered the same faces up to rotation and reversal, vertex connectivity three and all five distance matrices. The supplement includes the five graphs in `graph6` format.

To list the jobs, run `python3 campaign.py --list`. Use `make campaign` for the full replay. The following are the first occurrences of the four peaks in the saved order within their indicated phase-0 jobs. Here $i$ is the left interior size and $a,b$ are zero-based cap indices.

| Graph | Job | $k$ | $m$ | $i$ | $a$ | $b$ | Trial |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| $A$ | Anchored | 9 | 3 | 14 | 1 | 47 | 342 |
| $B$ | Middle | 10 | 5 | 45 | 0 | 10 | 11 |
| $C$ | Anchored | 10 | 2 | 15 | 0 | 10 | 3564 |
| $D$ | Anchored | 11 | 2 | 23 | 4 | 175 | 65388 |

The code checked 9,812 trial results against full breadth-first distance sums. Five small jobs covering 86,198 presentations were also scored both by the split method and directly, yielding equal histograms and equal sorted fingerprint lists. Those are software cross-checks, not a proof about all trials. The Coq proofs use the explicit data and do not require the search code to be correct.

An independent next test is to screen disjoint parts of an isomorph-free generation with no short-seam restriction, for example using the documented splitting mode of Buckygen ([Buckygen guide](https://caagt.ugent.be/buckygen/buckygen-guide.txt)). The first repeated ordinary total suffices for rejection. Distinct profiles or a large Wiener index are not substitutes for that test. An exhaustive negative result would require a separate completeness argument and a verified rejection of every case.

**Disclosure.** Steve Altes and Remy Altes directed the research. Perplexity Computer did the mathematics, programming, computation, writing and initial review. There has been no independent human review. We claim neither priority nor a conclusion about physical stability or synthesis.
