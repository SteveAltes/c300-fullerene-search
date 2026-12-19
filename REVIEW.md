# Referee report: ordinary transmission irregularity at order 300

This is an adversarial self-review by Perplexity Computer, not independent peer review. Steve Altes and Remy Altes directed the research. Perplexity Computer developed the arguments, wrote the programs, performed the computations and prepared the note and certificates.

## Recommendation

**Reject any claim to have solved the existence problem.** Accept the four examples and the bounded product rejection as reproducible claims for specialist checking. A research journal could reasonably decline the note unless comparison with existing data or a structural extension shows significance beyond an order-specific computation.

The strongest mathematical conclusion is $288\le M_{300}\le300$, with a trivial upper bound. Here $M_{300}$ is the largest number of distinct ordinary distance sums among all simple cubic 3-connected sphere maps on 300 vertices with only pentagonal and hexagonal faces. No priority is claimed even for the lower bound.

## Attempts to falsify the claims

### Could the objects fail to be fullerenes?

- **Bad adjacency or a false planar embedding:** The Coq checks require three distinct, valid, reciprocal, non-self neighbors, simple oriented facial cycles of the two allowed lengths and exact use of every dart. A face list could in principle give a pinched surface in higher degree. Here the incoming-to-outgoing permutation at each vertex is a fixed-point-free permutation of three objects, hence a single cycle. With 300 vertices, 450 edges and 152 faces, the oriented surface has Euler characteristic two. The passage to a sphere is the standard [rotation-system argument](https://arxiv.org/html/2411.07347v4), outside the formal development.
- **Hidden cut vertices or separating pairs:** The Coq proof explicitly reroutes paths around each deleted vertex. A second implementation checked connectedness and articulations after each single deletion, then deleted all 44,850 unordered vertex pairs separately in each of the five fully audited examples.
- **A mistaken mesh serializer:** The proof is about the adjacency functions encoded in the Coq instances. The conversion from triangles is not a formal theorem. Regeneration compares the concrete source files byte for byte. The optional [NetworkX planarity check](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.planarity.check_planarity.html) takes only adjacency as input to the embedding step, reconstructs all 152 faces for each example and then compares them as unoriented cycles.
- **A stronger chemical restriction:** All five examples contain adjacent pentagons. They make no contribution to a lower-bound claim for isolated-pentagon fullerenes without separate work. No molecular energies or physical stability were calculated.

### Could the scores be wrong?

For every certified row, descending labels construct a walk of the alleged length. The edge inequality bounds that label by the length of every possible walk. These arguments do not assume breadth-first search, the distance matrix or the generator to be correct.

- **Independent reconstructions:** The mesh auditor uses breadth-first distance calculations and integer Floyd-Warshall. `check_rows.py` instead builds successive sets of previously unreached vertices from the adjacency lists. `library_check.py` compared every one of the 450,000 distance entries across five examples against NetworkX. All methods agreed on the ordinary scores.
- **Truncated or rounded arithmetic:** Scores, filters and ties use integer arithmetic. The Coq totals are natural numbers. A connected graph on 300 vertices has distances at most 299 and each transmission at most $1+\cdots+299=44,850$: in nondecreasing order the $j$-th nonzero distance cannot exceed $j$ because all shorter layers must occur. The C++ code asserts the transmission bounds, caps column entries at 209 and offsets at 45 before byte additions, and aborts before a per-job 32-bit marking epoch wraps. Only the optional fingerprint addition is intentionally reduced modulo $2^{64}$, never the actual totals.
- **Malformed inputs:** `Stress.v` proves rejection of seven specific bad checks: an all-zero row, a row for a different source, inflated labels, a self-loop, a missing face, absent detours and an omitted witness. `tests.py` separately rejects six damaged meshes: a wrong triangle count, a duplicate, a repeated vertex, a reversed triangle, a negative ID and an ID equal to 152. These are regression tests, not an assertion about every possible encoding error.
- **Confusing the target:** In cage B the 288 values comprise 276 singletons and 12 doubles. In C there are 279 singletons, seven doubles, one triple and one quadruple. The deficit of 12 is the count of excess occurrences, not always the number of equal unordered pairs. In the control example the squared-distance sums are all distinct but the ordinary sums are not.

The domain is a fixed finite graph with unit edges. Fractional, negative, complex, limiting or high-precision distance inputs do not occur in the definition. The relevant boundary cases are bad vertex indices, loops, coinciding proposed witnesses, disconnected inputs, missing faces, truncated lists, repeated graphs and arithmetic bounds.

### What did the search actually rule out?

- **Precisely certified:** The theorem `Batch.family_rejected` quantifies over a concatenation of seven Cartesian products of explicitly encoded cap banks. The result is not just a check that an imported vector of flags is negative. It checks the two rows and their equality for each constructed graph and requires both the graph and witness lists to end together. It proves each product is simple, cubic, connected and not transmission-irregular. Full geometry and all 300 scores for each product are separate computational audits.
- **Completeness objection:** The cap generator does not enumerate every chord, angular pattern, size or seam. Nor is the generator proved in Coq to produce the encoded banks. Even if there were no repeats, the entire larger search would cover under 1% of the [House of Graphs census](https://houseofgraphs.org/meta-directory/fullerenes). The sample is not uniform. It cannot establish a likelihood, record or nonexistence theorem.
- **Fast scorer objection:** The [sufficient metric test](research-note.md#a-sufficient-test-for-exact-distance-composition) is proved in the manuscript. The implementation is not formally verified. Thirty-seven jobs needed a second pass. For each size the completed complement count matches the first pass's omissions. Both passes use the same deterministic compatibility rule, so counts alone are not fully independent evidence of a partition. Five complete direct recomputations covering 86,198 presentations matched both sorted fingerprints and score histograms. Native and scalar direct computations agreed in order on the two 9-port jobs.
- **Independent scoring objection:** The C++ engine compared 9,812 scored presentations against ordinary breadth-first sums. All 107 phase winners were audited via the triangle representation. The 71 peak presentations have complete explicit vertex maps, including identity maps where applicable. Neither these checks nor the per-phase SHA-256 digests guarantee there was no false negative elsewhere.
- **Duplicate objection:** The 36,419,271 fingerprints are a global count after sorting, not a sum of job counts. A different fingerprint forces a different transmission multiset if computed correctly. Equal fingerprints can mean a hash collision or merely identical multisets. The figure is a conditional lower bound, not an exact count of nonisomorphic fullerenes. By contrast, in the small family the 438 different exact multisets give a lower count and 45 checked bijections give the same upper count. That second count is not a Coq theorem.

### Can the ties be explained away?

In each of A through D, every vertex is determined by its transmission together with the set of neighbor transmissions. The formal proof actually rules out even one-way inclusion of the neighbor sets for different vertices of the same transmission. An automorphism preserves these data, hence fixes every vertex. Equal totals in these examples are not imposed by any nonidentity automorphism.

On the other hand, a pair with an identical multiset of distances occurs in each of A through D. For any common function of distance, equal multisets imply equal weighted sums. This is a sufficient obstruction, not a classification. In the 483 presentations, 77 have no repeated profile, but none achieves ordinary irregularity. Case 70 supplies a formally checked counterexample to the implication from unique profiles to unique ordinary totals. The two lists at vertices 148 and 153 leave $17+18=16+19$ after cancellation. Their square sums, 40,351 and 40,355, differ by four.

## Literature and originality

The check was conducted on December 18, 2026, using public web and academic indexes. Terms included transmission irregularity, Wiener complexity, Wiener dimension, status, fullerenes of order 300, distance-degree sequences and Hosoya equivalence. The search did not identify a verified published solution or a priority-establishing table of order-300 maxima. This is a statement about the results located, not a proof of novelty or of current open status.

- **Ordinary target:** [Dobrynin and Vesnin (2019), Problem 1](https://www.mdpi.com/2227-7390/7/11/1071/) explicitly ask the existence and smallest-order questions. Their [earlier preprint](https://arxiv.org/html/1905.01699) gives a smaller ordinary search limit of 216. The [later paper, introduction and Problem 1](https://arxiv.org/html/2107.10105) reports 232 and suggests the 300 to 400 range. Those thresholds must not be conflated with this search or with isolated-pentagon results.
- **Related positive results:** The [generalized transmission paper](https://arxiv.org/html/2107.10105) already treats powers of distances. The [cubic graph construction of Bezhaev and Dobrynin](https://www.mdpi.com/2227-7390/10/15/2741/pdf) covers every even order at least 22, but the class of cubic graphs is larger than that of fullerenes. Neither observation proves the target here.
- **Profile degeneracy:** The [1997 Ivanciuc, Laidboeur and Cabrol-Bass abstract](https://pubs.acs.org/doi/pdf/10.1021/ci960120j) and [supporting tables](https://pubs.acs.org/doi/suppl/10.1021/ci960120j/suppl_file/ci485.pdf) already compare distance sums and distance-degree sequences against topological classes. [Later work on fullerene entropy](https://pmc.ncbi.nlm.nih.gov/articles/PMC7514971/) discusses the corresponding Hosoya equivalence classes. Neither the concept nor the elementary implications are offered as new.
- **Enumeration:** The [cap literature](https://arxiv.org/html/1501.02680v2) and [Buckygen project](https://caagt.ugent.be/buckygen/) precede this work. Our generation rule is a restricted exploration strategy. It is not a replacement for isomorph-free generation.
- **Limits:** Google Scholar was not searched. The ACS article was available as an abstract and supporting data, not a complete full-text review. Web-indexed checks of MathSciNet, zbMATH, OEIS and MathWorld are not a systematic specialist-database review. No unpublished program outputs, conference correspondence, exhaustive monograph search or independent specialist confirmation were available to establish priority.

## Assessment under the nine-stage review

| Dimension | Assessment | Reason and limit |
|---|---|---|
| Finite mathematical correctness | High | Constructive proofs, explicit graphs and a clean kernel replay. The abstract-to-geometric interpretation is a conventional argument outside Coq. |
| Proof completeness | High for the finite claims, absent for the target | No 300-score witness and no complete upper bound below 300. |
| Novelty | Unestablished | Matching previous calculations could exist, and the general distance-profile phenomenon is already known. |
| Significance | Modest | Reusable verification and concrete examples. No general extremal theorem, chemical prediction or practical application is established. |
| Computational verification | Strong for the five instances and formal family, qualified for the wider scan | The full 90-million-presentation scoring engine is not machine-verified. |
| Review readiness | Suitable for a graph theorist to reproduce or refute | The archive includes raw adjacency, graph6, exact witnesses, maps, test logs, source, hashes and a manuscript. Expert comparison with unpublished or later data is still needed. |

**Classification D: partial progress on the stated objective.** The finite results stand on their own. This is not a claim that the existence problem is partly proved in the sense of having an almost-complete proof, nor a category G or H novelty judgment.

## Highest-value next checks

1. Reconstruct all five embeddings from [cages.g6](cages.g6) in a different system. Check all ordinary transmissions, the 12 pentagons and 140 hexagons, and the two distance profiles in case 70.
2. Compare the four Wiener indices and transmission spectra with any existing C300 calculations. A previous example with complexity at least 288 would affect significance, not invalidate the certificates.
3. Screen predetermined, disjoint [Buckygen partitions](https://caagt.ugent.be/buckygen/buckygen-guide.txt) outside the selected seam construction. Preserve an ordinary tie witness for rejected graphs and run the full certificate generator for a survivor. No such future run has been scheduled.
