# Research roles and verification

**Research direction:** Steve Altes and Remy Altes chose the transmission-irregular fullerene problem, the 300-vertex target and the requirement for formal verification. They requested a skeptical assessment and reproducible evidence.

**Mathematics, programming, computation and writing:** Perplexity Computer developed the mathematical arguments, implemented and ran the search, wrote the Coq proofs and tests, prepared the manuscript and packaged the results. It also conducted the [initial self-review](REVIEW.md). The names in the citation record identify the human research directors, not the authors of the proofs or code.

## What has been checked

- **Formal verification:** The [Coq kernel replay](kernel.log) checked 17 modules with no additional axioms reported. These include the finite claims about five concrete graphs, the nonisomorphism and rigidity of the four examples scoring 288, and the rejection of 483 explicitly constructed cases. Run `make formal` to repeat it.
- **Mathematical argument outside Coq:** The [topological step](research-note.md#connectivity-and-the-facial-data) interprets the checked face data as a spherical embedding. The [composition lemma](research-note.md#a-sufficient-test-for-exact-distance-composition) justifies a scoring shortcut under specified hypotheses. Neither the classification of surfaces nor the C++ implementation is formalized here.
- **Computational evidence:** The [larger search](overview.json) counted 90,168,040 presentations including repeats. Its coverage and scores are not a Coq theorem. The [archive](C300-Fullerene-Search.zip?raw=1) includes phase logs, representative graphs, explicit bijections and cross-checks. The [replay instructions](README.md#replay-and-verification) distinguish the short checks from a rerun of the entire search.

No independent human review has occurred. The results do not establish a record, optimality, the existence or nonexistence of a transmission-irregular fullerene, or the chemical stability of any cage. The [literature review](REVIEW.md#literature-and-originality) records the search limitations, and [corrections or prior references](https://github.com/SteveAltes/c300-fullerene-search/issues) are welcome.
