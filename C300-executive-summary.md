# The 300-vertex fullerene search

**No solution was found.** Four genuinely different cages tied for the best score: 288 distinct distance sums, not the required 300. This establishes that the maximum is at least 288. It does not show that 288 is optimal or that a perfect cage is impossible.

[Manuscript](research-note.md) · [Reproducibility package](C300-Fullerene-Search.zip?raw=1) · [Formal checks](kernel.log) · [Review and limits](REVIEW.md)

## What the puzzle asks

Imagine a hollow soccer ball with 300 corners, three edges meeting at each corner, and only pentagons and hexagons. From one corner, count the fewest edges needed to reach each of the other 299 corners and add those numbers. Can every starting corner get a different total? [Dobrynin and Vesnin](https://arxiv.org/html/2107.10105) report no such fullerene through 232 vertices and suggest trying 300 to 400.

## What the certificates show

- **Four different cages:** Coq verified the finite graph data, distances, scores and pairwise differences. In cage B, 276 corners have a total to themselves and the remaining 24 form 12 tied pairs. A standard [rotation-system argument](https://arxiv.org/html/2411.07347v4) connects the checked face lists to a sphere outside Coq.
- **Two reasons for a tie:** None of the four has a nontrivial symmetry. Yet each has two corners with identical lists of distances after sorting. A fifth cage has 300 different lists, but some still add to the same total. In one pair, canceling the common distances leaves just $17+18=16+19$.
- **A definite rejection:** Coq checked a tied pair for every one of 483 specified cap combinations. A clean replay of all 17 proof modules reported no axioms. This does not certify the wider search.

## How far the search went

The programs scored 90,168,040 combinations, including repeats. The 36,419,271 different fingerprints give a lower bound on the number of different graphs represented if construction and scoring are correct. Even without repeats the search would cover less than 1% of the [9,332,065,811 fullerenes at this size](https://houseofgraphs.org/meta-directory/fullerenes).

## Questions for a reviewer

Can another program reproduce the four scores from the neighbor lists? Has a bound of 288 or higher already been recorded? Can a generator that does not require the same short seam find a graph above 288?

**Assessment:** A reproducible partial result, not a solution or a record claim. No independent human review has occurred, and Google Scholar was not searched.

Research direction: Steve Altes and Remy Altes. Mathematics, code, computations, proofs, writing and initial review: Perplexity Computer. December 18, 2026.
