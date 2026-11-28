# Internal source review · Paper A

| Primary text | Hypotheses used in the manuscript | Result |
| --- | --- | --- |
| [Delcourt–Lesgourgues–Postle, Propositions 3.2 and 3.3](https://arxiv.org/html/2611.28360v1#S3.SS1) | A covered weighting has nonnegative sum on each permitted face. Proposition 3.2 bounds the final charge at every blue edge. Proposition 3.3 allows deficits in (0,1] × [0,1] under the stated degree and missing-codegree bounds. Proposition 3.3 requires the weighting to be nonzero at every edge. Proposition 2.3 supplies such a covered perturbation with nonnegative coordinate increments of total mass at most ε for an arbitrary prescribed family. [DLP §2](https://arxiv.org/html/2611.28360v1#S2) Ordering its endpoint red degrees gives 0 < y ≤ x < 1 and x+y ≤ 1+d₂. Paper A uses the three terms of the resulting receipt bound before optimizing. | PASS |
| [DLP, Proposition 3.4 and its discussion](https://arxiv.org/html/2611.28360v1#S3.SS2) | The decimal intercepts belong to the analytic specialization. The stronger pair in Paper A uses its own rational certificate. Credit for the observation near 0.215 remains with DLP. | PASS |
| [Delcourt–Postle, Definition 1.6 and Theorem 1.7](https://arxiv.org/html/2402.17855v1#S1.SS2) | For fixed q>r, the spanning reserve must have maximum (r−1)-degree at most n/C and the host minimum degree at least (1−ε)n. At q=3, r=2 the complete graph satisfies this minimum degree for large n. The output bounds the catalog multiplicity and absorber degree by C and C max(ΔX,√n log n), respectively. The subsequent routing belongs to Lemma 5.1. | PASS |

### Fixed-tolerance packing in section 6

Ehard, Glock and Joos permit uniformity three and codegree exponent $\delta=1/2$. Take $q=\sqrt n$ and $\Delta=\lceil(1+q^{-1/4})q\rceil$. The sampled hypergraph has maximum degree at most $\Delta$ and pair codegree at most one. Its number of faces and its $n$ indicator functions are polynomial in $\Delta$ and hence meet both exponential size bounds. [Theorem 1.2, p. 3](https://arxiv.org/pdf/1907.09946#page=3)

Each star indicator has maximum value one and total mass of order $qn$, which exceeds $\Delta^{3/2}$ for large $n$. The matching therefore captures $(1\pm\Delta^{-\varepsilon})/\Delta$ times each star's mass. Each of its faces at a graph vertex covers two incident edges. Since $\Delta/q$ tends to one, the uncovered degree is $o(n)$ uniformly over the stars.

The direct finite partition check for the ordinary cycle transformer is available with the paper.
