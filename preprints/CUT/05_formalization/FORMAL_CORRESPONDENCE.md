# Formal correspondence · Paper E

[Español](FORMAL_CORRESPONDENCE.es.md) · [Build and audit](README.md)

[PaperE.lean](lean/PaperE.lean) retains every earlier declaration. `DLP.PaperD.Below` is the historical working namespace of this development. The letter in that namespace has no bearing on the published Paper D.

## Numbered results and examples

| Result | Lean | Statement |
| --- | --- | --- |
| 1.1 | [PaperE.theorem_1_1](lean/PaperE.lean#L235) | Both estimates, with the upper constant fixed before the exponent. |
| 1.2 | [PaperE.proposition_1_2](lean/PaperE.lean#L296) | The same auxiliary set works for every divisible subset, including the empty set. |
| 2.1 | [PaperE.lemma_2_1](lean/PaperE.lean#L332) | Demands in a uniform neighborhood of one have positive weights between two multiples of the reciprocal order. |
| 3.1 | [PaperE.lemma_3_1](lean/PaperE.lean#L367) | The maximizer is unique among all feasible weights. Its potentials and weights have uniform bounds. |
| 3.2 | [PaperE.lemma_3_2](lean/PaperE.lean#L396) | The estimate holds throughout a fixed positive linear deletion window, which contains every sublinear deletion sequence eventually. |
| 4.1 | [PaperE.lemma_4_1](lean/PaperE.lean#L471) | The index type lists individual signed occurrences. Its cardinality is at most 16,741 times the number of edges. |
| 5.1 | [PaperE.proposition_5_1](lean/PaperE.lean#L514) | The original ordered count, including injectivity of all eight positions. This name is an alias. |
| 5.2 | [PaperE.lemma_5_2](lean/PaperE.lean#L518) | The three models, four fresh vertices, forbidden edges, and all triangles on these vertices incident to a fresh vertex. |
| 5.3 | [PaperE.lemma_5_3](lean/PaperE.lean#L550) | Separate bounds on excluded vertices and degrees. The proof halves the available margin to meet the combined budget. |
| 5.4 | [PaperE.corollary_5_4](lean/PaperE.lean#L577) | One statement gives lattice membership in both directions and the cost of the collected coefficients, with one integer per face. |
| 8.1 | [PaperE.lemma_8_1](lean/PaperE.lean#L632) | The good event has probability at least one half. The live weight has the cubic main term in (26), and the residual degree has an explicit ceiling. |
| 9.1 | [PaperE.lemma_9_1](lean/PaperE.lean#L691) | Third vertices can be chosen with disjoint reserve edges under the factor 32. |
| §1 | [PaperE.five_parts](lean/PaperE.lean#L1248) | The sharp cut formula, divisibility, marking in any three parts, negative slack, and positive local margin. |
| §1 | [PaperE.five_parts_deleted](lean/PaperE.lean#L1320) | The deleted block, divisibility, degree loss, cut monotonicity, and an edge with strictly negative local margin. |
| §1 | [PaperE.five_parts_orders](lean/PaperE.lean#L1383) | For every admissible rational parameter the two constructions have arbitrarily large common orders. |
| §1 | [PaperE.five_parts_count](lean/PaperE.lean#L1484) | Theorem 1.1 gives the entropy estimate and nonemptiness for both families. |

## Supporting declarations

| Location | Formal source | Correspondence |
| --- | --- | --- |
| Theorem 1.1, literal hypotheses | [theorem_1_1](lean/PaperE.lean#L235) | The upper constant is fixed at exponent 1/48 before the variable exponent is chosen. Optimality equates the two entropy values. |
| Corollary 5.4 | [replacement_eleven](lean/PaperE.lean#L121) · [signed_cost](lean/PaperE.lean#L152) · [lattice_iff](lean/PaperE.lean#L206) | Six positive and five negative terms suffice. The cost bound and membership equivalence concern integer functions extended by zero off the graph. |
| Theorem 1.1 | [Pieces, line 1247](lean/Pieces.lean#L1247), `enumeration_below_three_quarters` (`PaperE.enumeration`) | Positive maximizer, exponential upper estimate and, under ordinary divisibility, nonemptiness and the logarithmic estimate |
| (2) and (4) | [AuditCut, line 10](lean/AuditCut.lean#L10), `candidate_II` (`PaperE.divisible_count`) | Spells out all three inequalities in (2) for the divisible case. This specialization omits the general upper estimate. |
| Proposition 1.2 | [Cut, line 653](lean/Cut.lean#L653), [Pieces, line 1236](lean/Pieces.lean#L1236) | `CutInstall` and its proof `cut_installation` (`PaperE.installation`) choose one absorber before the divisible subset is specified. |
| §2 | [Unified, lines 3393 and 10123](lean/Unified.lean#L3393), [Cut, lines 183 and 317](lean/Cut.lean#L183) | `NashWilliams18.theorem_2_6`, `regular_of_cut`, `cut_box`, `supply` |
| §3 | [Cut, lines 352 and 547](lean/Cut.lean#L352) | `cut_optimum` and `cut_sparse_deletion_normalized_entropy_stability` |
| §4 | [Unified, line 10150](lean/Unified.lean#L10150), [Pieces, line 374](lean/Pieces.lean#L374) | `certificate_of_cut` and `piece_supply`. The paper gives the common-neighborhood argument under the strict cut gap. |
| Proposition 5.1 | [mH1](lean/Unified.lean#L3512), [mH2](lean/Unified.lean#L3517), [3673](lean/Unified.lean#L3673), [5585](lean/Unified.lean#L5585), [5674](lean/Unified.lean#L5674) | `mH1`, `mH2`, `IsCfg`, `lemma_14_4_configs_proof` and `lemma_14_4_configs` in `NashWilliams18` |
| Lemmas 5.2 and 5.3 | [Hinges, 202](lean/Hinges.lean#L202), [1766](lean/Hinges.lean#L1766) | `private_configs` and `certificate_absorber` |
| §6 | [Pieces, lines 386, 684 and 774](lean/Pieces.lean#L386), [cut_divisible](lean/Pieces.lean#L1056), [line 1137](lean/Pieces.lean#L1137) | `simultaneous`, `route_refined_catalogue_edges_cut`, catalog placement, `cut_divisible` and `install_cut` |
| §7 | [Cut, line 867](lean/Cut.lean#L867) | `cut_upper` (`PaperE.upper_bound`) takes a quality hypothesis on weights and uses `physical_gibbs_count_upper`. |
| §§8–9 | [Proof](lean/Proof.lean#L396), [enumeration_of_cut](lean/Cut.lean#L923), [assembly](lean/Cut.lean#L1513) | Packing and completion, with `enumeration_from_install` applied to `cut_installation` in Pieces |

## Reading the constants

The proof chooses $\xi=\eta=h$ before $s$. The earlier combined theorem bounds both errors with a single $K$ quantified after $s$. To see the dependence in (3), follow the separate upper estimate with the quality parameter fixed from the cut gap. In Section 7 the error is bounded by $\pi m\sqrt{C_1/n}/3$, and $C_1$ depends only on $\rho$. The earlier specialization in AuditCut assumes divisibility.

The exclusions in (19) are counted directly in the manuscript. Lean allows a larger set of exclusions at each position.

### Entropy after an edge deletion

The observation after (13) asks how much normalized entropy can increase. The [identity for zero extension](lean/R10DeletionEntropy.lean#L87) gives the sum of the deleted potentials plus the drop in mass, less a nonnegative divergence. Dropping the divergence gives the tangent bound in the manuscript. The [mass calculation and divergence estimate](lean/R10DeletionEntropyBound.lean#L17) also control the opposite direction after repair.

The [two-sided estimate](lean/Cut.lean#L547) allows a separate loss of faces. In [the proof of Lemma 3.2](lean/PaperE.lean#L459) that loss is zero because every surviving face is retained. The proof obtains the absolute bound before [selecting the sign](lean/PaperE.lean#L467) used in (12). The observation is a consequence of these proofs. The statement of `PaperE.lemma_3_2` remains one-sided.

### Counting private edges

The original abstract argument bounded each edge set by $\binom{28}{2}=378$ from a bound on its support. One core, at most three pair hinges, and six path edges gave $4\cdot378+6=1518$ per occurrence. This remains a valid bound when the size of a hinge is unspecified.

For Table 1, the injective embedding preserves all thirteen edges. Removing the four edges of the last two paths leaves nine in the core. The three paths contribute six, with no overlaps. Each of the $3k_-$ pairs contributes a further thirteen. For a specified signed representation, [`root_absorber_exact`](lean/Hinges.lean#L1629) proves $|A_P|=15k+39k_-\le54k$ and $2|A_P|+13|P|=69k$. The exact count passes through [`certificate_absorber_exact`](lean/Hinges.lean#L1780) and [`piece_supply_exact`](lean/Pieces.lean#L311) to [`lemma_5_3_count`](lean/PaperE.lean#L1563), including the forbidden edges and the restriction on endpoints in $Z$. The old supply theorem now follows by forgetting the extra information. Its downstream estimates retain their original slack.

For fixed $P$, [`piece_difference`](lean/PaperE.lean#L1555) compares the counts of two such constructions. The difference is $69$ times the difference in their negative counts. This concerns the construction in Section 5.2. It gives no lower bound for other absorbers.

## Where the three inputs are proved

1. [Ordinary fractional stability](lean/Unified.lean#L3393) is used before the color deletion in Lemma 2.1. The [cut argument](lean/Cut.lean#L183) varies all edge demands and then removes the forbidden faces.
2. [The ordered count](lean/Unified.lean#L5585) uses [the stability implication for walks](lean/Unified.lean#L5465). The [predicate](lean/Unified.lean#L3673) requires injectivity of the full eight-tuple. The sixteen root collisions and six pairs among the new positions cost at most $22N^3$ choices.
3. [The complete-graph catalog](lean/R11OrdinaryCatalogueInput.lean#L12) is `DLP.Round11.ordinary_refined_catalogue_complete`. It applies [the refined absorber theorem](lean/RefinedAbsorption/Original2024/Host.lean#L166) with $q=3,r=2$. [The application in cut_divisible](lean/Pieces.lean#L1075) uses this catalog before replacing the edges of the base by paths. The [upstream source](https://github.com/jtraverso/dense-triangle-decompositions/blob/36942fd1f3366864f66ad5a627b218ca8dfd3139/R11OrdinaryCatalogueInput.lean#L12) has Git blob `8e061ea321270694b95a6faa8c58cf07b0720361`.

## Relation to the released Paper D

[MixedGibbs, line 768](lean/MixedGibbs.lean#L768) is the same file as in [Paper D, version 1.0](https://github.com/jtraverso/dense-triangle-decompositions/blob/paper-d-v1.0/preprints/DEMAND/05_formalization/lean/MixedGibbs.lean#L768). Its `mixed_count_upper` assumes positive slack. Equation (3) here uses the weight bounds obtained from the cut condition. Theorem 8.3 of D evaluates the fractional entropy response to prescribing a packing. Lemma 3.2 of E bounds the loss under an arbitrary sparse deletion. Equation (4) estimates the total count. It gives no relative error estimate for the probability of extending a given packing.

Of the 246 source paths shared with D, 245 agree byte for byte. The only change in [DiffuseBox](lean/DiffuseBox.lean#L84) is that E retains the earlier name `radius` for the rational function called `clippedRadius` in D. Use each project's own Lake root. D uses `radius` elsewhere for a supremum.
