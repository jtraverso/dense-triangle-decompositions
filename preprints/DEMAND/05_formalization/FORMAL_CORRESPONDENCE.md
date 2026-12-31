# Statements and Lean declarations

The joint import [PaperD.lean](lean/PaperD.lean) queries the following declarations.

| Manuscript | Declaration | Source |
| --- | --- | --- |
| Theorem 1.1, closed box | `DLP.LiuBridge.Global.best_explicit_box` | [Explicit](lean/Explicit.lean#L18) |
| Theorem 1.1, lower bound | `DLP.LiuBridge.Global.best_explicit_lower` | [Explicit](lean/Explicit.lean#L26) |
| Theorem 1.1, two bounds | `DLP.LiuBridge.Global.radius_bounds` | [Global](lean/Global.lean#L1253) |
| Theorem 1.1, crossover | `DLP.LiuBridge.Global.crossover` | [Explicit](lean/Explicit.lean#L31) |
| Theorem 1.1, limit at one | `DLP.LiuBridge.Global.ratio_at_one` | [Global](lean/Global.lean#L1266) |
| Theorem 1.1, optimal coefficient | `DLP.LiuBridge.Global.optimal_linear` | [Global](lean/Global.lean#L1274) |
| Theorem 1.2, limit at zero | `DLP.LiuBridge.universal_half` | [Rows](lean/Rows.lean#L1617) |
| Theorem 1.2, explicit slack | `DLP.LiuBridge.Global.effective_half` | [Explicit](lean/Explicit.lean#L61) |
| Corollary 2.2, threshold | `DLP.LiuBridge.fractional_sts_eq` | [WeightedCheck](lean/WeightedCheck.lean#L987) |
| Proposition 8.1, maximizer and bounds | `DLP.Extensions.demand_optimum` | [Extensions](lean/Extensions.lean#L703) |
| Section 8, unit demands | `DLP.R10.mixed_optimum` | [MixedGibbs](lean/MixedGibbs.lean#L677) |
| Section 8, enumeration upper bound | `DLP.R10.mixed_count_upper` | [MixedGibbs](lean/MixedGibbs.lean#L768) |
| Theorem 8.3, packing response | `DLP.Prescription.packing_response` | [Prescription](lean/Prescription.lean#L466) |

In Sections 5–7 the paper uses subsequences. The formal proof obtains the same small-slack bound by finite estimates.

In Proposition 8.1, `demand_optimum` gives a positive maximizer and bounds on its weights and potentials. Uniqueness follows separately. Every demand is positive, so dividing row $e$ of the incidence matrix by $b_e$ gives an equivalent system with unit loads. This [normalization](lean/Extensions.lean#L548) preserves the feasible set and the objective. The strict concavity argument then applies in the form of [entropy_maximizer_unique](lean/R10EntropyInterior.lean#L89).

In Theorem 8.3, the vector $y$ in `packing_response` satisfies $M_0 y=z$. Injectivity gives uniqueness, so the scalar product in the formal statement is the quadratic form in (36). The proof in [Response](lean/Response.lean) controls absolute column sums outside the two endpoint stars. The paper retains this larger constant in its [explicit packing radius](lean/Prescription.lean#L356).
