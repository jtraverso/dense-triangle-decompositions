# Internal proof review · Paper B

| Passage | Calculation or check | Result |
| --- | --- | --- |
| Sections 2–3 | Potential stationarity cancels the cross term between the two unit-load covers. Priority exposure charges each block at its first edge. Integration yields the error coefficient π√W/6. | PASS |
| Lemma 4.1 | Each surviving edge loses at most 2d incident faces. With weight cap W/n, repair needs a change of order d/n² on each surviving face. The derivative of normalized entropy is bounded on the diffuse interval. The resulting one-sided loss is O(nd). The mass correction enters only after the proof. | PASS |
| Stopped loads | With m=b_J−i and k=(m/b_J)², the constant drift terms cancel. Bounding twice the mean deviation minus the weighted neighbor deviations gives the coefficient 4. Both the variance and jump bounds are O(n to the power −1+2a). Freedman's estimate at n to the power −1/2+a+β′ has exponent of order n to the power 2β′. Union bounds are taken on the stopped processes. | PASS |
| Horizon and stars | The floor in t gives p_t=n to the power −a plus O(n⁻²). Iteration costs at most a constant times n to the power (4+δ)a. The star process stops on the finer load error; summation by parts controls its weighted martingale increments. The simultaneous event has mass at least one half before selecting a completion. | PASS |
| Lemma 5.1 and prefix recovery | Reserve and residual edges are disjoint. For adjacent residual edges a conflict requires the same auxiliary vertex. The sum of local-lemma variables on a dependency neighborhood is at most 16D/K. Every completion face uses an edge outside J. Intersecting the finished face set with J recovers exactly the unordered prefix, giving multiplicity at most t!. | PASS |
| Sections 6–8 | Double counting concerns a uniformly chosen packing. The two logarithmic expansions in Proposition 7.1 have arguments at most 8/100 and 24/55. The fixed-face example in Proposition 8.3 gives a half-logarithmic discrepancy with bounded additive loss. The exact star law uses interchangeability of the eligible partners. | PASS |

The root declaration and extension logs are indexed in the shared companion. Its section 5 identifies the written deductions in the prescription results.
