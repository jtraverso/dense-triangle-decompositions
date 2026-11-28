# Internal proof review · Paper A

| Passage | Calculation or check | Result |
| --- | --- | --- |
| Proposition 1.2 | Checked the charge estimate for a weighting nonzero at each edge. For a general covered weighting, Proposition 2.3 supplies a coordinatewise majorant. The demand-weighted increase is at most (1+ρ)ε, so the limit proves the dual inequality on the entire cone. Expanded the degree-six numerator in the Bernstein basis on each of six rational intervals. The exact minima appear in finite-checks.json. | PASS |
| Sections 3–4 | Used the rows of the two original hard roots for transport. A forbidden vertex removes one candidate in a row, and each prescribed neighbor excludes at most the used degree. The reversal test in the finite checks exchanges both root orderings together. | PASS |
| Section 5, signed relation | Each paired occurrence uses the same four-edge path. The two choices cover that path exactly once. Summation modulo two cancels the paired terms, retaining the odd total. | PASS |
| Lemma 5.1, routing | Apply refined absorption on the complete skeleton. Reserve, switch and installed path edges are excluded at placement. Each original owner accounts for at most C expanded cycles. A vertex belongs to at most C times its used degree divided by two of these cycles. | PASS |
| Lemma 5.1, cycle modes | For each of four lengths the verifier builds the private edge set from subdivisions, paths and spokes. It counts incidence in the two lists, tests reversal, and compares with multiplicity one on the private graph and on that graph plus the root. Cycle-partitions.json gives the eight counts. | PASS |
| Lemma 5.1, installation | At most 409 private vertices per template and at most 12 roots give the factor 421 in the degree budget. Choose the auxiliary cap constant first, then the reserve density. Edge ownership gives multiplicity at most max(2,C). | PASS |
| Section 6 | Distinct third vertices use disjoint reserve edge pairs. Substitution of the deviation np²/4 in Hoeffding gives the denominator 8. With p=n to the power −ζ the exponent has order n to the power 1−4ζ. | PASS |
| Sections 7–8 | The six-bit relation determines label differences. Fixing one label gives the cut up to translation. Restricting the old character gives the completion test under the stated residual slack. | PASS |

The gadget check certifies the finite incidence identities. The cap and degree estimates in the manuscript justify embedding it in the host. The formal provenance record identifies the specific kernel-checked statements and the written consequences.
