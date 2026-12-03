# Complete-skeleton order bounds

In the complete skeleton, the Paper A input requires \(637+500M\le137(1-\sigma)n\), where \(M=n-2-\delta_2(H)\). For the forcing half of the exact threshold, \(M\le\lfloor(n-1)/4\rfloor\). For complete-skeleton stability, \(M\le\lfloor51n/200\rfloor\).

For the forcing half, write \(j\in\{1,3\}\) for the residue of the admissible order \(n\) modulo four. Substituting the largest allowed \(M\) gives the numerator \(125n+637-125j\). Thus one can optimize the arithmetic order by testing the two residues against \((12-137\sigma)n\ge637-125j\) and retaining \(n\equiv1,3\pmod6\). The lower-bound construction in the established Lean proof applies for all odd \(n\ge40\).

For stability, replace \(M\) by \(\lfloor51n/200\rfloor\). The continuous comparison gives a short search bound. Once \(637\le(19/2-137\sigma)n\), every subsequent order satisfies the density test. Below that order it suffices to check admissible integers with the floor. For example, when \(\sigma=1/25\), this continuous cutoff is \(159\). The last admissible failure in the floor test is \(153\).

| Slack \(\sigma\) | Forcing cutoff including the construction bound | Stability cutoff |
|:--:|--:|--:|
| \(1/250\) | 40 | 64 |
| \(1/100\) | 46 | 68 |
| \(1/50\) | 50 | 80 |
| \(1/25\) | 74 | 154 |
| \(1/20\) | 98 | 194 |

These are arithmetic cutoffs. The input from Paper A also requires \(n\ge N_A(\sigma)\), so the larger slack values might help that input even as these arithmetic cutoffs grow. The character bridge also uses ordinary triangle generation in Paper A, Section 4. Its explicit order condition is \(n\ge54\cdot10^9\). Taking the maximum with either arithmetic cutoff thus gives the common sufficient threshold \(\max\{N_A(1/25),54\cdot10^9\}\). See [the actual use of the maximum and the span lemma](../05_formalization/lean/PaperACharacter.lean#L60-L79). The proof uses the lattice-recognition hypothesis \(3M+6<n\), which holds throughout these ranges.

Paper A leaves \(N_A(\sigma)\) unspecified. A numerical bound on the total order needs a quantitative analysis of the refined omni-absorber constants, simultaneous placement, and the weighted matching tolerance in its proof. The [Lean arithmetic check](../05_formalization/lean/CompleteOrderArithmetic.lean) uses the cleared-denominator forms and gives evidence for the \(1/25\) row independently of these absorption and matching inputs.
