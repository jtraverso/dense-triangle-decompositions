# Formal correspondence

The resumed source build completed on December 3, 2026 using Lean 4.35.0-rc3. The completed build covered 357 project modules, including the shared Paper C entry and the audit entry. The log includes six failed attempts. The final invocation reused earlier build artifacts and produced the aggregate axiom reports. The aggregate audit reports `propext`, `Classical.choice`, and `Quot.sound` for each of its 16 declarations. The build log separately reports the same axioms for the exact zero-slack declaration. A targeted check in draft 0.3 covers the two arithmetic inequalities in Corollary 2.3.

| Manuscript | Representative declaration suffix |
|:--|:--|
| Theorems 1.1–1.2 and Corollary 1.3 | `paperC_exact_sts_codegree_threshold`, `paperC_complete_sts_face_stability`, `paperC_complete_sts_maximal_obstruction` |
| Proposition 2.2 | `paperC_four_class_obstruction` |
| Corollary 2.3, arithmetic | `complete_forcing_order_arithmetic`, `complete_stability_order_arithmetic` |
| Theorem 3.1, positive slack | `paperC_mixed_stability`, `lee_aligned_extractions_from_slack` |
| Theorem 3.1, zero slack | `lee_zero_slack_stability`, on `univ` with zero skeleton and face differences |
| Theorem 4.1 | `paperC_nonaligned_lee_existence` |
| Theorem 5.1 and Corollary 5.2 | `placement_universal_grouped_certificate`, `three_block_universal_grouped_certificate`, `four_block_universal_grouped_certificate` |
| Section 6 | `SlackTransfer.fixed_repair_completion_with_prescriptions`, `SlackTransfer.transfer_with_two_charges` |

See the [axiom audit source](lean/PaperCAxiomAudit.lean), [build log](evidence/rebuild.log), [source receipt](evidence/source-receipt.json), and [successful exit record](evidence/build-status.json). The receipt records all 357 source digests. The [build instructions](README.md) describe the required prebuilt dependencies.

Theorem 5.1 and Corollary 5.2 use host-specific refinements with uniform outer bounds and an equivalence for the chosen refinement. The [arithmetic module](lean/CompleteOrderArithmetic.lean) checks both order cutoffs and the preceding admissible failures. Its [axiom report](evidence/complete-order-arithmetic.log) is from a separate Lean run. The written proof of Corollary 2.3 combines these inequalities with the order threshold from Paper A, Theorem 1.1, and the \(54\cdot10^9\) condition for ordinary generation in the [character bridge](lean/PaperACharacter.lean#L60-L79). The two arithmetic declarations cover the density tests. The companion has no separate declaration for the combined corollary.
