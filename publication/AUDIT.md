# Internal release audit · Preprint 1.0

| Scope | Result | Evidence |
| --- | --- | --- |
| Paper A | PASS · internal mathematical and source review | [Proof checks](../preprints/INTEGRAL/02_validation/PROOF_REVIEW.md) · [DLP and refined absorption](../preprints/INTEGRAL/02_validation/LITERATURE_REVIEW.md) |
| Paper B | PASS · internal mathematical and source review | [Deletion, stopped concentration and prefix recovery](../preprints/ENTROPY/02_validation/PROOF_REVIEW.md) · [Comparison theorems](../preprints/ENTROPY/02_validation/LITERATURE_REVIEW.md) |
| Cycle gadget | PASS · multiplicity one in both modes at lengths 3, 6, 9 and 12 | [Incidence counts](../preprints/INTEGRAL/02_validation/cycle-partitions.json) · [labeled triangles](../preprints/INTEGRAL/03_reproducibility/cycle-triangles.json) |
| Bilingual editions | PASS · 68 pages rendered, English and Spanish formulas compared | [Paper A and companion](../preprints/INTEGRAL/02_validation/TYPESETTING.json) · [Paper B](../preprints/ENTROPY/02_validation/TYPESETTING.json) |
| Shared Lean entry point | PASS · prior clean build, two endpoint axiom reports, byte identity of all 645 main project files checked for this edition | [Original build evidence](../preprints/INTEGRAL/02_validation/lean/clean-build-evidence.zip) · [per-file hashes](../preprints/INTEGRAL/02_validation/lean/baseline-files.json) |
| Six extension modules | PASS · prior replay, 24 printed declarations, all six input hashes matched | [Replay evidence](../preprints/INTEGRAL/02_validation/lean/extension-replay-evidence.zip) |
| Historical R6 baseline, separate from the shared entry point | PASS · clean R6 build and 504 axiom reports matched the frozen inventory in order | [Run evidence, including disk measurements](../preprints/INTEGRAL/02_validation/lean/historical-r6-replay.zip) · [Earlier attempt](../preprints/INTEGRAL/02_validation/lean/historical-replay.txt) |

The shared entry point and extension checks use their archived kernel runs. A fresh Linux runner rebuilt the frozen historical R6 tree and replayed its declaration inventory. The shared entry point was not rebuilt for this edition. SmallSupport.lean has its own earlier declaration audit in the source archive. The companion identifies which arguments are written deductions. These records describe an internal review; external peer review is a separate step.

For the last reading of the edition, Paper A §5 gives the two complete absorber lists and the capped embedding. Paper B §§4–5 give the normalized deletion comparison, the explicit time horizon with its stopping guard, and the recovery of an unordered prefix from the design. The [joint audit record](JOINT_RELEASE_AUDIT.json) indexes the paper-specific records.
