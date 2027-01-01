# Paper E · Formal verification

**PASS** · Lean 4.35.0-rc3 with the pinned [Mathlib revision and dependencies](dependencies.json). The [clean build](evidence/clean.log) began with no project objects. We used the pinned Mathlib cache. Lake [compiled 678 modules](evidence/imports.log) under the four targets `+Cut`, `+RequestProject.TypedTriangle.SlotAbsorber`, `+PublishedLeeInduced`, and `+R14ModFourIndex`. With their hashes fixed, [lake build PaperE](evidence/library.log) compiled `Hinges`, `Pieces`, `AuditCut`, and `PaperE`. The [final inventory](evidence/objects.json) contains all 682 modules. The [freshness check](evidence/uptodate.log) found all targets current.

The root [PaperE.lean](lean/PaperE.lean) imports `AuditCut` and `R14ModFourIndex`. Its [import inventory](evidence/root-imports.json) covers the other 681 modules. All [72 declarations](evidence/axioms.log) use only `propext`, `Classical.choice`, and `Quot.sound`. The [source audit](audit.py) checks all modules for admissions. The [statement index](FORMAL_CORRESPONDENCE.md) distinguishes the twelve numbered results, the examples and the exact cardinalities. The [machine-readable index](COVERAGE.json) is checked against the manuscripts and the declarations.


[Inputs](inputs.json) · [Result](evidence/result.json) · [All reports including replays](evidence/module-axioms.json) · [Rebuild](README.md)
