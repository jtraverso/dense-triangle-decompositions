# Internal verification

The clean source inventory contains 263 Lean modules, including the entry point. The local source hashes agree with inputs.json. The two exact Table 1 checks passed on 8,094 coefficients and 25 leaves. The text and formal proofs of the small-slack estimate use different presentations. See the statement index.

| Check | Result | Evidence |
| --- | --- | --- |
| Bilingual editions | PASS | [English](typesetting.log) and [Spanish](typesetting-es.log). In each edition 114 displays and 999 inline formulas match the TeX source. Across editions the formulas agree after translation of six text labels. |
| Source inventory | PASS | [263 input digests](../05_formalization/inputs.json) and [pinned dependencies](../05_formalization/dependencies.json) |
| Compilation | PASS | [Build record](../05_formalization/evidence/build.log) and [object digests](../05_formalization/evidence/objects.json) |
| Joint import | PASS | [13 signatures and axiom queries](../05_formalization/evidence/PaperD.log) and [statement index](../05_formalization/FORMAL_CORRESPONDENCE.md) |
| Axioms | PASS | [Joint reports](../05_formalization/evidence/axioms.json) and [807 distinct names queried across modules](../05_formalization/evidence/module-axioms.json) |
| Table 1 | PASS | [Rational arithmetic](replay25.txt) and [domain and kernel inputs](crosscheck.txt) |

The project build began with an empty output directory and used the pinned Mathlib environment. After interruptions the driver checked the input inventory and resumed from matching object digests. The build log retains the earlier attempts, with abbreviated local paths. The first attempt could not read a Mathlib object. A subsequent check stopped at an abbreviated axiom name in PublishedEdwards. Rerunning that module with fully qualified names identified `Classical.choice`. Object hashes record this run and may vary across platforms.

The axiom check covers the declarations queried by the sources, including all 13 joint queries. Each reported set is contained in `propext`, `Classical.choice` and `Quot.sound`. The formalization checks Lean statements. Their correspondence with the printed mathematics is an editorial judgment. This internal review does not establish priority or constitute peer review.

The published manuscripts use the verified build above. The editorial pass changed no Lean inputs, dependency pins, or evidence. Both editions were typeset from Markdown. We reviewed page layouts, checked PDF titles, numbered equations (1)–(36), figure placement and DOI links, and compared both statement indexes. The distribution verifier checks the ordered formulas in the source formats. It does not compile Lean or infer mathematical equivalence from the rendered PDF.
