# Paper C · Preprint 1.0 · Internal audit

**PASS for the bilingual Preprint 1.0, December 3, 2026.** The mathematical baseline is draft 0.4 at `ec575d2c886f5baf01848c369a776f68d25b223c`. The layout authority is the bilingual Paper A v1.0 at `584822952a948df137426e0fb2965a8db94730e0`.

| Check | Result | Evidence |
| --- | --- | --- |
| Mathematical correspondence | PASS | Both languages preserve the 37 displayed equations. The changes in Sections 2, 3 and 5 spell out deductions already used. The bound \(3bq\) counts three frozen incidences for each of at most \(bq\) triangles. Corollary 2.3 requires the maximum of the Paper A threshold and \(54\cdot10^9\). The cutoffs 74 and 154 refer to the density tests. |
| Proof endings | PASS | Both editions contain twelve squares. The square for Corollary 6.2 comes immediately after the verification of the remaining face budget, before the optional two-supply observation. |
| Typesetting | PASS | Two LuaLaTeX passes from each delivered TeX produced 24 A4 pages in English and 26 in Spanish. All pages were rendered and inspected. Both figures use the same geometry and localized labels. Neither final log reports overfull boxes, missing glyphs or undefined references. |
| Bibliography | PASS | Eight references in both languages. References [4] and [5] print the DOI and link to the tagged PDFs in the corresponding language. Reference [8] prints the final series URL. The PDF hyperlink destinations were checked. [Bibliographic audit](BIBLIOGRAPHY.md) |
| Lean evidence | PASS by source identity | The 358 packaged Lean files match the audited draft. The resumed build covers 357 sources and the separate arithmetic check covers the remaining module. The verifier requires six failed attempts followed by a successful invocation containing all 16 aggregate axiom reports, in declaration order. See the [formal correspondence](../05_formalization/FORMAL_CORRESPONDENCE.md). |
| Local paths | PASS | Personal path prefixes in the archived build output and the typesetting transcript were replaced by placeholders. The build conclusion and declaration reports were retained. |
| Distribution | PASS | The [SHA-256 inventory](../04_integrity/SHA256SUMS) and the edition ZIP were verified against the packaged files. |

**Disclosure correction.** The tag `paper-c-v1.0-corrected` carries the bilingual disclosure used in *Exact spanning path and cycle partitions in dense vertex-transitive graphs*. The two Markdown files were compared with `paper-c-v1.0` to verify that the only manuscript edits are within the disclosure section. Both PDFs were rebuilt and checked before resealing the distribution. The DOI identifies the original Zenodo deposit, which corresponds to `paper-c-v1.0`. The companion citation also points to that source snapshot. The DOI checks in the bibliographic audit refer to the deposits before publication.
