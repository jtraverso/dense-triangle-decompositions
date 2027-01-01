# Counting permitted triangle decompositions below the Nash–Williams threshold under a cut condition

Juan Pablo Traverso Gianini · Paper E · Preprint 1.0 · January 1, 2027 · [DOI 10.5281/zenodo.25878152](https://doi.org/10.5281/zenodo.25878152) · [Release](https://github.com/jtraverso/dense-triangle-decompositions/releases/tag/paper-e-v1.0)

This fifth paper in the [series on triangle decompositions and combinatorial enumeration](https://github.com/jtraverso/dense-triangle-decompositions/blob/main/SERIES.md) returns to the integral counting problem of Paper B. Under a bound on every cut, Theorem 1.1 counts decompositions into permitted triangles slightly below minimum degree $3n/4$. Proposition 1.2 constructs one absorber before the divisible remainder is known. Section 1.1 explains how the hypotheses differ from those of Paper D.

Corollary 5.4 identifies the integer span of the permitted triangles. Even sums at the vertices and a total sum divisible by three suffice. Replacing one ordinary triangle takes at most eleven permitted triangles counted with signs. The [proof in Lean](05_formalization/lean/PaperE.lean#L152) also bounds the cost for arbitrary integer demands.

| Document | Language | Markdown | LaTeX | PDF |
| --- | --- | --- | --- | --- |
| Paper E | English | [MD](01_manuscript/cut_en.md) | [TEX](01_manuscript/cut_en.tex) | [PDF](01_manuscript/cut_en.pdf) |
| Artículo E | Español | [MD](01_manuscript/cut_es.md) | [TEX](01_manuscript/cut_es.tex) | [PDF](01_manuscript/cut_es.pdf) |

The [formal index](05_formalization/FORMAL_CORRESPONDENCE.md) lists all twelve numbered results, both five-part examples, the common orders, and the counting application. The [machine-readable index](05_formalization/COVERAGE.json) is checked against both manuscripts and the axiom reports.

The [observation after (13)](05_formalization/FORMAL_CORRESPONDENCE.md#entropy-after-an-edge-deletion) bounds the change in normalized entropy in both directions. Section 5.2 gives the exact cost of a negative occurrence. The [quantitative form of Lemma 5.3](05_formalization/FORMAL_CORRESPONDENCE.md#counting-private-edges) carries the bound through the vertex and edge exclusions.

## Research materials

* [Lean companion and build instructions](05_formalization/README.md) · [Formal correspondence](05_formalization/FORMAL_CORRESPONDENCE.md)
* [Suplemento en Lean](05_formalization/README.es.md) · [Correspondencia con el artículo](05_formalization/FORMAL_CORRESPONDENCE.es.md)
* [Build and axiom audit](05_formalization/STATUS.md) · [Internal audit](02_validation/AUDIT.md) · [References](02_validation/BIBLIOGRAPHY.md)
* [Reproduction instructions](03_reproducibility/README.md) · [Freeze](04_integrity/FREEZE.json) · [SHA-256 inventory](04_integrity/SHA256SUMS) · [Citation metadata](CITATION.cff)

The original proofs retain the working namespace `DLP.PaperD.Below`. The four initial aliases in [PaperE.lean](05_formalization/lean/PaperE.lean) export the results under `PaperE`. Paper D has its own companion.

[Series home](https://github.com/jtraverso/dense-triangle-decompositions)
