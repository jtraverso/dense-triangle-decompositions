# Triangle decompositions in dense simplicial complexes

This branch is the Palomar comparison project for the two main theorems. The [published preprint 1.0](https://github.com/jtraverso/dense-triangle-decompositions/releases/tag/v1.0) contains the edition and its checksum manifests. The code license is [Apache-2.0](LICENSE), and the [manuscript rights notice](publication/MANUSCRIPT_RIGHTS.md) covers the accompanying publications.

**Juan Pablo Traverso Gianini · Preprints 1.0 · November 28, 2026**

Paper A determines when a dense graph admits a decomposition using a prescribed family of triangles. It gives a lattice criterion and identifies the single possible additional parity obstruction. Paper B counts the decompositions of a compatible host through the maximum entropy of its permitted fractional decompositions. The two papers share one Lean source archive.

| Document | Language | Markdown | LaTeX | PDF |
| --- | --- | --- | --- | --- |
| Paper A | English | [MD](preprints/INTEGRAL/01_manuscript/integral_en.md) | [TEX](preprints/INTEGRAL/01_manuscript/integral_en.tex) | [PDF](preprints/INTEGRAL/01_manuscript/integral_en.pdf) |
| Paper A | Español | [MD](preprints/INTEGRAL/01_manuscript/integral_es.md) | [TEX](preprints/INTEGRAL/01_manuscript/integral_es.tex) | [PDF](preprints/INTEGRAL/01_manuscript/integral_es.pdf) |
| Paper B | English | [MD](preprints/ENTROPY/01_manuscript/entropy_en.md) | [TEX](preprints/ENTROPY/01_manuscript/entropy_en.tex) | [PDF](preprints/ENTROPY/01_manuscript/entropy_en.pdf) |
| Paper B | Español | [MD](preprints/ENTROPY/01_manuscript/entropy_es.md) | [TEX](preprints/ENTROPY/01_manuscript/entropy_es.tex) | [PDF](preprints/ENTROPY/01_manuscript/entropy_es.pdf) |
| Shared Lean companion | English | [MD](preprints/INTEGRAL/05_formalization/companion_en.md) | [TEX](preprints/INTEGRAL/05_formalization/companion_en.tex) | [PDF](preprints/INTEGRAL/05_formalization/companion_en.pdf) |
| Shared Lean companion | Español | [MD](preprints/INTEGRAL/05_formalization/companion_es.md) | [TEX](preprints/INTEGRAL/05_formalization/companion_es.tex) | [PDF](preprints/INTEGRAL/05_formalization/companion_es.pdf) |


## Research materials

- [Joint distribution, including both papers and the complete source freeze](archives/dense-triangle-decompositions-v1.0.zip) · [SHA-256](archives/dense-triangle-decompositions-v1.0.zip.sha256)
- [Lean source archive](preprints/INTEGRAL/05_formalization/dense-triangle-lean-v1.0.zip) · [build and replay provenance](preprints/INTEGRAL/02_validation/lean/provenance.json)
- [Two cycle-absorber partitions for each of four cycle lengths](preprints/INTEGRAL/03_reproducibility/cycle-triangles.json) · [finite verifier](preprints/INTEGRAL/03_reproducibility/check_cycle_absorber.py)
- [Internal review and scope](publication/AUDIT.md) · [machine-readable audit](publication/JOINT_RELEASE_AUDIT.json)
- [Citations and article identifiers](CITATION.md) · [series and editions](SERIES.md)

The historical R6 build and its 504 declaration checks passed in a separate [replay](preprints/INTEGRAL/02_validation/lean/historical-r6-replay.zip). The main paper endpoints retain their [original clean-build evidence](preprints/INTEGRAL/02_validation/lean/clean-build-evidence.zip).

To verify a checkout, run **python scripts/verify_release.py** from its root. The script checks digests, source identity, formula correspondence, the finite gadget and the distribution inventory. The companion gives the commands for readers who wish to reproduce the Lean build.
