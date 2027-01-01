# Triangle decompositions in dense simplicial complexes

**Juan Pablo Traverso Gianini · Preprints 1.0**

Paper A determines when a dense graph admits a decomposition using a prescribed family of triangles. It gives a lattice criterion and identifies the single possible additional parity obstruction. Paper B counts the decompositions of a compatible host through the maximum entropy of its permitted fractional decompositions. The two papers share one Lean source archive.

Paper C determines the exact minimum codegree that forces a Steiner triple system at sufficiently large admissible orders. It proves stability of the Lee obstruction and gives decomposition criteria for the resulting block models. [Paper C and its Lean companion](preprints/RIGIDITY) · [Read on alphaXiv](https://www.alphaxiv.org/abs/2612.steiner-triple-system-lee-obstruction) · [10.5281/zenodo.24788612](https://doi.org/10.5281/zenodo.24788612)

[Paper D](preprints/DEMAND) determines how far the edge demands may vary independently in a fractional triangle decomposition. The best linear coefficient valid for all positive slacks is 1/3. As the slack tends to zero, the optimal radius divided by the slack tends to 1/2. Section 8 evaluates the change in maximum entropy under a prescription, continuing Paper B. [Release](https://github.com/jtraverso/dense-triangle-decompositions/releases/tag/paper-d-v1.0) · [Read on alphaXiv](https://www.alphaxiv.org/abs/2612.fractional-triangle-decomposition-demands) · [10.5281/zenodo.25852581](https://doi.org/10.5281/zenodo.25852581)

[Paper E](preprints/CUT) counts decompositions into permitted triangles when the minimum degree falls slightly below three quarters of the order and every cut stays a fixed distance below the maximum. The error in the logarithm is subquadratic. [Release](https://github.com/jtraverso/dense-triangle-decompositions/releases/tag/paper-e-v1.0) · [Read on alphaXiv](https://www.alphaxiv.org/abs/2701.permitted-triangle-decompositions-cut-condition) · [10.5281/zenodo.25878152](https://doi.org/10.5281/zenodo.25878152)

| Document | Language | Markdown | LaTeX | PDF |
| --- | --- | --- | --- | --- |
| Paper A | English | [MD](preprints/INTEGRAL/01_manuscript/integral_en.md) | [TEX](preprints/INTEGRAL/01_manuscript/integral_en.tex) | [PDF](preprints/INTEGRAL/01_manuscript/integral_en.pdf) |
| Paper A | Español | [MD](preprints/INTEGRAL/01_manuscript/integral_es.md) | [TEX](preprints/INTEGRAL/01_manuscript/integral_es.tex) | [PDF](preprints/INTEGRAL/01_manuscript/integral_es.pdf) |
| Paper B | English | [MD](preprints/ENTROPY/01_manuscript/entropy_en.md) | [TEX](preprints/ENTROPY/01_manuscript/entropy_en.tex) | [PDF](preprints/ENTROPY/01_manuscript/entropy_en.pdf) |
| Paper B | Español | [MD](preprints/ENTROPY/01_manuscript/entropy_es.md) | [TEX](preprints/ENTROPY/01_manuscript/entropy_es.tex) | [PDF](preprints/ENTROPY/01_manuscript/entropy_es.pdf) |
| Paper C | English | [MD](preprints/RIGIDITY/01_manuscript/rigidity_en.md) | [TEX](preprints/RIGIDITY/01_manuscript/rigidity_en.tex) | [PDF](preprints/RIGIDITY/01_manuscript/rigidity_en.pdf) |
| Paper C | Español | [MD](preprints/RIGIDITY/01_manuscript/rigidity_es.md) | [TEX](preprints/RIGIDITY/01_manuscript/rigidity_es.tex) | [PDF](preprints/RIGIDITY/01_manuscript/rigidity_es.pdf) |
| Paper D | English | [MD](preprints/DEMAND/01_manuscript/demand_en.md) | [TEX](preprints/DEMAND/01_manuscript/demand_en.tex) | [PDF](preprints/DEMAND/01_manuscript/demand_en.pdf) |
| Paper D | Español | [MD](preprints/DEMAND/01_manuscript/demand_es.md) | [TEX](preprints/DEMAND/01_manuscript/demand_es.tex) | [PDF](preprints/DEMAND/01_manuscript/demand_es.pdf) |
| Paper E | English | [MD](preprints/CUT/01_manuscript/cut_en.md) | [TEX](preprints/CUT/01_manuscript/cut_en.tex) | [PDF](preprints/CUT/01_manuscript/cut_en.pdf) |
| Paper E | Español | [MD](preprints/CUT/01_manuscript/cut_es.md) | [TEX](preprints/CUT/01_manuscript/cut_es.tex) | [PDF](preprints/CUT/01_manuscript/cut_es.pdf) |
| Lean companion A–B | English | [MD](preprints/INTEGRAL/05_formalization/companion_en.md) | [TEX](preprints/INTEGRAL/05_formalization/companion_en.tex) | [PDF](preprints/INTEGRAL/05_formalization/companion_en.pdf) |
| Lean companion A–B | Español | [MD](preprints/INTEGRAL/05_formalization/companion_es.md) | [TEX](preprints/INTEGRAL/05_formalization/companion_es.tex) | [PDF](preprints/INTEGRAL/05_formalization/companion_es.pdf) |


## Research materials

- [Papers A and B, joint distribution and Lean sources](archives/dense-triangle-decompositions-v1.0.zip) · [SHA-256](archives/dense-triangle-decompositions-v1.0.zip.sha256)
- [Paper C distribution](archives/rigidity-preprint-1.0.zip) · [SHA-256](archives/rigidity-preprint-1.0.zip.sha256) · [Internal audit](preprints/RIGIDITY/02_validation/AUDIT.md)
- [Paper E distribution](archives/cut-preprint-1.0.zip) · [SHA-256](archives/cut-preprint-1.0.zip.sha256) · [Internal audit](preprints/CUT/02_validation/AUDIT.md) · [Lean companion](preprints/CUT/05_formalization)
- [Paper D distribution](archives/demand-preprint-1.0.zip) · [SHA-256](archives/demand-preprint-1.0.zip.sha256) · [Internal audit](preprints/DEMAND/02_validation/AUDIT.md) · [Lean companion](preprints/DEMAND/05_formalization)
- [Lean source archive for Papers A and B](preprints/INTEGRAL/05_formalization/dense-triangle-lean-v1.0.zip) · [build and replay provenance](preprints/INTEGRAL/02_validation/lean/provenance.json)
- [Two cycle-absorber partitions for each of four cycle lengths](preprints/INTEGRAL/03_reproducibility/cycle-triangles.json) · [finite verifier](preprints/INTEGRAL/03_reproducibility/check_cycle_absorber.py)
- [Internal review and scope](publication/AUDIT.md) · [machine-readable audit](publication/JOINT_RELEASE_AUDIT.json)
- [Citations and article identifiers](CITATION.md) · [series and editions](SERIES.md)

The historical R6 build and its 504 declaration checks passed in a separate [replay](preprints/INTEGRAL/02_validation/lean/historical-r6-replay.zip). The main paper endpoints retain their [original clean-build evidence](preprints/INTEGRAL/02_validation/lean/clean-build-evidence.zip).

To verify a checkout, run **python scripts/verify_release.py** from its root. The script checks digests, source identity, formula correspondence, the finite gadget and the distribution inventory. The companion gives the commands for readers who wish to reproduce the Lean build.
