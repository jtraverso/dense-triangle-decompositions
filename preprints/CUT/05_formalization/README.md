# Paper E · Lean companion

[Español](README.es.md) · [Formal status](STATUS.md) · [Statement index](FORMAL_CORRESPONDENCE.md) · [Entry point](lean/PaperE.lean) · [Input hashes](inputs.json) · [Dependencies](dependencies.json)

Paper E is the fifth paper in the [series on triangle decompositions and combinatorial enumeration](https://github.com/jtraverso/dense-triangle-decompositions/blob/main/SERIES.md). The original proofs retain the working namespace `DLP.PaperD.Below`. The four original names in `PaperE.lean` are aliases of those declarations. The published Paper D concerns fractional demands and has its own companion.

See [STATUS.md](STATUS.md) for the build and axiom audit.

The project includes 682 Lean source files. Its only package dependency is Mathlib with the eight packages in its manifest. Earlier project objects are unnecessary. The [Lake configuration](lean/lakefile.toml) and [manifest](lean/lake-manifest.json) fix the inputs. Use Lean 4.35.0-rc3 with Mathlib at `c55e6e786f49471c72fbddbec5415808896aec1e`.

[Index of the twelve numbered results and both examples](FORMAL_CORRESPONDENCE.md) · [JSON](COVERAGE.json)

## Rebuild

Begin with a fresh copy of this directory. Run these commands in `lean` using Elan and a short path on Windows. The first command downloads the public Mathlib cache if needed. It may be omitted when the pinned dependencies and their cache are already available.

~~~text
lake exe cache get
lake --fail-fast build PaperE
lake --no-build build PaperE
lake env lean PaperE.lean
~~~

The final command displays the four original aliases and requests 72 distinct axiom reports. These include [Theorem 1.1](lean/PaperE.lean#L235) with the upper constant chosen before the exponent, and the three results for Corollary 5.4 on [replacement](lean/PaperE.lean#L121), [cost](lean/PaperE.lean#L152), and [lattice membership](lean/PaperE.lean#L206). Run the following command from 05_formalization to check the inputs, the complete object set, and the axiom output independently with Python 3.11 or later.

~~~text
python -B audit.py
~~~

The audit fails if a source file changes, a requested declaration is missing, the output contains an unapproved axiom or a project source uses an admission. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The imported mathematical results are theorems with proof terms.

## Sources and attribution

The [source inventory](sources.json) assigns every module to an input project. The names in the source are retained to preserve the original statements.

* The [dense series](https://github.com/jtraverso/dense-triangle-decompositions/tree/36942fd1f3366864f66ad5a627b218ca8dfd3139) includes the entropy, packing, completion and refined absorption sources. See [LICENSE-Series](lean/LICENSE-Series) and [LICENSE-Refined](lean/LICENSE-Refined).
* The [DLP project](https://github.com/jtraverso/dlp-triangle-decompositions-lean/tree/73bdcd7dd36c02062a86f8d7e1f771c8e376b34c), [typed absorption](https://github.com/jtraverso/physical-typed-absorption/tree/9d36e80d75d81d9eabbfacd370dc4394b54e3d52) and [Nash–Williams I](https://github.com/jtraverso/nash-williams-lean/tree/2603197abdbf0a600ec663f6f046f70fbd209d4a) supply earlier arguments. See [LICENSE-DLP](lean/LICENSE-DLP), [LICENSE-Physical](lean/LICENSE-Physical) and [LICENSE-NW](lean/LICENSE-NW). The assembled [Unified](lean/Unified.lean) uses one copy of the shared Farkas lemma.
* Q. Liu, [Fractional triangle decompositions of balanced tripartite graphs](https://doi.org/10.5281/zenodo.25654564), CC BY 4.0. The tripartite arguments in [Incidence](lean/Tripartite/Incidence.lean) and [WeightedCheck](lean/WeightedCheck.lean) are adapted from [Liu's sources](https://github.com/thriller1982/fractional-tripartite-triangles/tree/99ee6fcb5126121c02a39c4e3cf370cc9ad32986) with the demand and complex arguments of Paper D. See [LICENSE-Liu](lean/LICENSE-Liu).
