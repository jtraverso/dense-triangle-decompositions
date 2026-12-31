# Paper D · Lean companion

[Español](README.es.md) · [Statement index](FORMAL_CORRESPONDENCE.md) · [Paper D](https://doi.org/10.5281/zenodo.25852581)

The root is [PaperD.lean](lean/PaperD.lean). The source tree includes the proofs used from the earlier projects. Mathlib and its standard dependencies are the only package inputs. The host, slack and packing conditions are mathematical hypotheses of the statements. No previously built project object is an input.

Use Lean 4.35.0-rc3 and a Mathlib checkout at c55e6e786f49471c72fbddbec5415808896aec1e. The [dependency record](dependencies.json) gives the revision of Mathlib and each of the eight packages in its Lake manifest. Use a Lake packages directory containing these checkouts side by side, with the corresponding Mathlib build cache. Run from 05_formalization/lean so that Elan selects the local toolchain.

    python rebuild.py /absolute/path/to/.lake/packages /absolute/path/to/new-output

Use an empty, previously nonexistent output path outside the lean directory. After an interruption the same command with --resume checks the input inventory and the completed module hashes. Run without Python optimization. The final log includes signatures and axiom reports. The script uses lean directly with a restricted search path.

## Attribution

Q. Liu, [Fractional triangle decompositions of balanced tripartite graphs](https://github.com/thriller1982/fractional-tripartite-triangles/tree/99ee6fcb5126121c02a39c4e3cf370cc9ad32986), [version 1.2.0](https://doi.org/10.5281/zenodo.25654564), CC BY 4.0. Tripartite/Incidence.lean and the tripartite arguments assembled in WeightedCheck.lean are adapted from that development. The assembly adds the demand and complex arguments. See LICENSE-Liu.

The companion includes sources from the author's [DLP formalization](https://github.com/jtraverso/dlp-triangle-decompositions-lean/tree/73bdcd7dd36c02062a86f8d7e1f771c8e376b34c), the [earlier papers](https://github.com/jtraverso/dense-triangle-decompositions) and the typed absorption project. See the license files in lean. The declaration clippedRadius denotes the explicit rational function. The name radius denotes the universal supremum in DLP.LiuBridge and the prescription bound in DLP.Prescription.
