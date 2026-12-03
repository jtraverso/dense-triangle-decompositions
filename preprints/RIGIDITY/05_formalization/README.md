# Lean companion to Paper C · Preprint 1.0

The [Lean entry point](lean/PaperC.lean) and [axiom audit](lean/PaperCAxiomAudit.lean) are part of the 357-file source tree checked in the resumed build completed on December 3, 2026. The [formal correspondence](FORMAL_CORRESPONDENCE.md) maps the manuscript results to declarations. The [source receipt](evidence/source-receipt.json) supplies source hashes, dependency pins, and a list of direct external imports.

## Replay with prebuilt dependencies

Lake completed the Paper C build against prebuilt dependencies on the seventh attempt. The archived log contains six failed attempts followed by the successful invocation, which reused artifacts from the preceding attempts. The exit receipt and sixteen aggregate axiom reports correspond to the final invocation. Replaying it requires compatible Lean library artifacts from the earlier projects and Mathlib. Use Lean `4.35.0-rc3` and the revisions and archives pinned in the [source receipt](evidence/source-receipt.json).

- For `dense-triangle-papers`, use the [joint v1.0 Lean companion](https://github.com/jtraverso/dense-triangle-decompositions/tree/v1.0/preprints/INTEGRAL/05_formalization).
- For `steiner-bicolorings`, use [CDR III's Lean v1.0 archive](https://github.com/jtraverso/cdr-steiner-preprints/releases/download/paper-iii-v1.0/CDRIII_Lean_v1.0.zip). The [per-file digest manifest](evidence/CDRIII-source-SHA256SUMS) uses paths from the public archive. After extracting the ZIP, run `sha256sum -c /path/to/CDRIII-source-SHA256SUMS` from its extraction directory to check all 1,307 Lean sources.
- For `refined-absorption`, the seven-module source closure of `RefinedAbsorption.Kirkman` matches the joint v1.0 companion. Use that archive for the corresponding sources. The source receipt records the upstream revision containing the Kirkman module and the individual source digests.
- For `physical-typed-absorption` and the Mathlib ecosystem, use the pinned revisions in the source receipt.

Create a JSON file that maps each name in `dependency_artifact_roots` in the source receipt to the absolute path of its prebuilt Lean library directory. For a typical Lake project this is `.lake/build/lib/lean` inside that project's checkout. A directory must contain its module paths starting at the top namespace. Keep this machine-specific file outside the review directory.

From `05_formalization/`, configure the local dependencies with `python configure_dependencies.py /path/to/artifacts.json`. The script checks each direct external import against the assigned artifact directory. Then run the audit from the Lean project directory.

```sh
cd lean
lake --no-cache build +PaperCAxiomAudit:olean
```

The [build evidence](evidence/rebuild.log) covers the audited snapshot. A replay on another machine requires the matching dependency artifacts and their transitive imports.

The order arithmetic in Corollary 2.3 can be checked separately from the same `lean/` directory with `lean CompleteOrderArithmetic.lean`. This module imports Lean's arithmetic tactic. The accompanying axiom report records that check.
