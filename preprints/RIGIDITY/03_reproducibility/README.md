# Reproducing the manuscript

Markdown is the editable source. The two TeX files use the preambles from the corresponding language editions of Paper A v1.0, with Latin Modern OpenType fonts and vector graphics from `01_manuscript/figures/`.

From this directory, run `python figures.py` with PyMuPDF to regenerate the vector diagrams and their PNG copies in both languages. To regenerate TeX, call `python typeset.py PANDOC TEMPLATE en` or `python typeset.py PANDOC TEMPLATE es` with Pandoc 3.14 and the matching [Paper A v1.0 TeX template](https://github.com/jtraverso/dense-triangle-decompositions/tree/v1.0/preprints/INTEGRAL/01_manuscript). From `01_manuscript/`, run `lualatex -interaction=nonstopmode -halt-on-error` twice on each TeX file. The [artifact manifest](../04_integrity/SHA256SUMS) records the edition files.

Run `python verify_release.py` from this directory to check the manifest and the correspondence with the archived Lean build. The [Lean companion](../05_formalization/README.md) gives the build instructions.
