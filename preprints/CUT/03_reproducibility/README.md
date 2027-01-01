# Reproducing Paper E

The English and Spanish editions share the same formal development. From the CUT directory, run the following on an unmodified distribution with Python 3.11 or later.

~~~text
python -B 03_reproducibility/verify_release.py
~~~

This checks the paper inventory, corresponding formulas, both finite computations, the Lean source hashes and the evidence from the build and axiom audit. To repeat the Lean build itself, use the [companion instructions](../05_formalization/README.md).

## Manuscripts

The Markdown in 01_manuscript governs the text. Its two native tables become booktabs tables. The pictures in the PDF are drawn directly in TikZ. The PNG previews were rendered from the same drawing instructions. The delivered TeX includes the drawings and compiles on its own.

From the CUT directory, with Python 3.12, Pandoc 3.12.1 and Tectonic available on the path, run the following in a working copy.

~~~text
python -B 03_reproducibility/typeset.py en
cd 01_manuscript
tectonic -r 2 --keep-logs cut_en.tex
~~~

Use `es` and `cut_es.tex` for the Spanish edition. The conversion helper accepts a path to Pandoc as its second argument. The template is [series_en.tex](layout/series_en.tex). The release PDFs were compiled with XeLaTeX (TeX Live 2026). For the release workflow, replace the Tectonic command with three runs of xelatex -halt-on-error cut_en.tex and repeat for Spanish. Font or package versions and PDF timestamps can affect binary identity. Use the supplied manifest to verify the original files before regenerating them.

## Finite check

From CUT, run the following without Python optimization.

~~~text
python -B 03_reproducibility/check_hinges.py
~~~

The script uses only the standard library and functions from the included check_octa.py. Compare [the saved output](../02_validation/crosscheck.txt). Each of the four cycle lengths has nine fixed choices of the two hinge types and orientations and 24 deterministic mixed tests. The tests check disjointness, permitted faces and the two partitions on these finite examples. They supply no premise about the existence of configurations in large graphs.

The [formal companion](../05_formalization/README.md) records the exact scope of the Lean evidence. The manuscript compilation and finite checks do not run Lean.

Run `python -B 03_reproducibility/check_five_parts.py` from CUT to repeat the [five-part example checks](../02_validation/five_parts.txt). Each of the seven groups consists of independent twins. Holding the other groups fixed makes the cut size affine in the number of vertices of this group on one side. Thus testing whole-group cuts suffices.
