# Verifying Paper D

Run `python -B verify_release.py` in this directory with Python 3.10 or later. The program checks the manifest, the displayed formulas in both source formats, the two Table 1 calculations, the source and object inventories, and the 13 axiom reports from the joint import. The object inventory records hashes from the author's build. For a new Lean build, follow [the companion instructions](../05_formalization/README.md).

## Reproducing Table 1

Run the following commands in this directory using Python 3.10 or later with assertions enabled.

    python -B replay25.py
    python -B crosscheck.py

The first program compares rational interpolation with direct polynomial expansion. The second compares the boxes with the Certo Math 0.41.0 payloads and the tests in Global.lean. Only the local generator path in the payloads has been shortened. The 25 leaves consist of 22 kernel sign tests and three domain exclusions. These calculations do not run Lean.

## Typesetting

The manuscript directory contains both complete editions and the figure. Compile demand_en.tex or demand_es.tex there twice with XeLaTeX, or use Tectonic with the same package set. The Spanish edition uses Spanish Babel. To regenerate the TeX from Markdown in a working copy, run the following commands from this directory with Pandoc 3.12.1 on the search path.

    python -B typeset.py en
    python -B typeset.py es

The distributed PDF files have fixed checksums. A new typesetting run can differ in timestamps or fonts. Run the inventory check on an unmodified copy.
