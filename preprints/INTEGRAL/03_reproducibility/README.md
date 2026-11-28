# Reproducing the finite checks

Run **python check_cycle_absorber.py** in this directory to check all cycle lengths and the two orientations. With **--lists** it emits the complete labeled triangle lists in cycle-triangles.json. The off list partitions the private edges. The on list partitions the private edges together with the root cycle.

The shared source archive also contains the original rational checks in research/check.py and a Wolfram Language implementation of the polynomial calculation. Output from the Python checks is preserved in [finite-checks.json](../02_validation/finite-checks.json).

To regenerate the cycle figure, run **python draw_cycle_modes.py** with ReportLab installed. To typeset either paper, regenerate the TeX with **python scripts/typeset.py** from the repository root using Pandoc 3.12.1. Run Tectonic on the desired TeX file from its own directory. Figure PDFs and the series preambles are included.
