# The exact Steiner triple system codegree threshold

This project compares two results from Paper C of the series on triangle
decompositions and combinatorial enumeration. On a complete skeleton,
decomposing the edges into permitted faces is exactly finding a spanning
Steiner triple system in the prescribed three-uniform hypergraph.

- Theorem 1.1 gives the forcing threshold `⌊3n/4⌋ − 1` at every sufficiently
  large order `n ≡ 1, 3 (mod 6)`. It also constructs an example with no system
  at minimum pair codegree at least `⌊3n/4⌋ − 2`.
- Theorem 1.2 considers a system-free host with at most `M` missing completions
  per pair and `200 M ≤ 51 n`. It bounds the size of the symmetric difference
  from a system-free extremal example on the original vertices.

Lee introduced the four-class obstruction. The proof combines a quantitative
analysis of this obstruction with the integral existence and lattice results
of Paper A. The exact integer cutoff strengthens the asymptotic forcing
statement in Delcourt, Lesgourgues, and Postle, Corollary 1.6.

The compared statements use the finite complex and typed-incidence definitions
from the series. The proof modules are drawn from the Paper C companion and
its pinned upstream sources. The two entry modules are elaborated separately.
The companion also covers mixed stability and the certificate theorem for Lee
equality models, including the three- and four-block cases.

[Manuscript and formal companion](https://github.com/jtraverso/dense-triangle-decompositions/releases/tag/paper-c-v1.0-corrected) · [Zenodo deposit](https://doi.org/10.5281/zenodo.24788612)
