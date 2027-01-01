# Paper E · Preprint 1.0 · Review record

This is the fifth paper in the [series](https://github.com/jtraverso/dense-triangle-decompositions/blob/main/SERIES.md).

**PASS** · [Clean build and axiom audit](../05_formalization/STATUS.md). The 682 modules were rebuilt from source using the pinned Mathlib cache. All [72 entry point declarations](../05_formalization/evidence/axioms.log) use only `propext`, `Classical.choice`, and `Quot.sound`. The [coverage index](../05_formalization/COVERAGE.json) matches the twelve numbered statements in each language.

| Check | Result |
| --- | --- |
| Series and attribution | PASS. Section 1.1 cites Paper D as released. The discussion before Lemma 3.2 distinguishes the scope of its Theorem 8.3. The [source review](BIBLIOGRAPHY.md) identifies the formal upper bound separately. |
| Corollary 5.4 | PASS. Two partitions yield a difference of at most six and five allowed columns. The signed certificate for arbitrary integer vectors costs at most 16,741 times the edge norm before replacement and 184,151 times that norm afterwards. The argument uses the cut hypothesis in the original graph. |
| Entropy after (13) | PASS. The tangent bound uses the original maximizer. Each deleted edge loses one unit of load and reduces the total mass by one third. The opposite inequality uses the repair with a sufficiently small linear deletion allowance. See the [proof and scope](../05_formalization/FORMAL_CORRESPONDENCE.md#entropy-after-an-edge-deletion). |
| Piece cost | PASS. The [exact count](../05_formalization/FORMAL_CORRESPONDENCE.md#counting-private-edges) uses the negative occurrences of a specified certificate. Carrying it through the induced subgraph gives the quantitative form of Lemma 5.3. |
| Five-part families | PASS. Lean proves the two graph constructions, the common orders for rational parameters, and the counting application. See the [statement index](../05_formalization/FORMAL_CORRESPONDENCE.md). |
| Ordered configurations | PASS. The proof outline gives the two walks, the role of edit distance and the loss from collisions. The distinctness condition is part of the count. The private edges computed from both columns agree with the thirteen edges of each Lean model. |
| Finite checks | PASS. For each of four cycle lengths all nine fixed and 24 mixed cases passed. See the [output](crosscheck.txt). |
| Typesetting | PASS. The [English](TYPESETTING.json) and [Spanish](TYPESETTING.es.json) records give the PDF, TeX, and Markdown hashes. Both editions have two tables, two diagrams, 29 numbered equations, and 15 references. All fonts are embedded and all PDF destinations match the Markdown. See the [English](cut_en.log) and [Spanish](cut_es.log) logs. |
| Language comparison | PASS. The editions have the same 83 displays and 897 inline expressions in order, allowing for four translated labels in the displays. The bibliographies agree. |

## The example in Section 1

The two largest part sizes add to $(7/16+3x/4)n$. The common neighborhood of an edge has at least $(9/16-3x/4)n$ vertices. Subtract the allowance for missing faces, multiply by three and subtract twice the maximum degree. The remaining fraction is at least $1/16-11x/4-3\eta$, greater than $1/200$ when $x<1/100$ and $\eta\le1/100$. Thus Liu's local test applies although the global slack in D is negative. The deletion variant fails the local test while preserving the cut, degree and divisibility conditions. See the [calculation](FIVE_PARTS.md) and the [finite checks](five_parts.txt).

## Scope

The degree and cut assumptions of E and the positive slack condition of D are incomparable. For large complete graphs with all faces present the slack is positive and the maximum cut is too large. The five-part example gives the reverse separation.

The proof in the manuscript uses the existence of a divisible remainder after a choice of packing. It does not compute the probability that an arbitrary small packing extends. This audit makes no claim about external endorsement or priority.

## Release check

The DOI and the reference to the two-sided estimate in Cut.lean were added in both languages. Both PDFs were rebuilt with XeLaTeX. Each has 23 distinct URI targets matching the source. The release check reused the clean-build evidence and the 72 declaration reports. The Lean sources are unchanged.
