# Triangle decompositions in dense simplicial complexes: a shared Lean companion

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Shared formal companion · Preprint 1.0 · November 28, 2026  
Accompanies the DOIs 10.5281/zenodo.24611003, 10.5281/zenodo.24611007

## Abstract

This companion gives the Lean sources for the lattice criterion for integral triangle decompositions and the entropy estimate for their number. We identify the edge and face types, state what each endpoint quantifies over and give a route through the proofs from the two papers to the declarations. One source tree serves both papers. It contains the project-specific imports, the pinned toolchain and the mathlib dependency lock.

## 1. The two statements

For Paper A open **PaperAIntegralTriangleDecomposition.lean** and look for the declaration

~~~text
DLP.paperA_integral_triangle_decomposition
~~~

The complex has vertex type $\mathrm{Fin}\ n$. The density and the two nonnegative deficits are quantified after the order threshold. The input slack is any positive real. The first conclusion asserts finiteness of the quotient and bounds its cardinality by two. The second is conditional on its being nontrivial. It supplies a linear functional on the integer coordinates of the actual graph edges with values in $\mathbb Z/4$. The argument of the ordinary arithmetic predicate is defined on unordered vertex pairs. The map restricts this function to the edge subtype before evaluating it. On ordinary arithmetic vectors the evaluation is zero or two and vanishes exactly on lattice members. The final equivalence uses the indicator of the full edge set and a decomposition into allowed faces.

For Paper B open **PaperBEntropyEnumeration.lean** and look for

~~~text
DLP.paperB_entropy_enumeration
~~~

The common constant and threshold are chosen after $\sigma,s$ and before the host. The conclusion first produces positive unit-load weights maximizing the entropy against *every* nonnegative feasible competitor. The multiplicative upper bound holds for that host. Membership of the full indicator in the lattice implies both nonemptiness and the absolute error bound for the logarithm. The separate upper declaration gives a constant depending on $\sigma$ alone. In the assembly the upper and lower estimates may return different witnesses to the maximum. Testing each witness against the other in its maximizing inequality identifies their objective values.

## 2. Reading the encoding

The skeleton edge type is an unordered pair with a proof that the pair is present. The face type is a vertex set with a proof that it belongs to the complex. The unordered matrix has entry one for containment of the edge in the face and zero otherwise. Thus summing over the edge subtype introduces no orientation factor in the mass $|E|/3$. The typed encoding makes permitted host triangles correspond exactly to the faces of the complex. The predicate spelled **IsPhysical** means that the specified edge-set indicator belongs to the permitted lattice. A proof that a decomposition exists has a separate type. This distinction matters when subtracting a partial packing from a compatible host.

The formal sources retain their development names. Each row below points to an actual module in the archive. The direct imports and the SHA-256 of each file appear in **lean/imports.json**.

| Paper A | Entry module |
| --- | --- |
| Ordered witnesses, root symmetry and hard rows | R14HostSlices, R14HardSlices |
| Single-root absorption | R14SingleAbsorber |
| Pair placement and the supply of disjoint roots | R14PairPlacement, R14CubicSupply |
| Ordinary generators and short odd relations | R15OrdinaryGeneration, R15HostShortRelation |
| Quotient and mod-four functional | R14LatticeIndex, R14ModFourIndex |
| Physical switch and parity bank | R14HardPhysicalSwitch, R14IndexedBankPlacement |
| Ordinary refined catalog and installation | R11OrdinaryCatalogueInput, R14InstalledPhysicalReserve |
| Deterministic cover and fixed tolerance | R16DeterministicCover, R16FixedToleranceEndpoint |
| Uniform choice of the reserve | R14UniformReserveSupply, R16UniformSupplyEndpoint |

The ordinary catalog uses the refined absorption theorem of Delcourt and Postle. The multiplicity bound on the catalog is used when many private gadgets are installed. The weighted matching input is the pseudorandom matching theorem of Ehard, Glock and Joos, in the form used by the fixed-tolerance argument. The sources of these inputs and of the physical typed absorption infrastructure are included in the transitive source tree.

| Paper B | Entry module |
| --- | --- |
| Stationarity, relative entropy and link inversion | R10GibbsStationarity, R10GibbsKL, R10LinkPotential |
| Bounds on the potentials | R10UniformGibbs |
| Exposure of an edge, threshold tests and integral | R10HostPriorityTests, R10UpperEntropyIntegral |
| Deleting a reserve and comparing objectives | R10CountingEntropyTransfer |
| Stopped estimates and simultaneous good histories | R08PowerHistoryBudgets, R10PowerGoodHistories |
| Conflict-free reserve cover and physical completion | R11ReserveCoverLLL, R10PhysicalGibbsLowerBound |
| Installing the power-scale reserve | R14PowerPhysicalReserve |
| One-sided uniform estimates | PaperBUniformUpper, PaperBUniformLower |

To trace the saving exponent, start with **PaperBUniformLower**. The choice of exponents is passed to the good-history bound on the surviving subhost. Its degree estimate is used by the conflict-free cover. The sparse entropy transfer returns to the original host after this counting step. In the reverse direction, start with the integral in **R10UpperEntropyIntegral**. The parameter there is the square root of the face-weight cap. Substituting $W/n$ for the cap and $2|E|\le n^2$ in **PaperBUniformUpper** produces $\pi\sqrt W/6$ as the coefficient of $n^{3/2}$.

## 3. Source tree and reproduction

The archive contains 634 imported project modules, plus the short entry point **DenseTrianglePapers.lean**. Of the 634, 275 are in the present papers' development, 29 come from the DLP development, 224 from refined absorption and 106 from physical typed absorption. Following just the imports of the Paper A endpoint reaches 507. These numbers count modules, including shared definitions, and do not count theorem statements. The leaf imports from mathlib and the Lean distribution are listed separately. The package uses Lean 4.35.0-rc3 and mathlib revision

~~~text
c55e6e786f49471c72fbddbec5415808896aec1e
~~~

From the **lean** directory of the archive, the reproduction commands are

~~~sh
lake exe cache get
lake build DenseTrianglePapers
lake env lean DenseTrianglePapers.lean
~~~

These commands fetch the mathlib cache, build the shared library and print both axiom lists. Its entry module imports both endpoints. Paper B imports A and the one-sided counting modules. Both lines in **endpoint-audit.txt** list **propext**, **Classical.choice** and **Quot.sound**.

The archived Linux build of the joint entry point reproduced the two axiom reports. The source files and dependency pins in this edition match that build. Six extension modules were replayed separately, with 24 printed declarations. A separate clean build of the frozen R6 project reproduced the axiom reports for all 504 declarations in their original order. Each report lists only axioms from the same three-element set. The release records identify the source hashes and the kernel run for each of these checks.

### Fractional feasibility and the sparse reserve

For the larger intercepts, compare the discharging and optimized analytic modules in the DLP source tree with Proposition 1.2 of Paper A. The independent rational calculation in **research/check.py** expands the degree-six numerator on six intervals and computes every Bernstein coefficient. Its output records the minima and the exact slacks in the multipartite example. **research/check.wl** supplies the polynomial calculation in Wolfram Language.

The sparse reserve used in both papers is stated as Paper A, Lemma 6.1. The extension note in **research/EXTENSIONS.md** derives the conditional count, gives a nonextendible prescribed packing, and tests the proposed stability assertion under skeleton edits. The additional file **research/PrescribedPacking.lean** develops the deletion bijection. To check it after building the project, run the following command from the archive's **lean** directory.

~~~sh
lake env lean ../research/PrescribedPacking.lean
~~~

## 4. The vertex cut and prescribed faces

Paper A, Theorem 8.1 starts with the representative from Theorem 1.1. The declaration **paperA_cut_membership** takes the original density hypotheses and a nontrivial quotient. It produces vertex labels and proves the equivalence between membership of an ordinary triangle column and evenness of the four-label sum for a permitted filling vertex. The supporting declarations prove uniqueness of the labels up to translation and invariance of the odd edge coefficients under a change of lift. The reconstruction from six triangle bits is a written consequence of the tetrahedron calculation.

For Paper A, Corollary 8.2, **avoid_all_but_one** accepts the original compatible host and a set of retained faces. A bound on the number of deleted faces through each edge gives an exact decomposition after restoring at most one face. The separate index calculation proves stability for nested subgroups. For Paper B, Proposition 7.1, **extension_sum** proves the finite incidence count. The product estimates, the sharp example and the comparison with Tang and Zhao are written arguments.

The additional sources and their axiom reports are in **research/extensions/**. After the shared project has been built, copy **ExtensionLemmas.lean** and **FaceAvoidance.lean** from that folder to the project's **lean** directory. Run these commands there:

~~~sh
lake env lean -o .lake/build/lib/lean/ExtensionLemmas.olean ExtensionLemmas.lean
lake env lean FaceAvoidance.lean
~~~

These modules were checked separately against the compiled dependencies. The shared root imports the two main paper endpoints. The extra modules document the later extensions and are checked by the commands above.

## 5. Restricting the skeleton and prescribing a packing

Paper A, Proposition 8.3 uses **sparse_character_kernel** and **paperA_original_odd_character** in **ParityAfterPrescription.lean**. The first restricts the old mod-four character to the smaller skeleton and identifies its kernel. The second supplies an edge with an odd coefficient. The written proof shows that these labels recover the old cut on the new connected skeleton. **restore_character_face** and **paperA_residual_parity** cover the two completion alternatives. The example with two faces that are individually extendible is a written consequence.

For Paper B, Proposition 8.1, **entropy_response** identifies the change in the objective after deleting a packing. **divergence_le_load_sq** controls the entropy cost of rebalancing the surviving weights by the squared residual load defect, and **abs_entropy_response_le** combines the two costs. These declarations appear in **FixedPacking.lean**. The incidence estimate for the dense links and the application of the fractional formula to a compatible residual are given in the written proof. **RootedStar.lean** gives the one-step cardinal identity under interchange of partners and the product identity for successive prescriptions. **SmallSupport.lean** proves the bound on edges incident with few supported faces. Its input is the avoidance theorem in A. The logarithmic obstruction and the midpoint estimate for the rooted star are written deductions. The general counting identity retains the difference of the two counting remainders.

The archive contains the sources, proof notes and prior axiom reports in **research/fixed-packing/README.md** and **research/parity-after-prescription/README.md**. The sources are separate from the shared entry point. To reproduce the extension checks, copy **ExtensionLemmas.lean**, **FaceAvoidance.lean**, **ParityAfterPrescription.lean**, **FixedPacking.lean**, **RootedStar.lean** and **PrescribedPacking.lean** into the built Lean project. Elaborate **ExtensionLemmas.lean** and then **FaceAvoidance.lean** with the output option as above, so **ParityAfterPrescription.lean** can import them. The three other replay targets can be elaborated separately. To check **SmallSupport.lean**, first elaborate **FixedPacking.lean** with the output option and reuse the compiled **FaceAvoidance.lean**.

The explicit placement bounds in Paper A, Lemma 5.1, the quadratic range in Paper B, Proposition 7.1, and the host-level obstruction in Paper B, Proposition 8.3, are written deductions in this edition. The Lean entry for the averaged count proves the double-counting identity. The product bounds in the proof of Proposition 7.1 give the stated range.

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools

ChatGPT/Codex (OpenAI) assisted with the Lean development, the review of constants and the preparation of this manuscript. Lean and mathlib were used to check the formal statements identified in the shared companion. The author remains responsible for the arguments, citations, code and presentation.

## References

[1] M. Delcourt, T. Lesgourgues and L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. <https://arxiv.org/abs/2611.28360v1>

[2] M. Delcourt and L. Postle. *Refined absorption: a new proof of the existence conjecture*. <https://arxiv.org/abs/2402.17855>

[3] S. Ehard, S. Glock and F. Joos. *Pseudorandom hypergraph matchings*. Combinatorics, Probability and Computing 29 (2020), 868–885. <https://arxiv.org/abs/1907.09946>
