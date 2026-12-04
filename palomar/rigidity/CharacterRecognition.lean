module

public import DLP.Trades

@[expose] public section

namespace DLP.PaperC

open DLP Finset SimpleGraph TypedTriangle
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A nonzero even character on an ordinary lattice vector has a
triangle witness for the rigidity theorem. -/
theorem character_two_on_some_triangle (C : Complex V)
    (p : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4)
    (even : ∀ T, C.graph.IsNClique 3 T → p (ind (triEdges T)) = 0 ∨ p (ind (triEdges T)) = 2)
    {x : Sym2 V → ℤ} (hx : x ∈ Trades.faceLattice (C.graph.cliqueFinset 3))
    (hnz : p x ≠ 0) :
    ∃ a b c, C.graph.Adj a b ∧ C.graph.Adj a c ∧ C.graph.Adj b c ∧
      p (Trades.edgeVector a b) + p (Trades.edgeVector a c) + p (Trades.edgeVector b c) = 2 := by
  by_contra hnone
  have hker : Trades.faceLattice (C.graph.cliqueFinset 3) ≤ p.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T, hT, rfl⟩
    have ht := mem_cliqueFinset_iff.mp hT
    apply LinearMap.mem_ker.mpr
    rcases even T ht with hz | htwo
    · exact hz
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.card_eq
      obtain ⟨ab, ac, bc⟩ := is3Clique_triple_iff.mp ht
      change p (Trades.triangleVector a b c) = 2 at htwo
      rw [Trades.triangleVector_eq hab hac hbc, map_add, map_add] at htwo
      exact False.elim (hnone ⟨a, b, c, ab, ac, bc, htwo⟩)
  exact hnz (LinearMap.mem_ker.mp (hker hx))

/-- Agreement on graph triangles passes to every ordinary lattice vector. -/
theorem characters_agree_on_ordinary (C : Complex V)
    (p q : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4)
    (agree : ∀ T, C.graph.IsNClique 3 T → p (ind (triEdges T)) = q (ind (triEdges T)))
    {x : Sym2 V → ℤ} (hx : x ∈ Trades.faceLattice (C.graph.cliqueFinset 3)) :
    p x = q x := by
  have hker : Trades.faceLattice (C.graph.cliqueFinset 3) ≤ (p - q).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T, hT, rfl⟩
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr (agree T (mem_cliqueFinset_iff.mp hT))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker hx))

#print axioms character_two_on_some_triangle
#print axioms characters_agree_on_ordinary

end DLP.PaperC
