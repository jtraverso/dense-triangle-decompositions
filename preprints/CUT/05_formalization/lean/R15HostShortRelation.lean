module

public import R15BoundedGeneration

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

private theorem signedEdgeDegree_edgeVector (a b v : V) :
    signedEdgeDegree (Trades.edgeVector a b) v = if v ∈ s(a,b) then 1 else 0 := by
  unfold signedEdgeDegree
  rw [sum_eq_single s(a,b)]
  · simp [Trades.edgeVector, TypedTriangle.ind]
  · intro e _ he
    simp [Trades.edgeVector, TypedTriangle.ind, he]
  · simp

private theorem signedEdgeDegree_add (f g : Sym2 V → ℤ) (v : V) :
    signedEdgeDegree (f+g) v = signedEdgeDegree f v+signedEdgeDegree g v := by
  unfold signedEdgeDegree
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by split <;> simp)

/-- An ordinary triangle column obeys the arithmetic conditions. -/
theorem clique_vector_arithmetic {G : SimpleGraph V} {T : Finset V}
    (hT : G.IsNClique 3 T) :
    OrdinaryArithmetic G (TypedTriangle.ind (TypedTriangle.triEdges T)) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    apply ite_eq_right
    intro h
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha,hb,hab⟩ := TypedTriangle.mem_triEdges.mp h
      exact he (hT.isClique ha hb hab)
  · intro v
    obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hT.card_eq
    obtain ⟨hab,hac,hbc⟩ := is3Clique_triple_iff.mp hT
    change Even (signedEdgeDegree (Trades.triangleVector a b c) v)
    rw [Trades.triangleVector_eq hab.ne hac.ne hbc.ne,
      signedEdgeDegree_add,signedEdgeDegree_add]
    simp only [signedEdgeDegree_edgeVector,Sym2.mem_iff]
    by_cases hva : v = a
    · subst v
      simp [hab.ne,hac.ne]
    by_cases hvb : v = b
    · subst v
      simp [hab.ne.symm,hbc.ne]
    by_cases hvc : v = c
    · subst v
      simp [hac.ne.symm,hbc.ne.symm]
    simp [hva,hvb,hvc]
  · rw [edge_indicator_mass,TypedTriangle.card_triEdges_three hT.card_eq]
    norm_num

/-- The short parity relation on the physical host, or an additive parity
character agreeing with the marks on all ordinary triangle columns. -/
theorem host_short_odd_relation_or_character (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order) (e₀ : ↥C.graph.edgeFinset)
    (bit : (Finset V → ℤ) →ₗ[ℤ] ZMod 2) :
    (∃ χ : (Sym2 V → ℤ) → ZMod 2,
      (∀ f g, OrdinaryArithmetic C.graph f → OrdinaryArithmetic C.graph g →
        χ (f+g) = χ f+χ g) ∧
      ∀ T, C.graph.IsNClique 3 T →
        χ (TypedTriangle.ind (TypedTriangle.triEdges T)) = bit (triangleUnit T)) ∨
    ∃ r ∈ ordinaryCoefficientSubmodule C.graph,
      signedTriangleIncidence r = 0 ∧ bit r = 1 ∧ coefficientL1 r ≤ 1822 := by
  obtain ⟨Q,hQ,hadd⟩ := fixed_ordinary_arithmetic_certificate C hdegree hspace e₀
  let col (T : Finset V) := TypedTriangle.ind (TypedTriangle.triEdges T)
  by_cases h : ∀ T, C.graph.IsNClique 3 T → bit (Q (col T)) = bit (triangleUnit T)
  · refine Or.inl ⟨fun f => bit (Q f),?_,h⟩
    intro f g hf hg
    exact (congrArg bit (hadd f g hf hg)).trans (map_add bit _ _)
  · push Not at h
    obtain ⟨T,hT,hbit⟩ := h
    obtain ⟨hm,hcost,hinc⟩ := hQ (col T) (clique_vector_arithmetic hT)
    have hu : triangleUnit T ∈ ordinaryCoefficientSubmodule C.graph := by
      simpa [triangleListCoefficients] using
        triangleList_mem_coefficients C.graph [T] (by simpa using hT)
    have hunit : coefficientL1 (triangleUnit T) ≤ 1 := by
      simpa [triangleListCoefficients] using triangleList_coefficient_bound [T]
    have huinc : signedTriangleIncidence (triangleUnit T) = col T := by
      simpa [triangleListCoefficients,col] using triangleList_incidence [T]
    have hcol : coefficientL1 (col T) = 3 := by
      have h : coefficientL1 (col T) = ∑ e, col T e := by
        apply sum_congr rfl
        intro e _
        apply abs_of_nonneg
        unfold col TypedTriangle.ind
        split <;> norm_num
      rw [h]
      dsimp only [col]
      rw [edge_indicator_mass,TypedTriangle.card_triEdges_three hT.card_eq]
      norm_num
    let r := triangleUnit T-Q (col T)
    refine Or.inr ⟨r,(ordinaryCoefficientSubmodule C.graph).sub_mem hu hm,?_,?_,?_⟩
    · simp only [r,map_sub,huinc,hinc,sub_self]
    · have hb : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases hb (bit r) with hz | ho
      · rw [show r = triangleUnit T-Q (col T) from rfl,map_sub] at hz
        exact (hbit (sub_eq_zero.mp hz).symm).elim
      · exact ho
    · rw [hcol] at hcost
      exact (coefficientL1_sub_le _ _).trans (by linarith only [hunit,hcost])

end
end DLP.Round15

#print axioms DLP.Round15.host_short_odd_relation_or_character
#print axioms DLP.Round15.clique_vector_arithmetic
