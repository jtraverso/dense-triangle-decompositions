module

public import PaperAIntegralTriangleDecomposition
public import SlackTransferResidual

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle Round14 Round15
open Classical

noncomputable section

/-- The usual graph divisibility conditions give ordinary arithmetic
for the graph edge indicator. -/
theorem ordinaryArithmetic_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdegree : ∀ v, Even (G.degree v)) (hedges : 3 ∣ G.edgeFinset.card) :
    OrdinaryArithmetic G (ind G.edgeFinset) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp [ind, mem_edgeFinset, he]
  · intro v
    have hval : signedEdgeDegree (ind G.edgeFinset) v =
        (G.degree v : ℤ) := by
      rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]
      unfold signedEdgeDegree
      calc
        _ = ∑ e ∈ G.edgeFinset, if v ∈ e then ind G.edgeFinset e else 0 :=
          (sum_subset (subset_univ _) (fun e _ he => by simp [ind, he])).symm
        _ = ∑ e ∈ G.edgeFinset, if v ∈ e then (1 : ℤ) else 0 :=
          sum_congr rfl (fun e he => by simp [ind, he])
        _ = _ := by simp
    rw [hval]
    exact_mod_cast hdegree v
  · simp only [ind, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hedges

private theorem latticeQuotient_nontrivial_of_not_permitted {V : Type*} [Fintype V]
    (C : Complex V) {x : Sym2 V → ℤ}
    (hspan : x ∈ Trades.faceLattice (C.graph.cliqueFinset 3))
    (hxnot : x ∉ lattice (TypedEncoding.host C) (TypedEncoding.types C)) :
    Nontrivial (LatticeQuotient C) := by
  let B := Trades.faceLattice (C.graph.cliqueFinset 3)
  let L := (lattice (TypedEncoding.host C) (TypedEncoding.types C)).comap B.subtype
  let y : B := ⟨x, hspan⟩
  exact ⟨⟨L.mkQ y, 0, fun h => hxnot ((Submodule.Quotient.mk_eq_zero L).mp h)⟩⟩

set_option maxHeartbeats 500000 in
/-- Paper A supplies an even mod-four character witnessing any failure of
decomposition on an ordinarily divisible host in its density region. -/
theorem paperA_character_of_no_decomposition (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      OrdinaryArithmetic C.graph (ind C.graph.edgeFinset) →
      (¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (edges (TypedEncoding.host C)) Q) →
      ind C.graph.edgeFinset ∈ Trades.faceLattice (C.graph.cliqueFinset 3) ∧
      ∃ p : (Sym2 (Fin n) → ℤ) →ₗ[ℤ] ZMod 4,
        (∀ T ∈ C.faces, p (ind (triEdges T)) = 0) ∧
        (∀ T, C.graph.IsNClique 3 T → p (ind (triEdges T)) = 0 ∨ p (ind (triEdges T)) = 2) ∧
        p (ind C.graph.edgeFinset) = 2 := by
  obtain ⟨N, hN⟩ := paperA_integral_triangle_decomposition σ hσ
  refine ⟨max N (54*10^9), ?_⟩
  intro n C d₁ d₂ hn hd hd₁ hd₂ hbudget harith hnone
  let x := ind C.graph.edgeFinset
  have hA := hN n C ((Nat.le_max_left ..).trans hn) hd hd₁ hd₂ hbudget
  have hn' : (54*10^9 : ℝ) ≤ C.order := by
    unfold Complex.order
    simp only [Fintype.card_fin]
    exact_mod_cast (Nat.le_max_right N (54*10^9)).trans hn
  have hlinear : 637*d₁ + 500*d₂ ≤ 137 := by
    norm_num [OptimizedAnalytic.alpha, OptimizedAnalytic.beta] at hbudget
    linarith
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hinst ▸ hd
  have hspan := (ordinary_span_iff_arithmetic C hd' hd₂ hlinear hn' x).mpr harith
  have hxnot : x ∉ lattice (TypedEncoding.host C) (TypedEncoding.types C) := by
    intro hx
    apply hnone
    apply hA.2.2.mpr
    simpa only [SlackTransfer.encoded_edges] using hx
  have hnt := latticeQuotient_nontrivial_of_not_permitted C hspan hxnot
  obtain ⟨p, hp⟩ := hA.2.1 hnt
  let q : (Sym2 (Fin n) → ℤ) →ₗ[ℤ] ZMod 4 :=
    { toFun := fun f => p (fun e => f e.val)
      map_add' := fun _ _ => p.map_add _ _
      map_smul' := fun _ _ => p.map_smul _ _ }
  have hqtarget : q x = 2 :=
    (hp x harith).2.resolve_left (fun hz => hxnot ((hp x harith).1.mp hz))
  have hqeven (T) (hT : C.graph.IsNClique 3 T) :
      q (ind (triEdges T)) = 0 ∨ q (ind (triEdges T)) = 2 :=
    (hp _ (clique_vector_arithmetic hT)).2
  have hqzero (T) (hT : T ∈ C.faces) : q (ind (triEdges T)) = 0 :=
    (hp _ (clique_vector_arithmetic (C.face_valid T hT))).1.mpr
      (Submodule.subset_span ⟨T, (TypedEncoding.isAllowed_iff C T).mpr hT, rfl⟩)
  refine ⟨?_, q, hqzero, hqeven, hqtarget⟩
  try rw [hinst]
  exact hspan

#print axioms ordinaryArithmetic_edgeFinset
#print axioms paperA_character_of_no_decomposition

end
end DLP.PaperC
