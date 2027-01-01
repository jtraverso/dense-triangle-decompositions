module

public import R10ScoreIdentity
public import R08GreedyPrefixPacking
public import R08PhysicalLoss
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle ComplexIncidence Round8

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem face_eq_of_same_edges {T U : Finset V} (hT : T.card = 3) (hU : U.card = 3)
    (h : triEdges T = triEdges U) : T = U := by
  ext v
  rw [mem_of_mem_triEdges_card hT,mem_of_mem_triEdges_card hU,h]

set_option maxHeartbeats 1500000 in
/-- The observed greedy prefix has exactly the Gibbs partial-cover
score, with its missing potentials indexed by the actual free edges.
This applies when the transition weights are those of the exact Gibbs
optimizer of its host. -/
theorem physical_greedy_prefix_gibbs_score (C : Complex V)
    (x : Face C → ℝ) (q : UnorderedEdge C → ℝ) {B γ : ℝ}
    (hn : 0 < C.order) (hx : ∀ t, 0 < x t)
    (hxLoad : ∀ e, ∑ t, unorderedMatrix C e t*x t = 1)
    (hg : ∀ t, Real.log (C.order*x t) = ∑ e, unorderedMatrix C e t*q e)
    (hB : ∀ e, |q e| ≤ B)
    (w : Finset (Sym2 V) → ℝ) (hw : ∀ t : Face C, w (triEdges t.val) = x t)
    (k : ℕ → ℝ) (ω : Fin n → (Finset (Finset (Sym2 V)) × Bool) → Option (Finset (Sym2 V)))
    (j : ℕ) (hj : j ≤ n) :
    let E := C.graph.edgeFinset
    let H := C.faces.image triEdges
    let Y := frozenGreedyRun E H w γ k j ω
    let D := frozenGreedyPrefix E H w γ k ω j
    let U := (univ : Finset (UnorderedEdge C)).filter (fun e => e.val ∈ Y.free)
    let target := (Fintype.card (UnorderedEdge C) : ℝ)/3 * Real.log C.order -
      ∑ t, Real.negMulLog (x t)
    Y.running = true →
      (∑ T ∈ D, Real.log (C.order*w T)) = target-∑ e ∈ U, q e ∧
      |(∑ T ∈ D, Real.log (C.order*w T))-target| ≤ (U.card : ℝ)*B := by
  intro E H Y D U target hrun
  have hsize : ∀ T ∈ H, T.card = 3 :=
    (physical_live_triangle_system C.faces (fun T hT => (C.face_valid T hT).card_eq)).1
  obtain ⟨hcard,hD,hdis,hE⟩ := runningGreedy_prefix_packing E H w hsize γ k ω j hj hrun
  let A := (univ : Finset (Face C)).filter (fun t => triEdges t.val ∈ D)
  have hAload (e : UnorderedEdge C) :
      (∑ t ∈ A, unorderedMatrix C e t) = if e ∈ U then 0 else 1 := by
    by_cases he : e.val ∈ Y.free
    · have heU : e ∈ U := mem_filter.mpr ⟨mem_univ _,he⟩
      rw [ite_eq_left heU]
      apply sum_eq_zero
      intro t ht
      apply ite_eq_right
      intro hh
      have hz : e.val ∈ D.biUnion id := mem_biUnion.mpr ⟨triEdges t.val,(mem_filter.mp ht).2,hh⟩
      exact (mem_sdiff.mp (hE ▸ hz)).2 he
    · have heU : e ∉ U := fun h => he (mem_filter.mp h).2
      have hex : e.val ∈ D.biUnion id := hE.symm ▸ mem_sdiff.mpr ⟨e.property,he⟩
      obtain ⟨T,hTD,hTe⟩ := mem_biUnion.mp hex
      obtain ⟨R,hR,rfl⟩ := mem_image.mp (hD hTD)
      let t : Face C := ⟨R,hR⟩
      have ht : t ∈ A := mem_filter.mpr ⟨mem_univ _,hTD⟩
      rw [ite_eq_right heU,sum_eq_single_of_mem t ht]
      · simp [unorderedMatrix,t]
        exact hTe
      · intro z hz hnz
        apply ite_eq_right
        intro hze
        have hzD : triEdges z.val ∈ D := (mem_filter.mp hz).2
        have hn : triEdges z.val ≠ triEdges R := fun h =>
          hnz (Subtype.ext (face_eq_of_same_edges (C.face_valid z.val z.property).card_eq
            (C.face_valid R hR).card_eq h))
        exact Finset.disjoint_left.mp (hdis hzD hTD hn) hze hTe
  have himage : A.image (fun t : Face C => triEdges t.val) = D := by
    ext T
    constructor
    · rintro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ht).2
    · intro h
      obtain ⟨R,hR,rfl⟩ := mem_image.mp (hD h)
      exact mem_image.mpr ⟨⟨R,hR⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hscore : (∑ T ∈ D, Real.log (C.order*w T)) =
      ∑ t ∈ A, Real.log (C.order*x t) := by
    rw [← himage,sum_image]
    · exact sum_congr rfl (fun t _ => by rw [hw])
    · intro z _ t _ h
      exact Subtype.ext (face_eq_of_same_edges (C.face_valid z.val z.property).card_eq
        (C.face_valid t.val t.property).card_eq h)
  rw [hscore]
  exact partial_cover_gibbs_score C x q A U hn hx hxLoad hAload hg hB

end
end DLP.R10

#print axioms DLP.R10.physical_greedy_prefix_gibbs_score

