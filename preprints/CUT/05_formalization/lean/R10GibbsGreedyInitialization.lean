module

public import R08GoodPhysicalHistories
public import R10ScoreIdentity

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle Round8 ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact unit loads of the surviving host's Gibbs weights give zero
initial relative error in the physical greedy process. -/
theorem gibbs_initial_relative_zero (J : Complex V)
    (x : Face J → ℝ) (w : Finset (Sym2 V) → ℝ)
    (hx : ∀ e, ∑ u, unorderedMatrix J e u*x u = 1)
    (hw : ∀ t : Face J, w (triEdges t.val) = x t) :
    ∀ e ∈ J.graph.edgeFinset,
      (initialGreedyState J.graph.edgeFinset (J.faces.image triEdges) w 1).relative e = 0 := by
  intro e he
  let E := J.graph.edgeFinset
  let H := J.faces.image triEdges
  have hfull : H.filter (fun T => T ⊆ E) = H := by
    apply filter_eq_self.mpr
    intro T hT
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    have hsub := triEdges_subset_edges ((TypedEncoding.isAllowed_iff J U).mpr hU)
    intro f hf
    exact SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp (hsub hf)).2
  have himage : (univ : Finset (Face J)).image (fun t => triEdges t.val) = H := by
    ext T
    constructor
    · intro h
      obtain ⟨t,_,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ t.property
    · intro h
      obtain ⟨U,hU,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem (fun t : Face J => triEdges t.val) (mem_univ ⟨U,hU⟩)
  have hload : availableLoad H w e = 1 := by
    unfold availableLoad
    rw [← himage,sum_filter,sum_image]
    · let f : UnorderedEdge J := ⟨e,he⟩
      have hm (u : Face J) : (if e ∈ triEdges u.val then w (triEdges u.val) else 0) =
          unorderedMatrix J f u*x u := by
        rw [hw]
        by_cases hh : e ∈ triEdges u.val <;> simp [unorderedMatrix,f,hh]
      simp only [hm]
      exact hx f
    · intro t _ u _ hEdge
      change triEdges t.val = triEdges u.val at hEdge
      apply Subtype.ext
      ext v
      rw [mem_of_mem_triEdges_card (J.face_valid t.val t.property).card_eq,
        mem_of_mem_triEdges_card (J.face_valid u.val u.property).card_eq,hEdge]
  change (initialGreedyState E H w 1).relative e = 0
  simp only [initialGreedyState,hfull,div_one,hload,sub_self,ite_self]

end
end DLP.R10

#print axioms DLP.R10.gibbs_initial_relative_zero
