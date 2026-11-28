module

public import R10RestrictedGibbs

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

def extendFaceWeights (C J : Complex V) (y : Face J → ℝ) (t : Face C) : ℝ :=
  if h : t.val ∈ J.faces then y ⟨t.val,h⟩ else 0

theorem sum_surviving_faces (C J : Complex V) (hF : J.faces ⊆ C.faces)
    (f : Face C → ℝ) :
    (∑ t ∈ univ.filter (fun t : Face C => t.val ∈ J.faces), f t) =
      ∑ t : Face J, f ⟨t.val,hF t.property⟩ := by
  apply Finset.sum_bij (fun t ht => ⟨t.val,(mem_filter.mp ht).2⟩)
  · intro t ht
    exact mem_univ _
  · intro t ht u hu h
    exact Subtype.ext (congrArg (fun v : Face J => v.val) h)
  · intro t _
    exact ⟨⟨t.val,hF t.property⟩,mem_filter.mpr ⟨mem_univ _,t.property⟩,rfl⟩
  · intro t ht
    rfl

/-- Zero extension preserves the loads on surviving physical edges
and assigns weight zero to the removed edge rows. -/
theorem physical_zero_extension_load (C J : Complex V) (hF : J.faces ⊆ C.faces)
    (y : Face J → ℝ)
    (e : UnorderedEdge C) :
    (∑ t, unorderedMatrix C e t*extendFaceWeights C J y t) =
      if h : e.val ∈ J.graph.edgeFinset then
        ∑ t, unorderedMatrix J ⟨e.val,h⟩ t*y t else 0 := by
  have hsum : (∑ t, unorderedMatrix C e t*extendFaceWeights C J y t) =
      ∑ t : Face J, unorderedMatrix C e ⟨t.val,hF t.property⟩*y t := by
    let S : Finset (Face C) := univ.filter fun t => t.val ∈ J.faces
    calc
      _ = ∑ t ∈ S, unorderedMatrix C e t*extendFaceWeights C J y t := by
        symm
        apply sum_subset (subset_univ S)
        intro t _ ht
        have h : t.val ∉ J.faces := by simpa [S] using ht
        simp [extendFaceWeights,h]
      _ = _ := by
        rw [sum_surviving_faces C J hF]
        exact sum_congr rfl (fun t _ => by simp [extendFaceWeights,t.property])
  rw [hsum]
  split_ifs with h
  · rfl
  · apply sum_eq_zero
    intro t _
    have ht : e.val ∉ triEdges t.val := by
      intro he
      have ha := (TypedEncoding.isAllowed_iff J t.val).mpr t.property
      have hp := triEdges_subset_edges ha he
      exact h (mem_edgeFinset.mpr (mem_filter.mp hp).2)
    simp [unorderedMatrix,ht]

theorem deletion_zero_extension_load (C J : Complex V) (hF : J.faces ⊆ C.faces)
    (y : Face J → ℝ) (hy : ∀ e, ∑ t, unorderedMatrix J e t*y t = 1)
    (e : UnorderedEdge C) :
    (∑ t, unorderedMatrix C e t*extendFaceWeights C J y t) =
      if e.val ∈ J.graph.edgeFinset then 1 else 0 := by
  rw [physical_zero_extension_load C J hF]
  split_ifs with h <;> simp [h,hy]

theorem zero_extension_KL_split (C J : Complex V) (hF : J.faces ⊆ C.faces)
    (w : Face C → ℝ) (y : Face J → ℝ) :
    (∑ t, generalizedKL (extendFaceWeights C J y t) (w t)) =
      (∑ t : Face J, generalizedKL (y t) (restrictFaceWeights hF w t)) +
        ∑ t ∈ univ.filter (fun t : Face C => t.val ∉ J.faces), w t := by
  rw [← sum_filter_add_sum_filter_not univ (fun t : Face C => t.val ∈ J.faces),
    sum_surviving_faces C J hF]
  congr 1
  · exact sum_congr rfl (fun t _ => by simp [extendFaceWeights,restrictFaceWeights,t.property])
  · exact sum_congr rfl (fun t ht => by
      simp [extendFaceWeights,generalizedKL,(mem_filter.mp ht).2])

/-- Exact change of normalized entropy under physical deletions, with
the Gibbs divergence computed against the zero-extended subhost weights. -/
theorem deletion_normalized_entropy_difference (C J : Complex V)
    (hF : J.faces ⊆ C.faces) (hn : 0 < C.order)
    (w : Face C → ℝ) (p : UnorderedEdge C → ℝ) (y : Face J → ℝ)
    (hw : ∀ t, 0 < w t)
    (hg : ∀ t, Real.log (C.order*w t) = ∑ e, unorderedMatrix C e t*p e)
    (hwload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1)
    (hyload : ∀ e, ∑ t, unorderedMatrix J e t*y t = 1) :
    let x := extendFaceWeights C J y
    (∑ t, (Real.negMulLog (x t)-x t*Real.log C.order))-
        (∑ t, (Real.negMulLog (w t)-w t*Real.log C.order)) =
      (∑ e ∈ univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset), p e)+
      ((∑ t, w t)-(∑ t, x t))-(∑ t, generalizedKL (x t) (w t)) := by
  dsimp only
  rw [normalized_gibbs_entropy_difference (unorderedMatrix C) w (extendFaceWeights C J y)
    p hn hw (unordered_column_sum C) hg]
  rw [sum_filter]
  congr 2
  exact sum_congr rfl (fun e _ => by
    rw [hwload, deletion_zero_extension_load C J hF y hyload]
    by_cases he : e.val ∈ J.graph.edgeFinset <;> simp [he])

end
end DLP.R10

#print axioms DLP.R10.deletion_zero_extension_load
#print axioms DLP.R10.physical_zero_extension_load
#print axioms DLP.R10.zero_extension_KL_split
#print axioms DLP.R10.deletion_normalized_entropy_difference
