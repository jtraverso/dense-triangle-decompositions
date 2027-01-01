module

public import R10DeletionEntropy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

theorem deleted_edge_rows_bound (C J : Complex V) {dG : ℝ}
    (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG) :
    ((univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)).card : ℝ)
      ≤ C.order*dG/2 := by
  let G := C.graph \ J.graph
  let D := univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)
  let ι : UnorderedEdge C ↪ Sym2 V := ⟨Subtype.val,Subtype.val_injective⟩
  have he : D.map ι = G.edgeFinset := by
    change D.map ι = (C.graph \ J.graph).edgeFinset
    rw [edgeFinset_sdiff]
    ext e
    constructor
    · intro he
      obtain ⟨f,hf,rfl⟩ := mem_map.mp he
      exact mem_sdiff.mpr ⟨f.property,(mem_filter.mp hf).2⟩
    · intro he
      obtain ⟨hc,hj⟩ := mem_sdiff.mp he
      exact mem_map.mpr ⟨⟨e,hc⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  have hdeg (u : V) : (G.degree u : ℝ) ≤ dG := by
    have hn : G.neighborFinset u = C.nbrs u \ J.nbrs u := by
      ext v
      simp [G,mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree,hn]
    exact hN u
  have hsum : (∑ u, (G.degree u : ℝ)) = 2*D.card := by
    have he' : D.map ι = @edgeFinset V G G.fintypeEdgeSet := by
      ext e
      rw [he]
      simp only [mem_edgeFinset]
    have hc := (congrArg Finset.card he').symm.trans (card_map _)
    exact_mod_cast G.sum_degrees_eq_twice_card_edges.trans (congrArg (2*·) hc)
  have hbound : (∑ u, (G.degree u : ℝ)) ≤ C.order*dG := by
    simpa [Complex.order,nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset V)) (fun u _ => hdeg u))
  linarith only [hsum,hbound]

/-- The lost face mass is controlled by the removed rows and the load
defect on surviving rows. No separate bound on the number of lost faces
is needed. -/
theorem deleted_face_mass_bound (C J : Complex V) (hF : J.faces ⊆ C.faces)
    (w : Face C → ℝ) (hwload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hdef : ∀ e : UnorderedEdge J,
      1-(∑ t, unorderedMatrix J e t*restrictFaceWeights hF w t) ≤ δ) :
    (∑ t ∈ univ.filter (fun t : Face C => t.val ∉ J.faces), w t) ≤
      (((univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)).card : ℝ)+
        (Fintype.card (UnorderedEdge C) : ℝ)*δ)/3 := by
  let loss (t : Face C) := w t-extendFaceWeights C J (restrictFaceWeights hF w) t
  let D := univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)
  have hloss : (∑ t, loss t) = ∑ t ∈ univ.filter (fun t : Face C => t.val ∉ J.faces), w t := by
    rw [sum_filter]
    exact sum_congr rfl (fun t _ => by
      by_cases ht : t.val ∈ J.faces <;> simp [loss,extendFaceWeights,restrictFaceWeights,ht])
  have hrow (e : UnorderedEdge C) :
      (∑ t, unorderedMatrix C e t*loss t) ≤ (if e ∈ D then 1 else 0)+δ := by
    simp only [loss,mul_sub,sum_sub_distrib,hwload,physical_zero_extension_load C J hF]
    by_cases he : e.val ∈ J.graph.edgeFinset
    · have hn : e ∉ D := fun h => (mem_filter.mp h).2 he
      rw [dite_eq_left he,ite_eq_right hn,zero_add]
      exact hdef ⟨e.val,he⟩
    · have hd : e ∈ D := mem_filter.mpr ⟨mem_univ _,he⟩
      rw [dite_eq_right he,ite_eq_left hd,sub_zero]
      linarith only [hδ]
  have hp := incidence_pairing (unorderedMatrix C) loss (fun _ => 1)
  simp only [mul_one,one_mul,unordered_column_sum,← sum_mul] at hp
  have hb := sum_le_sum (s := (univ : Finset (UnorderedEdge C))) (fun e _ => hrow e)
  simp only [sum_add_distrib,← sum_filter,sum_const,card_univ,nsmul_eq_mul,mul_one,
    filter_mem_eq_inter,univ_inter] at hb
  linarith only [hloss,hp,hb]

end
end DLP.R10

#print axioms DLP.R10.deleted_edge_rows_bound
#print axioms DLP.R10.deleted_face_mass_bound
