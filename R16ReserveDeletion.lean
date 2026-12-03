module

public import R10DeletionGeometry
public import PublishedLeeCoverSeed

@[expose] public section

namespace DLP.Round16
open Finset SimpleGraph DLP.Published.Lee

noncomputable section
open Classical

theorem mem_restrictGraph_faces {V : Type} [Fintype V]
    (C : Complex V) (G : SimpleGraph V) (T : Finset V) :
    T ∈ (restrictGraph C G).faces ↔ T ∈ C.faces ∧ G.IsNClique 3 T := by
  unfold restrictGraph
  exact mem_filter

/-- Structural facts for deleting a graph reserve and restricting the
allowed faces to the surviving skeleton. -/
theorem reserve_deletion_geometry {V : Type} [Fintype V] (C : Complex V)
    (E : Finset (Sym2 V)) {dG : ℝ}
    (hE : ∀ v, ((E.filter (fun e => v ∈ e)).card : ℝ) ≤ dG) :
    let R := restrictGraph C (C.graph.deleteEdges (E : Set (Sym2 V)))
    R.graph ≤ C.graph ∧ R.faces ⊆ C.faces ∧
      R.graph.edgeFinset = C.graph.edgeFinset \ E ∧
      (∀ v, (((C.nbrs v) \ (R.nbrs v)).card : ℝ) ≤ dG) ∧
      ∀ u v, R.graph.Adj u v →
        ((((C.link u v) ∩ R.common u v) \ R.link u v).card : ℝ) ≤ 0 := by
  let R := restrictGraph C (C.graph.deleteEdges (E : Set (Sym2 V)))
  have hG : R.graph ≤ C.graph := fun _ _ h => (deleteEdges_adj.mp h).1
  have hN (v : V) : (((C.nbrs v) \ (R.nbrs v)).card : ℝ) ≤ dG := by
    have hmap : Set.InjOn (fun w : V => s(v,w)) (↑(C.nbrs v \ R.nbrs v) : Set V) := by
      intro x _ y _ h
      exact (Sym2.eq_iff.mp h).elim And.right (fun h => h.2.trans h.1)
    have hs : ((C.nbrs v) \ (R.nbrs v)).image (fun w => s(v,w)) ⊆ E.filter (fun e => v ∈ e) := by
      intro e he
      obtain ⟨w,hw,rfl⟩ := mem_image.mp he
      obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
      have he : s(v,w) ∈ E := by
        by_contra h
        exact hn (R.mem_nbrs.mpr (deleteEdges_adj.mpr ⟨C.mem_nbrs.mp hw,h⟩))
      exact mem_filter.mpr ⟨he,by simp⟩
    have hc := card_le_card hs
    rw [card_image_of_injOn hmap] at hc
    exact (by exact_mod_cast hc : (((C.nbrs v) \ (R.nbrs v)).card : ℝ) ≤ _).trans (hE v)
  have hF (u v : V) (huv : R.graph.Adj u v) :
      ((((C.link u v) ∩ R.common u v) \ R.link u v).card : ℝ) ≤ 0 := by
    suffices h : ((C.link u v ∩ R.common u v) \ R.link u v) = ∅ by rw [h]; simp
    apply sdiff_eq_empty_iff_subset.mpr
    intro w hw
    obtain ⟨hl,hc⟩ := mem_inter.mp hw
    have hwc := R.mem_common.mp hc
    apply R.mem_link.mpr
    exact (mem_restrictGraph_faces C _ _).mpr ⟨C.mem_link.mp hl,is3Clique_triple_iff.mpr ⟨huv,hwc.1,hwc.2⟩⟩
  refine ⟨hG,fun T hT => (mem_restrictGraph_faces C _ T).mp hT |>.1,?_,hN,hF⟩
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeFinset,mem_sdiff,SimpleGraph.mem_edgeSet]
    exact deleteEdges_adj


/-- After a fixed sparse deletion, the residual complex has the
same relative missing-face allowance and loses only the deleted
degree from its skeleton allowance. -/
theorem dense_after_reserve_deletion {V : Type} [Fintype V] [Nonempty V]
    (C : Complex V) (E : Finset (Sym2 V)) {d₁ d₂ δ : ℝ}
    (hd : C.Dense d₁ d₂) (hE : ∀ v, ((E.filter (fun e => v ∈ e)).card : ℝ) ≤ δ*C.order) :
    (restrictGraph C (C.graph.deleteEdges (E : Set (Sym2 V)))).Dense (d₁+δ) d₂ := by
  let R := restrictGraph C (C.graph.deleteEdges (E : Set (Sym2 V)))
  obtain ⟨hG,_,_,hN,hF⟩ := reserve_deletion_geometry C E hE
  have hn := C.order_pos (Classical.choice ‹Nonempty V›)
  have hout := (R10.sparse_deletion_geometry C R (Classical.choice ‹Nonempty V›) hd hG hN hF).1
  rwa [mul_div_cancel_right₀ δ hn.ne',zero_div,add_zero] at hout

end
end DLP.Round16

#print axioms DLP.Round16.reserve_deletion_geometry
#print axioms DLP.Round16.dense_after_reserve_deletion
