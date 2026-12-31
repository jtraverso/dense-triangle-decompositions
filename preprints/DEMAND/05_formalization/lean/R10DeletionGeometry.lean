module

public import DLP.LocalCounts

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sparse graph and face deletions have separate effects on the new
density parameters and the allowed codegree lost at surviving edges. -/
theorem sparse_deletion_geometry (C J : Complex V) {d₁ d₂ dG dF : ℝ}
    (hu₀ : V) (hC : C.Dense d₁ d₂) (hG : J.graph ≤ C.graph)
    (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG)
    (hF : ∀ u v, J.graph.Adj u v →
      ((((C.link u v) ∩ J.common u v) \ J.link u v).card : ℝ) ≤ dF) :
    J.Dense (d₁+dG/C.order) (d₂+dF/C.order) ∧
      ∀ u v, J.graph.Adj u v → (((C.link u v) \ J.link u v).card : ℝ) ≤ 2*dG+dF := by
  have hn := C.order_pos hu₀
  have horder : J.order = C.order := rfl
  have hnbr (u : V) : J.nbrs u ⊆ C.nbrs u := by
    intro w hw
    exact C.mem_nbrs.mpr (hG (J.mem_nbrs.mp hw))
  have hcommon (u v : V) : J.common u v ⊆ C.common u v := by
    intro w hw
    exact mem_inter.mpr ⟨hnbr u (mem_inter.mp hw).1,hnbr v (mem_inter.mp hw).2⟩
  constructor
  · constructor
    · intro u
      have hcard : ((((C.nbrs u) \ (J.nbrs u)).card : ℝ) + (J.nbrs u).card) =
          (C.nbrs u).card := by
        exact_mod_cast card_sdiff_add_card_eq_card (hnbr u)
      rw [horder,sub_mul,add_mul,div_mul_cancel₀ _ hn.ne']
      have hd := hC.degree u
      unfold Complex.degree at hd ⊢
      linarith only [hd,hcard,hN u]
    · intro u v huv
      let A := C.missing u v
      let B := ((C.link u v ∩ J.common u v)\J.link u v)
      have hs : J.missing u v ⊆ A ∪ B := by
        intro w hw
        obtain ⟨hwc,hwl⟩ := mem_sdiff.mp hw
        by_cases hl : w ∈ C.link u v
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hl,hwc⟩,hwl⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hcommon u v hwc,hl⟩)
      have hcard : ((J.missing u v).card : ℝ) ≤ A.card+B.card := by
        exact_mod_cast (card_le_card hs).trans (card_union_le A B)
      rw [horder,add_mul,div_mul_cancel₀ _ hn.ne']
      exact hcard.trans (add_le_add (hC.missing u v (hG huv)) (hF u v huv))
  · intro u v huv
    let U := C.nbrs u\J.nbrs u
    let W := C.nbrs v\J.nbrs v
    let B := (C.link u v ∩ J.common u v)\J.link u v
    have hs : C.link u v\J.link u v ⊆ U ∪ W ∪ B := by
      intro w hw
      obtain ⟨hl,hnl⟩ := mem_sdiff.mp hw
      have hwc := mem_inter.mp (C.link_subset_common u v hl)
      by_cases hu : w ∈ J.nbrs u
      · by_cases hv : w ∈ J.nbrs v
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hl,mem_inter.mpr ⟨hu,hv⟩⟩,hnl⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hwc.2,hv⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hwc.1,hu⟩))
    have hcard : (((C.link u v\J.link u v).card : ℕ) : ℝ) ≤ U.card+W.card+B.card := by
      have h := (card_le_card hs).trans (card_union_le (U ∪ W) B)
      exact_mod_cast h.trans (Nat.add_le_add_right (card_union_le U W) B.card)
    exact hcard.trans (by linarith only [hN u,hN v,hF u v huv])

end
end DLP.R10

#print axioms DLP.R10.sparse_deletion_geometry
