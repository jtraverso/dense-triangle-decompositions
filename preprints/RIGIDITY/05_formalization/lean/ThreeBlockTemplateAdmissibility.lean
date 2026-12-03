import ThreeBlockRecordDecomposition

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

/-- In a loop-free blow-up with cell-constant labels, the allowed
faces with three vertices are determined by their unordered cell type. -/
theorem placement_isAllowed_of_same_type {V C I : Type} [Fintype V]
    (G : Host V I) (F : Set (Multiset I)) (cell : V → C)
    (adj : C → C → Bool) (colour : C → I) (hNoLoop : ∀ x, adj x x = false)
    (hAdj : ∀ u v, G.G.Adj u v ↔ adj (cell u) (cell v) = true)
    (hColour : ∀ v, G.lab v = colour (cell v))
    (T U : Finset V) (hT : IsAllowed G F T) (hU : U.card = 3)
    (hImage : T.image cell = U.image cell) :
    IsAllowed G F U := by
  have ht := record_triangle_cell_injective hNoLoop hAdj hT
  have hu : (U : Set V).InjOn cell := card_image_iff.mp (by
    rw [← hImage,card_image_of_injOn ht,hT.1,hU])
  refine ⟨hU,?_,?_⟩
  · intro u hu' v hv' hne
    obtain ⟨a,ha,ha'⟩ := mem_image.mp (hImage.symm ▸ mem_image_of_mem cell hu')
    obtain ⟨b,hb,hb'⟩ := mem_image.mp (hImage.symm ▸ mem_image_of_mem cell hv')
    have hab : a ≠ b := fun e => hne (hu hu' hv' (ha'.symm.trans (e ▸ hb')))
    exact (hAdj u v).mpr (ha' ▸ hb' ▸ (hAdj a b).mp (hT.2.1 a ha b hb hab))
  · have hMap : T.val.map cell = U.val.map cell := by
      rw [← image_val_of_injOn ht,← image_val_of_injOn hu,hImage]
    have h : G.lab = colour ∘ cell := funext hColour
    rw [h,← Multiset.map_map,← hMap,Multiset.map_map,← h]
    exact hT.2.2

#print axioms placement_isAllowed_of_same_type

/-- The check on a realized three-cell type uses only its three
template edges and its multiset of labels. -/
theorem placement_type_admissibility_test {V C I : Type} [Fintype V]
    (G : Host V I) (F : Set (Multiset I)) (cell : V → C)
    (adj : C → C → Bool) (colour : C → I)
    (hAdj : ∀ u v, G.G.Adj u v ↔ adj (cell u) (cell v) = true)
    (hColour : ∀ v, G.lab v = colour (cell v)) (T : Finset V)
    (hT : T.card = 3) (hImage : (T.image cell).card = 3) :
    IsAllowed G F T ↔
      (∀ x ∈ T.image cell, ∀ y ∈ T.image cell, x ≠ y → adj x y = true) ∧
      (T.image cell).val.map colour ∈ F := by
  have hInj : (T : Set V).InjOn cell := card_image_iff.mp (hImage.trans hT.symm)
  have hMap : (T.image cell).val.map colour = T.val.map G.lab := by
    have hl : G.lab = colour ∘ cell := funext hColour
    rw [image_val_of_injOn hInj,Multiset.map_map,← hl]
  constructor
  · intro h
    rw [hMap]
    refine ⟨?_,h.2.2⟩
    intro x hx y hy hxy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (hAdj u v).mp (h.2.1 u hu v hv (fun e => hxy (congrArg cell e)))
  · rw [hMap]
    rintro ⟨hEdges,hLabels⟩
    refine ⟨hT,?_,hLabels⟩
    intro u hu v hv huv
    exact (hAdj u v).mpr (hEdges _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)
      (fun e => huv (hInj hu hv e)))

#print axioms placement_type_admissibility_test

end DLP.PaperC
