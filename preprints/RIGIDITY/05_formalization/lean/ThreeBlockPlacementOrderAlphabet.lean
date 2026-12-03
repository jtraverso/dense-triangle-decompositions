import ThreeBlockPlacementRectangularSplit

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Use one fixed linearly ordered alphabet for all size profiles.
The bijection is chosen after the actual sizes are known. -/
theorem placement_order_alphabet {C : Type*} [Fintype C] (size : C → ℕ) :
    ∃ e : C ≃ Fin (Fintype.card C), Monotone (size ∘ e.symm) := by
  let order := reserveSortedLabels (univ : Finset C) size
  have hMem (x : C) : x ∈ order := (reserve_sorted_labels_mem univ size x).mpr (mem_univ _)
  have hLen : order.length = Fintype.card C := (reserve_sorted_labels_length univ size).trans card_univ
  have hNoDup : order.Nodup :=
    ((List.mergeSort_perm (univ : Finset C).toList _).nodup_iff).mpr (nodup_toList _)
  have hSort : order.Pairwise (fun a b => size a ≤ size b) := reserve_sorted_labels_order univ size
  let e : Fin order.length ≃ C := Equiv.ofBijective order.get
    ⟨fun a b h => List.Nodup.get_inj_iff hNoDup |>.mp h,
      fun x => ⟨⟨order.idxOf x,List.idxOf_lt_length_of_mem (hMem x)⟩,List.getElem_idxOf _⟩⟩
  let f : Fin (Fintype.card C) ≃ C := (finCongr hLen.symm).trans e
  refine ⟨f.symm,?_⟩
  intro i j hij
  change size (order.get (finCongr hLen.symm i)) ≤ size (order.get (finCongr hLen.symm j))
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hSort _ _ _ _ hlt

#print axioms placement_order_alphabet

end

end DLP.PaperC
