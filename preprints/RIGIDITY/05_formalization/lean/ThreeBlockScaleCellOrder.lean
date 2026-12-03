import ThreeBlockPlacementRectangularSplit
import ThreeBlockScaleGroupBounds

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Build the sorted size sequence for the actual kept cells. The
extension by the largest size is useful for the natural-number
group index. Only ratios between real cells enter the gap search. -/
theorem scale_choose_ratio_cut_on_cells {A : Type*} (cells : Finset A) (size : A → ℕ)
    (hc : cells.Nonempty) (hPos : ∀ x ∈ cells, 0 < size x) (K : ℕ) (hK : cells.card ≤ K)
    (threshold : ℕ → ℝ) (hThreshold : StrictAnti threshold) :
    ∃ (order : List A) (m : ℕ → ℝ),
      order.Nodup ∧ order.length = cells.card ∧
      (∀ x, x ∈ order ↔ x ∈ cells) ∧
      (∀ j (hj : j < order.length), m j = size order[j]) ∧
      Monotone m ∧ (∀ j, 0 < m j) ∧
      (∀ x ∈ cells, (size x : ℝ) ≤ m (order.length-1)) ∧
      ∃ i ≤ K, ∀ k < order.length-1,
        m k/m (k+1) < threshold (i+1) ∨ threshold i ≤ m k/m (k+1) := by
  obtain ⟨top,hTop,hMax⟩ := Finset.exists_max_image cells size hc
  let order := reserveSortedLabels cells size
  let m (i : ℕ) : ℝ := size (order[i]?.getD top)
  have hOrder : order.Pairwise (fun x y => size x ≤ size y) := reserve_sorted_labels_order cells size
  have hLen : order.length = cells.card := reserve_sorted_labels_length cells size
  have hMem (x : A) : x ∈ order ↔ x ∈ cells := reserve_sorted_labels_mem cells size x
  have hN : 0 < order.length := by rw [hLen]; exact card_pos.mpr hc
  have hAt (j : ℕ) (hj : j < order.length) : m j = size order[j] := by
    simp only [m,List.getElem?_eq_getElem hj,Option.getD_some]
  have hAfter (j : ℕ) (hj : order.length ≤ j) : m j = size top := by
    simp only [m,List.getElem?_eq_none hj,Option.getD_none]
  have hMono : Monotone m := by
    intro i j hij
    by_cases hj : j < order.length
    · rw [hAt i (hij.trans_lt hj),hAt j hj]
      apply Nat.cast_le.mpr
      rcases lt_or_eq_of_le hij with h | rfl
      · exact List.pairwise_iff_getElem.mp hOrder _ _ _ _ h
      · exact le_rfl
    · rw [hAfter j (not_lt.mp hj)]
      by_cases hi : i < order.length
      · rw [hAt i hi]
        exact Nat.cast_le.mpr (hMax _ ((hMem _).mp (List.getElem_mem hi)))
      · rw [hAfter i (not_lt.mp hi)]
  have hPositive (j : ℕ) : 0 < m j := by
    by_cases hj : j < order.length
    · rw [hAt j hj]
      exact Nat.cast_pos.mpr (hPos _ ((hMem _).mp (List.getElem_mem hj)))
    · rw [hAfter j (not_lt.mp hj)]
      exact Nat.cast_pos.mpr (hPos top hTop)
  have hLargest (x : A) (hx : x ∈ cells) : (size x : ℝ) ≤ m (order.length-1) := by
    obtain ⟨j,hj,hjX⟩ := List.mem_iff_getElem.mp ((hMem x).mpr hx)
    calc
      _ = m j := by rw [hAt j hj,hjX]
      _ ≤ _ := hMono (by omega)
  obtain ⟨i,hi,hGap⟩ := scale_choose_ratio_cut m (order.length-1) threshold hThreshold
  have hNodup : order.Nodup :=
    ((List.mergeSort_perm cells.toList _).nodup_iff).mpr (nodup_toList _)
  exact ⟨order,m,hNodup,hLen,hMem,hAt,hMono,hPositive,hLargest,
    i,by omega,hGap⟩

#print axioms scale_choose_ratio_cut_on_cells

end

end DLP.PaperC
