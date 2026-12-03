import ThreeBlockPlacementActiveDensity

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] {cell : V → C}

theorem placement_eq_of_directed_degree_of_subset
    {A B : Finset (Sym2 V)} (hAB : A ⊆ B)
    (hDegree : ∀ u x, placementDirectedDegree cell A u x =
      placementDirectedDegree cell B u x) : A = B := by
  apply Subset.antisymm hAB
  intro e
  refine Sym2.inductionOn e ?_
  intro u v he
  let row (E : Finset (Sym2 V)) := univ.filter (fun w => cell w = cell v ∧ s(u,w) ∈ E)
  have hRows : row A = row B := by
    apply eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨_,hCell,hEdge⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_univ _,hCell,hAB hEdge⟩
    · exact (hDegree u (cell v)).ge
  have hv : v ∈ row B := mem_filter.mpr ⟨mem_univ _,rfl,he⟩
  have hw : v ∈ row A := hRows.symm ▸ hv
  exact (mem_filter.mp hw).2.2

/-- After both crossing placements, the reserve is the entire current
residual. Equal degree records suffice because the placements protect
each reserved edge. Removing that graph leaves the exact later ledger. -/
theorem placement_internal_residual_from_ledger
    (current : Finset C) (available reserve : Finset (Sym2 V))
    (bulk later : V → C → ℕ)
    (hSubset : reserve ⊆ placementWithin cell current available)
    (hLedger : ∀ u x, placementDirectedDegree cell available u x = bulk u x + later u x)
    (hReserve : ∀ u x, placementDirectedDegree cell reserve u x = bulk u x)
    (hBulk : ∀ u x, ¬ (cell u ∈ current ∧ x ∈ current) → bulk u x = 0)
    (hLater : ∀ u x, cell u ∈ current ∧ x ∈ current → later u x = 0) :
    reserve = placementWithin cell current available ∧
      (∀ u x, placementDirectedDegree cell (available \ reserve) u x = later u x) ∧
      ∀ u, (∀ x, later u x = 0) → ∀ e ∈ available \ reserve, u ∉ e := by
  have he : reserve = placementWithin cell current available := by
    apply placement_eq_of_directed_degree_of_subset (cell := cell) hSubset
    intro u x
    rw [placement_within_directed_degree,hReserve]
    by_cases h : cell u ∈ current ∧ x ∈ current
    · rw [ite_eq_left h,hLedger,hLater u x h,Nat.add_zero]
    · rw [ite_eq_right h,hBulk u x h]
  have hAvail : reserve ⊆ available := fun _ hr => (mem_filter.mp (hSubset hr)).1
  exact ⟨he,placement_residual_conservation (cell := cell) available reserve later hAvail
    (fun u x => by rw [hReserve,hLedger])⟩

#print axioms placement_eq_of_directed_degree_of_subset
#print axioms placement_internal_residual_from_ledger

end

end DLP.PaperC
