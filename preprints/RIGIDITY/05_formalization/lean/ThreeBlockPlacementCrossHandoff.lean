import ThreeBlockPlacementCrossRecords
import ThreeBlockPlacementRemainingRecords

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I J : Type} [Fintype V] [Fintype J] {cell : V → C}

theorem placement_pair_types_after_ids (demand : J → PlacementDemand cell) (ids : List J)
    (x y : C) (i : {i // i ∉ ids}) :
    i ∈ placementPairTypes (fun j : {j // j ∉ ids} => demand j.1) x y ↔
      i.1 ∈ placementPairTypes demand x y := by
  simp only [placement_mem_pair_types]

/-- The fixed-row packing leaves the two directed hole bounds needed
to color a current–later pair. The same group order appears on both
sides, with the factor `|x|/|y|` on the later side. -/
theorem placement_cross_holes_after_fixed (current : Finset C)
    (used fixed : Finset (Sym2 V)) (hApart : Disjoint fixed used)
    (x y : C) {H W : ℝ} (q : ℕ)
    (hOldX : ∀ u : ReserveFibre cell x, (placementDirectedDegree cell used u.1 y : ℝ) ≤ H)
    (hOldY : ∀ v : ReserveFibre cell y, (placementDirectedDegree cell used v.1 x : ℝ) ≤ H)
    (hFixed : ∀ u z, ((cell u = x ∧ z = y) ∨ (cell u = y ∧ z = x)) →
      (placementDirectedDegree cell fixed u z : ℝ) ≤
        (Fintype.card (ReserveFibre cell x) : ℝ) *
          ((univ : Finset V).filter (fun v => cell v ∈ current)).card /
            Fintype.card (ReserveFibre cell (cell u)) + (q : ℝ)*W) :
    let M := ((univ : Finset V).filter (fun v => cell v ∈ current)).card
    (∀ u : ReserveFibre cell x, (placementDirectedDegree cell (used ∪ fixed) u.1 y : ℝ) ≤ H+M+q*W) ∧
    (∀ v : ReserveFibre cell y, (placementDirectedDegree cell (used ∪ fixed) v.1 x : ℝ) ≤
      H+(Fintype.card (ReserveFibre cell x) : ℝ)*M/Fintype.card (ReserveFibre cell y)+q*W) := by
  intro M
  constructor
  · intro u
    have h := hFixed u.1 y (Or.inl ⟨u.2,rfl⟩)
    rw [u.2] at h
    have hp : (Fintype.card (ReserveFibre cell x) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨u⟩))
    rw [mul_div_cancel_left₀ _ hp] at h
    rw [placement_directed_degree_union hApart.symm,Nat.cast_add]
    linarith only [hOldX u,h]
  · intro v
    have h := hFixed v.1 x (Or.inr ⟨v.2,rfl⟩)
    rw [v.2] at h
    rw [placement_directed_degree_union hApart.symm,Nat.cast_add]
    linarith only [hOldY v,h]

#print axioms placement_pair_types_after_ids
#print axioms placement_cross_holes_after_fixed

end

end DLP.PaperC
