import ThreeBlockPlacementInternalResidual
import ThreeBlockPlacementReserveProtection

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type} [Fintype V] {cell : V → C}

/-- Assemble both crossing packings and the internal completion. The
reserve equals the whole internal residual, and removing it leaves
exactly the records for later groups. -/
theorem placement_finish_group (G : Host V I) (F : Set (Multiset I)) (current : Finset C)
    (available fixed stars reserve : Finset (Sym2 V))
    (D₁ D₂ D₃ : Finset (Finset V))
    (hD₁ : IsDecomposition G F fixed D₁) (hD₂ : IsDecomposition G F stars D₂)
    (hD₃ : IsDecomposition G F reserve D₃)
    (hFixed : fixed ⊆ available) (hStars : stars ⊆ available \ fixed)
    (hReserve : reserve ⊆ placementWithin cell current available)
    (hFixedFree : Disjoint fixed reserve) (hStarsOutside : placementWithin cell current stars = ∅)
    (bulk later : V → C → ℕ)
    (hLedger : ∀ u x, placementDirectedDegree cell (available \ (fixed ∪ stars)) u x = bulk u x + later u x)
    (hBulk : ∀ u x, placementDirectedDegree cell reserve u x = bulk u x)
    (hOutside : ∀ u x, ¬ (cell u ∈ current ∧ x ∈ current) → bulk u x = 0)
    (hLater : ∀ u x, cell u ∈ current ∧ x ∈ current → later u x = 0) :
    let spent := (fixed ∪ stars) ∪ reserve
    spent ⊆ available ∧ IsDecomposition G F spent ((D₁ ∪ D₂) ∪ D₃) ∧
      reserve = placementWithin cell current (available \ (fixed ∪ stars)) ∧
      (∀ u x, placementDirectedDegree cell (available \ spent) u x = later u x) ∧
      (∀ u x, placementDirectedDegree cell available u x =
        placementDirectedDegree cell spent u x + later u x) := by
  intro spent
  have h12 : Disjoint fixed stars := disjoint_left.mpr (fun e hf hs => (mem_sdiff.mp (hStars hs)).2 hf)
  have h23 : Disjoint stars reserve := by
    apply Disjoint.symm
    apply placement_reserve_disjoint_from_phase current reserve stars
    · exact fun e he => (mem_filter.mp (hReserve he)).2
    · simp [hStarsOutside]
  have h123 := disjoint_union_left.mpr ⟨hFixedFree,h23⟩
  have hKeep : reserve ⊆ placementWithin cell current (available \ (fixed ∪ stars)) := by
    intro e he
    obtain ⟨ha,hi⟩ := mem_filter.mp (hReserve he)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,fun h => disjoint_left.mp h123 h he⟩,hi⟩
  obtain ⟨hEq,hDegrees,_⟩ := placement_internal_residual_from_ledger current (available \ (fixed ∪ stars))
    reserve bulk later hKeep hLedger hBulk hOutside hLater
  have hSplit : available \ spent = (available \ (fixed ∪ stars)) \ reserve := by
    ext e
    simp only [spent,mem_sdiff,mem_union,not_or,and_assoc]
  have hSub : spent ⊆ available :=
    union_subset (union_subset hFixed (hStars.trans sdiff_subset)) (fun e he => (mem_filter.mp (hReserve he)).1)
  refine ⟨hSub,(hD₁.union hD₂ h12).union hD₃ h123,hEq,?_,?_⟩
  · rw [hSplit]
    exact hDegrees
  · intro u x
    have hAll : spent ∪ (available \ spent) = available := by
      rw [union_comm,sdiff_union_of_subset hSub]
    have hSum := placement_directed_degree_union (cell := cell)
      (show Disjoint spent (available \ spent) from disjoint_left.mpr
        (fun e hs ha => (mem_sdiff.mp ha).2 hs)) u x
    rwa [hAll,hSplit,hDegrees] at hSum

#print axioms placement_finish_group

end

end DLP.PaperC
