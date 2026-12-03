import ThreeBlockPlacementFinishGroup
import ThreeBlockPlacementRemainingRecords

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I J : Type} [Fintype V] [Fintype J] {cell : V → C}

set_option maxHeartbeats 1800000 in
/-- The placements, their exact degree records, and the classification
of the unplaced types give the residual ledger for the next group. -/
theorem placement_finish_group_from_type_records (H : Host V I) (F : Set (Multiset I))
    (current : Finset C) (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (used reserve : Finset (Sym2 V)) (fixedIds : List J)
    (starIds : List {i // i ∉ fixedIds}) (hFixedIds : fixedIds.Nodup) (hStarIds : starIds.Nodup)
    (D₁ D₂ D₃ : Finset (Finset V)) :
    let afterFixed (i : {i // i ∉ fixedIds}) := demand i.1
    let afterStars := {i : {i // i ∉ fixedIds} // i ∉ starIds}
    let later (i : {i : afterStars // ¬ bulk i.1.1}) := demand i.1.1.1
    let fixed := D₁.biUnion triEdges
    let stars := D₂.biUnion triEdges
    let available := edges H \ used
    IsDecomposition H F fixed D₁ → IsDecomposition H F stars D₂ → IsDecomposition H F reserve D₃ →
    Disjoint fixed used → Disjoint stars (used ∪ fixed) →
    reserve ⊆ placementWithin cell current available → Disjoint fixed reserve →
    placementWithin cell current stars = ∅ →
    (∀ u x, placementDirectedDegree cell available u x = ∑ i, (demand i).directedLoad u x) →
    (∀ u x, placementDirectedDegree cell fixed u x = placementLoadSum (fixedIds.map demand) u x) →
    (∀ u x, placementDirectedDegree cell stars u x = placementLoadSum (starIds.map afterFixed) u x) →
    (∀ u x, placementDirectedDegree cell reserve u x = ∑ i ∈ univ.filter bulk, (demand i).directedLoad u x) →
    (∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current) →
    (∀ i ∈ fixedIds, ¬ bulk i) → (∀ i ∈ starIds, ¬ bulk i.1) →
    (∀ i x, (later i).Contains x → x ∉ current) →
    let spent := (fixed ∪ stars) ∪ reserve
    spent ⊆ available ∧ IsDecomposition H F spent ((D₁ ∪ D₂) ∪ D₃) ∧
      (∀ u x, placementDirectedDegree cell (available \ spent) u x = ∑ i, (later i).directedLoad u x) ∧
      (∀ u x, placementDirectedDegree cell available u x =
        placementDirectedDegree cell spent u x + ∑ i, (later i).directedLoad u x) := by
  intro afterFixed afterStars later fixed stars available hD₁ hD₂ hD₃ hFree₁ hFree₂ hSub hProtect
    hOutsideStars hStart hLoad₁ hLoad₂ hReserve hBulkInside hBulkFixed hBulkStars hLater spent
  have h₁ := placement_residual_after_ids H F used demand fixedIds hFixedIds D₁ hD₁ hFree₁ hStart hLoad₁
  have h₂ := placement_residual_after_ids H F (used ∪ fixed) afterFixed starIds hStarIds D₂ hD₂ hFree₂ h₁ hLoad₂
  have hRemain : edges H \ ((used ∪ fixed) ∪ stars) = available \ (fixed ∪ stars) := by
    ext e
    simp only [available,mem_sdiff,mem_union,not_or,and_assoc]
  let B (u : V) (x : C) := ∑ i ∈ univ.filter bulk, (demand i).directedLoad u x
  let T (u : V) (x : C) := ∑ i, (later i).directedLoad u x
  let keptBulk : {i // bulk i} ≃ {i : afterStars // bulk i.1.1} :=
    { toFun := fun i => by
        let j : {i // i ∉ fixedIds} := ⟨i.1,fun h => hBulkFixed i.1 h i.2⟩
        exact ⟨⟨j,fun hj => hBulkStars j hj i.2⟩,i.2⟩
      invFun := fun i => ⟨i.1.1.1,i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hLedger (u : V) (x : C) :
      placementDirectedDegree cell (available \ (fixed ∪ stars)) u x = B u x + T u x := by
    let weight (i : afterStars) := (demand i.1.1).directedLoad u x
    let b (i : afterStars) := bulk i.1.1
    have hBulkSum : B u x = ∑ i ∈ univ.filter b, weight i := by
      calc
        _ = ∑ i : {i // bulk i}, (demand i.1).directedLoad u x :=
          sum_subtype _ (fun i => by simp) (fun i => (demand i).directedLoad u x)
        _ = ∑ i : {i // b i}, weight i.1 :=
          keptBulk.sum_comp (fun i : {i // b i} => weight i.1)
        _ = _ := (sum_subtype _ (fun i => by simp) weight).symm
    have hLaterSum : T u x = ∑ i ∈ univ.filter (fun i => ¬ b i), weight i :=
      (sum_subtype _ (fun i => by simp [b]) weight).symm
    rw [← hRemain,h₂,hBulkSum,hLaterSum]
    refine Eq.trans ?_ (sum_filter_add_sum_filter_not (univ : Finset afterStars) b weight).symm
    exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)
  have hBOutside (u : V) (x : C) (hout : ¬ (cell u ∈ current ∧ x ∈ current)) : B u x = 0 := by
    apply sum_eq_zero
    intro i hi
    have hb := (mem_filter.mp hi).2
    by_cases hx : x ∈ current
    · have h := (demand i).degree_eq_zero_outside u (fun hc => hout ⟨hBulkInside i hb _ hc,hx⟩)
      simp [PlacementDemand.directedLoad,h]
    · exact ite_eq_right (fun h => hx (hBulkInside i hb _ h.1))
  have hFixedSub : fixed ⊆ available := by
    intro e he
    obtain ⟨Q,hQ,hE⟩ := mem_biUnion.mp he
    exact mem_sdiff.mpr ⟨triEdges_subset_edges (hD₁.1 Q hQ) hE,disjoint_left.mp hFree₁ he⟩
  have hStarSub : stars ⊆ available \ fixed := by
    intro e he
    obtain ⟨Q,hQ,hE⟩ := mem_biUnion.mp he
    have hf := not_or.mp (fun h => disjoint_left.mp hFree₂ he (mem_union.mpr h))
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨triEdges_subset_edges (hD₂.1 Q hQ) hE,hf.1⟩,hf.2⟩
  obtain ⟨hSpent,hDec,_,hResidual,hBalance⟩ := placement_finish_group H F current available fixed stars reserve
    D₁ D₂ D₃ hD₁ hD₂ hD₃ hFixedSub hStarSub hSub hProtect hOutsideStars B T hLedger hReserve hBOutside
    (fun u x hx => placement_later_load_vanishes current later hLater u x (Or.inl hx.1))
  exact ⟨hSpent,hDec,hResidual,hBalance⟩

#print axioms placement_finish_group_from_type_records

end

end DLP.PaperC
