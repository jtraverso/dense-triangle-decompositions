import ThreeBlockPlacementStarOrdered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] {cell : V → C}

theorem placement_singleton_degree_le_one (B : Finset (Sym2 V)) (v u : V) (x : C)
    (hRoot : ∀ w, cell w = x → w = u) : placementDirectedDegree cell B v x ≤ 1 := by
  unfold placementDirectedDegree
  calc
    _ ≤ ({u} : Finset V).card := card_le_card (fun w hw => mem_singleton.mpr (hRoot w (mem_filter.mp hw).2.1))
    _ = 1 := card_singleton _

theorem placement_singleton_root_degree (P : PlacementDemand cell) (u : V)
    (hRoot : ∀ w, cell w = P.x → w = u) : P.first u = P.count := by
  rw [← P.firstTotal]
  symm
  apply sum_eq_single u
  · intro w _ hne
    exact Nat.eq_zero_of_not_pos (fun h => hne (hRoot w (P.firstSupport w h)))
  · simp

private theorem placement_named_indicator (n : ℕ) (h : n ≤ 1) :
    (if 0 < n then 1 else 0) = n := by
  split <;> omega

/-- A singleton root gives a binary arm record at every other vertex.
Its actual star lists are the vertices whose corresponding record is one. -/
def placement_named_lists (P : PlacementDemand cell) (u : V) (hu : cell u = P.x)
    (hRoot : ∀ w, cell w = P.x → w = u)
    (hSecond : ∀ v, P.second v ≤ 1) (hThird : ∀ w, P.third w ≤ 1) : PlacementStarLists P where
  roots := {u}
  left := fun _ => univ.filter (fun v => 0 < P.second v)
  right := fun _ => univ.filter (fun w => 0 < P.third w)
  rootCell v hv := (mem_singleton.mp hv) ▸ hu
  leftCell _ _ v hv := P.secondSupport v (mem_filter.mp hv).2
  rightCell _ _ w hw := P.thirdSupport w (mem_filter.mp hw).2
  leftSize v hv := by
    rw [mem_singleton.mp hv,placement_singleton_root_degree P u hRoot,← P.secondTotal,card_filter]
    exact sum_congr rfl (fun w _ => placement_named_indicator _ (hSecond w))
  rightSize v hv := by
    rw [mem_singleton.mp hv,placement_singleton_root_degree P u hRoot,← P.thirdTotal,card_filter]
    exact sum_congr rfl (fun w _ => placement_named_indicator _ (hThird w))
  outside v hv := Nat.eq_zero_of_not_pos (fun h => hv (mem_singleton.mpr (hRoot v (P.firstSupport v h))))
  leftDegree v := by simpa only [sum_singleton,mem_filter,mem_univ,true_and] using
    placement_named_indicator (P.second v) (hSecond v)
  rightDegree v := by simpa only [sum_singleton,mem_filter,mem_univ,true_and] using
    placement_named_indicator (P.third v) (hThird v)

theorem placement_named_arm_records (P : PlacementDemand cell)
    (B : Finset (Sym2 V)) (u : V) (hRoot : ∀ w, cell w = P.x → w = u)
    (hLoad : ∀ v, P.directedLoad v P.x ≤ placementDirectedDegree cell B v P.x) :
    (∀ v, P.second v ≤ 1) ∧ (∀ w, P.third w ≤ 1) := by
  have hOne (v : V) : P.directedLoad v P.x ≤ 1 :=
    (hLoad v).trans (placement_singleton_degree_le_one B v u P.x hRoot)
  constructor
  · intro v
    by_cases h : 0 < P.second v
    · have hne : cell v ≠ P.x := fun he => P.xy (he.symm.trans (P.secondSupport v h))
      have hd := hOne v
      have he : P.directedLoad v P.x = P.degree v := ite_eq_left ⟨Or.inl rfl,hne⟩
      rw [he,PlacementDemand.degree] at hd
      omega
    · omega
  · intro v
    by_cases h : 0 < P.third v
    · have hne : cell v ≠ P.x := fun he => P.xz (he.symm.trans (P.thirdSupport v h))
      have hd := hOne v
      have he : P.directedLoad v P.x = P.degree v := ite_eq_left ⟨Or.inl rfl,hne⟩
      rw [he,PlacementDemand.degree] at hd
      omega
    · omega

/-- An assigned arm uses one unit of the directed ledger at its later
endpoint, toward the root cell. This works for any star lists. -/
theorem placement_named_arm_load (J : PlacementStarJob cell) (current : Finset C)
    (hx : J.demand.x ∈ current) (hy : J.demand.y ∉ current) (hz : J.demand.z ∉ current)
    {e : Sym2 V} (he : e ∈ J.lists.edges) :
    ∃ u v, e = s(u,v) ∧ cell u = J.demand.x ∧ cell v ∉ current ∧
      0 < J.demand.directedLoad v J.demand.x := by
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  have hRoot := J.lists.rootCell u hu
  have hSide : cell v ∉ current ∧ 0 < J.demand.degree v := by
    rcases mem_union.mp hv with hL | hR
    · have ht := J.lists.leftCell u hu v hL
      have hpos : 1 ≤ J.demand.second v := by
        rw [← J.lists.leftDegree v]
        simpa only [ite_eq_left hL] using
          (single_le_sum (fun i _ => Nat.zero_le (if v ∈ J.lists.left i then 1 else 0)) hu)
      exact ⟨ht ▸ hy,by unfold PlacementDemand.degree; omega⟩
    · have ht := J.lists.rightCell u hu v hR
      have hpos : 1 ≤ J.demand.third v := by
        rw [← J.lists.rightDegree v]
        simpa only [ite_eq_left hR] using
          (single_le_sum (fun i _ => Nat.zero_le (if v ∈ J.lists.right i then 1 else 0)) hu)
      exact ⟨ht ▸ hz,by unfold PlacementDemand.degree; omega⟩
  refine ⟨u,v,rfl,hRoot,hSide.1,?_⟩
  have hne : cell v ≠ J.demand.x := fun he => hSide.1 (he.symm ▸ hx)
  have he : J.demand.directedLoad v J.demand.x = J.demand.degree v := ite_eq_left ⟨Or.inl rfl,hne⟩
  exact he.symm ▸ hSide.2

#print axioms placement_named_arm_records
#print axioms placement_named_arm_load

end

end DLP.PaperC
