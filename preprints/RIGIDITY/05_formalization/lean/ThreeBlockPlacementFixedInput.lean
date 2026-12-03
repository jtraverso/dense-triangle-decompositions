import ThreeBlockPlacementPairPartition
import ThreeBlockPlacementFixedOrdered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C J L : Type*} [Fintype V] [Fintype J] {cell : V → C}

theorem PlacementPairPartition.part_edges_available
    {demand : J → PlacementDemand cell} {kind : J → L} {available : Finset (Sym2 V)}
    {x y : C} (P : PlacementPairPartition demand kind available x y) (hne : x ≠ y) (l : L) :
    placementFibreEdges (P.part l) hne ⊆ available := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := mem_map.mp he
  exact (P.cover p).mpr ⟨l,hp⟩

theorem placement_partition_classes_disjoint [LinearOrder C]
    {demand : J → PlacementDemand cell} {kind : J → L} {available : Finset (Sym2 V)}
    {pairs : Finset (C × C)} (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (parts : ∀ p : pairs, PlacementPairPartition demand kind available p.1.1 p.1.2)
    (p q : pairs) (l l' : L) (h : p ≠ q ∨ l ≠ l') :
    Disjoint (placementFibreEdges ((parts p).part l) (ordered p.1 p.2).ne)
      (placementFibreEdges ((parts q).part l') (ordered q.1 q.2).ne) := by
  by_cases he : p = q
  · subst q
    exact placement_fibre_edges_disjoint_same _
      ((parts p).disjoint (h.resolve_left (fun h => h rfl)))
  · exact placement_fibre_edges_disjoint_pairs _ _ (ordered p.1 p.2) (ordered q.1 q.2)
      (fun h => he (Subtype.ext h))

/-- Each high two-current type reads its own fixed rows from the
labeled current pair. All jobs avoid the occupied edges and the
reserved color classes. -/
theorem placement_fixed_jobs_from_partitions [LinearOrder C]
    (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (available used : Finset (Sym2 V)) (hAvailable : Disjoint available used)
    {pairs : Finset (C × C)} (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (parts : ∀ p : pairs,
      PlacementPairPartition demand (placementReserveKind bulk) available p.1.1 p.1.2)
    (ids : List J) (hDistinct : ids.Nodup)
    (hPair : ∀ i ∈ ids, ((demand i).y,(demand i).z) ∈ pairs)
    (hCross : ∀ i ∈ ids, ¬ bulk i) :
    ∃ jobs : List (PlacementAssignedJob cell),
      jobs.map Prod.fst = ids.map demand ∧
      (∀ j ∈ jobs, PlacementFixedRows j.1 ∅ j.2) ∧
      (∀ j ∈ jobs, j.1.count ≤ Fintype.card (ReserveFibre cell j.1.y)*
        Fintype.card (ReserveFibre cell j.1.z)) ∧
      jobs.Pairwise (fun a b => Disjoint (placementAssignedEdges a) (placementAssignedEdges b)) ∧
      (∀ j ∈ jobs, Disjoint (placementAssignedEdges j) used) ∧
      ∀ j ∈ jobs, ∀ p : pairs, Disjoint (placementAssignedEdges j)
        (placementFibreEdges ((parts p).part none) (ordered p.1 p.2).ne) := by
  let pair (i : {i // i ∈ ids}) : pairs := ⟨_,hPair i.1 i.2⟩
  let S (i : {i // i ∈ ids}) := (parts (pair i)).part (some i.1)
  let job (i : {i // i ∈ ids}) : PlacementAssignedJob cell :=
    ⟨demand i.1,placementFibrePairs (S i)⟩
  have hEdges (i : {i // i ∈ ids}) :
      placementAssignedEdges (job i) =
        placementFibreEdges (S i) (ordered (pair i).1 (pair i).2).ne :=
    (placement_fibre_edges_as_image _ _).symm
  have hRows (i : {i // i ∈ ids}) : PlacementFixedRows (job i).1 ∅ (job i).2 := by
    let P := demand i.1
    have hi : i.1 ∈ placementPairTypes demand P.y P.z :=
      (placement_mem_pair_types _ _ _ _).mpr ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
    have hClass := placement_reserve_cross_class demand bulk P.y P.z i.1 hi (hCross i.1 i.2)
    apply placement_fixed_rows_of_fibre P (S i) ∅
    · have h := (parts (pair i)).count (some i.1)
      change (S i).card =
        ∑ j ∈ placementPairClass demand (placementReserveKind bulk) P.y P.z (some i.1),
          (demand j).count at h
      rwa [hClass,sum_singleton] at h
    · intro u
      have h := (parts (pair i)).left u (some i.1)
      change (placementPartners (S i) Prod.snd Prod.fst u).card =
        ∑ j ∈ placementPairClass demand (placementReserveKind bulk) P.y P.z (some i.1),
          (demand j).degree u.1 at h
      have h₁ : P.first u.1 = 0 :=
        Nat.eq_zero_of_not_pos (fun hp => P.xy ((P.firstSupport u.1 hp).symm.trans u.2))
      have h₃ : P.third u.1 = 0 :=
        Nat.eq_zero_of_not_pos (fun hp => P.yz (u.2.symm.trans (P.thirdSupport u.1 hp)))
      rw [hClass,sum_singleton] at h
      change _ = P.degree u.1 at h
      simpa only [PlacementDemand.degree,h₁,h₃,Nat.zero_add,Nat.add_zero] using h
    · intro v
      have h := (parts (pair i)).right v (some i.1)
      change (placementPartners (S i) Prod.fst Prod.snd v).card =
        ∑ j ∈ placementPairClass demand (placementReserveKind bulk) P.y P.z (some i.1),
          (demand j).degree v.1 at h
      have h₁ : P.first v.1 = 0 :=
        Nat.eq_zero_of_not_pos (fun hp => P.xz ((P.firstSupport v.1 hp).symm.trans v.2))
      have h₂ : P.second v.1 = 0 :=
        Nat.eq_zero_of_not_pos (fun hp => P.yz ((P.secondSupport v.1 hp).symm.trans v.2))
      rw [hClass,sum_singleton] at h
      change _ = P.degree v.1 at h
      simpa only [PlacementDemand.degree,h₁,h₂,Nat.zero_add] using h
    · simp
  let jobs := ids.attach.map job
  refine ⟨jobs,?_,?_,?_,?_,?_,?_⟩
  · change (ids.attach.map job).map Prod.fst = _
    rw [List.map_map]
    change ids.attach.map (fun i => demand i.1) = ids.map demand
    exact List.attach_map_val
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact hRows i
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    have hCard := (hRows i).count
    change (placementFibrePairs (S i)).card = (demand i.1).count at hCard
    rw [← hCard,placementFibrePairs,card_map,← Fintype.card_prod]
    exact card_le_univ _
  · apply List.pairwise_map.mpr
    have h := hDistinct.attach
    exact h.imp (fun {i j} hne => by
      rw [hEdges i,hEdges j]
      exact placement_partition_classes_disjoint ordered parts (pair i) (pair j) _ _
        (Or.inr (fun he => hne (Subtype.ext (Option.some.inj he)))))
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    rw [hEdges i]
    exact hAvailable.mono_left ((parts (pair i)).part_edges_available _ _)
  · intro j hj p
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    rw [hEdges i]
    exact placement_partition_classes_disjoint ordered parts (pair i) p _ _
      (Or.inr (by simp))

#print axioms PlacementPairPartition.part_edges_available
#print axioms placement_partition_classes_disjoint
#print axioms placement_fixed_jobs_from_partitions

end

end DLP.PaperC
