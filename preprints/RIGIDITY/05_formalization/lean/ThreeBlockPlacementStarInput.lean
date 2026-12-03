import ThreeBlockPlacementFixedInput
import ThreeBlockPlacementStarFibre

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C J : Type*} [Fintype V] [Fintype J] {cell : V → C}

private theorem placement_first_degree (P : PlacementDemand cell) (u : ReserveFibre cell P.x) :
    P.degree u.1 = P.first u.1 := by
  have h₂ := Nat.eq_zero_of_not_pos (fun hp => P.xy (u.2.symm.trans (P.secondSupport u.1 hp)))
  have h₃ := Nat.eq_zero_of_not_pos (fun hp => P.xz (u.2.symm.trans (P.thirdSupport u.1 hp)))
  simp [PlacementDemand.degree,h₂,h₃]

private theorem placement_second_degree (P : PlacementDemand cell) (v : ReserveFibre cell P.y) :
    P.degree v.1 = P.second v.1 := by
  have h₁ := Nat.eq_zero_of_not_pos (fun hp => P.xy ((P.firstSupport v.1 hp).symm.trans v.2))
  have h₃ := Nat.eq_zero_of_not_pos (fun hp => P.yz (v.2.symm.trans (P.thirdSupport v.1 hp)))
  simp [PlacementDemand.degree,h₁,h₃]

private theorem placement_third_degree (P : PlacementDemand cell) (v : ReserveFibre cell P.z) :
    P.degree v.1 = P.third v.1 := by
  have h₁ := Nat.eq_zero_of_not_pos (fun hp => P.xz ((P.firstSupport v.1 hp).symm.trans v.2))
  have h₂ := Nat.eq_zero_of_not_pos (fun hp => P.yz ((P.secondSupport v.1 hp).symm.trans v.2))
  simp [PlacementDemand.degree,h₁,h₂]

/-- For a high one-current type, the two sampled pair classes
give both star lists. Their physical root edges are disjoint
across the jobs and available after the fixed-pair phase. -/
theorem placement_star_jobs_from_partitions [LinearOrder C]
    (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (available used : Finset (Sym2 V)) (hAvailable : Disjoint available used)
    {pairs : Finset (C × C)} (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (parts : ∀ p : pairs,
      PlacementPairPartition demand (placementReserveKind bulk) available p.1.1 p.1.2)
    (ids : List J) (hDistinct : ids.Nodup)
    (hPairL : ∀ i ∈ ids, ((demand i).x,(demand i).y) ∈ pairs)
    (hPairR : ∀ i ∈ ids, ((demand i).x,(demand i).z) ∈ pairs)
    (hCross : ∀ i ∈ ids, ¬ bulk i) :
    ∃ jobs : List (PlacementStarJob cell),
      jobs.map PlacementStarJob.demand = ids.map demand ∧
      jobs.Pairwise (fun a b => Disjoint a.lists.edges b.lists.edges) ∧
      ∀ j ∈ jobs, Disjoint j.lists.edges used := by
  let leftKey (i : {i // i ∈ ids}) : pairs := ⟨_,hPairL i.1 i.2⟩
  let rightKey (i : {i // i ∈ ids}) : pairs := ⟨_,hPairR i.1 i.2⟩
  let leftPairs (i : {i // i ∈ ids}) := (parts (leftKey i)).part (some i.1)
  let rightPairs (i : {i // i ∈ ids}) := (parts (rightKey i)).part (some i.1)
  let leftEdges (i : {i // i ∈ ids}) :=
    placementFibreEdges (leftPairs i) (ordered (leftKey i).1 (leftKey i).2).ne
  let rightEdges (i : {i // i ∈ ids}) :=
    placementFibreEdges (rightPairs i) (ordered (rightKey i).1 (rightKey i).2).ne
  have lists (i : {i // i ∈ ids}) :
      ∃ L : PlacementStarLists (demand i.1), L.edges = leftEdges i ∪ rightEdges i := by
    let P := demand i.1
    have hiL : i.1 ∈ placementPairTypes demand P.x P.y :=
      (placement_mem_pair_types _ _ _ _).mpr ⟨Or.inl rfl,Or.inr (Or.inl rfl)⟩
    have hiR : i.1 ∈ placementPairTypes demand P.x P.z :=
      (placement_mem_pair_types _ _ _ _).mpr ⟨Or.inl rfl,Or.inr (Or.inr rfl)⟩
    have hL := placement_reserve_cross_class demand bulk P.x P.y i.1 hiL (hCross i.1 i.2)
    have hR := placement_reserve_cross_class demand bulk P.x P.z i.1 hiR (hCross i.1 i.2)
    have hL₁ (u : ReserveFibre cell P.x) :
        (placementPartners (leftPairs i) Prod.snd Prod.fst u).card = P.first u.1 := by
      have h := (parts (leftKey i)).left u (some i.1)
      change _ = ∑ j ∈ placementPairClass demand (placementReserveKind bulk) P.x P.y (some i.1),
        (demand j).degree u.1 at h
      rw [hL,sum_singleton] at h
      exact h.trans (placement_first_degree P u)
    have hL₂ (v : ReserveFibre cell P.y) :
        (placementPartners (leftPairs i) Prod.fst Prod.snd v).card = P.second v.1 := by
      have h := (parts (leftKey i)).right v (some i.1)
      change _ = ∑ j ∈ placementPairClass demand (placementReserveKind bulk) P.x P.y (some i.1),
        (demand j).degree v.1 at h
      rw [hL,sum_singleton] at h
      exact h.trans (placement_second_degree P v)
    have hR₁ (u : ReserveFibre cell P.x) :
        (placementPartners (rightPairs i) Prod.snd Prod.fst u).card = P.first u.1 := by
      have h := (parts (rightKey i)).left u (some i.1)
      change _ = ∑ j ∈ placementPairClass demand (placementReserveKind bulk) P.x P.z (some i.1),
        (demand j).degree u.1 at h
      rw [hR,sum_singleton] at h
      exact h.trans (placement_first_degree P u)
    have hR₂ (w : ReserveFibre cell P.z) :
        (placementPartners (rightPairs i) Prod.fst Prod.snd w).card = P.third w.1 := by
      have h := (parts (rightKey i)).right w (some i.1)
      change _ = ∑ j ∈ placementPairClass demand (placementReserveKind bulk) P.x P.z (some i.1),
        (demand j).degree w.1 at h
      rw [hR,sum_singleton] at h
      exact h.trans (placement_third_degree P w)
    obtain ⟨L,hE⟩ := placement_star_lists_of_fibres P (leftPairs i) (rightPairs i) hL₁ hL₂ hR₁ hR₂
    refine ⟨L,hE.trans ?_⟩
    dsimp only [leftEdges,rightEdges]
    rw [placement_fibre_edges_as_image,placement_fibre_edges_as_image]
  choose L hEdges using lists
  let job (i : {i // i ∈ ids}) : PlacementStarJob cell := ⟨demand i.1,L i⟩
  let jobs := ids.attach.map job
  refine ⟨jobs,?_,?_,?_⟩
  · change (ids.attach.map job).map PlacementStarJob.demand = _
    rw [List.map_map]
    change ids.attach.map (fun i => demand i.1) = ids.map demand
    exact List.attach_map_val
  · apply List.pairwise_map.mpr
    have h := hDistinct.attach
    exact h.imp (fun {i j} hne => by
      change Disjoint (L i).edges (L j).edges
      rw [hEdges i,hEdges j,disjoint_union_left,disjoint_union_right,disjoint_union_right]
      have hLabel : (some i.1 : Option J) ≠ some j.1 := fun he => hne (Subtype.ext (Option.some.inj he))
      exact ⟨⟨placement_partition_classes_disjoint ordered parts (leftKey i) (leftKey j) _ _ (Or.inr hLabel),
          placement_partition_classes_disjoint ordered parts (leftKey i) (rightKey j) _ _ (Or.inr hLabel)⟩,
        placement_partition_classes_disjoint ordered parts (rightKey i) (leftKey j) _ _ (Or.inr hLabel),
        placement_partition_classes_disjoint ordered parts (rightKey i) (rightKey j) _ _ (Or.inr hLabel)⟩)
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    change Disjoint (L i).edges used
    rw [hEdges i]
    exact disjoint_union_left.mpr
      ⟨hAvailable.mono_left ((parts (leftKey i)).part_edges_available _ _),
        hAvailable.mono_left ((parts (rightKey i)).part_edges_available _ _)⟩

#print axioms placement_star_jobs_from_partitions

end

end DLP.PaperC
