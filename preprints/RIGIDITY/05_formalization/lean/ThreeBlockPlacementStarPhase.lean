import ThreeBlockPlacementStarInput
import ThreeBlockPlacementStarScaleOrder
import ThreeBlockPlacementReserveProtection
import ThreeBlockPlacementConservation

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I J : Type*} [Fintype V] [Fintype J] {cell : V → C}

/-- A fixed-row type has only one later vertex and consumes no
later–later edge. -/
theorem placement_two_current_opposite_load (current : Finset C) (P : PlacementDemand cell)
    (hy : P.y ∈ current) (hz : P.z ∈ current) (u : V) (x : C)
    (hu : cell u ∉ current) (hx : x ∉ current) : P.directedLoad u x = 0 := by
  by_cases h : P.Contains x ∧ cell u ≠ x
  · have hX : P.x = x := by
      rcases h.1 with he | he | he
      · exact he
      · exact (hx (he ▸ hy)).elim
      · exact (hx (he ▸ hz)).elim
    have hNone : ¬ P.Contains (cell u) := by
      intro he
      rcases he with he | he | he
      · exact h.2 (he.symm.trans hX)
      · exact hu (he ▸ hy)
      · exact hu (he ▸ hz)
    rw [PlacementDemand.directedLoad,ite_eq_left h,P.degree_eq_zero_outside u hNone]
  · exact ite_eq_right h

theorem placement_fixed_opposite_loss
    (current : Finset C) (demand : J → PlacementDemand cell) (ids : List J)
    (used : Finset (Sym2 V)) (D : Finset (Finset V))
    (hApart : Disjoint (D.biUnion triEdges) used)
    (hDegree : ∀ u x, placementDirectedDegree cell (D.biUnion triEdges) u x =
      placementLoadSum (ids.map demand) u x)
    (hRoles : ∀ i ∈ ids, (demand i).y ∈ current ∧ (demand i).z ∈ current) :
    ∀ u x, cell u ∉ current → x ∉ current →
      placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x =
        placementDirectedDegree cell used u x := by
  intro u x hu hx
  rw [placement_directed_degree_union hApart.symm,hDegree]
  have hZero : placementLoadSum (ids.map demand) u x = 0 := by
    unfold placementLoadSum
    rw [List.sum_eq_zero_iff_forall_eq_nat,List.map_map]
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    exact placement_two_current_opposite_load current (demand i)
      (hRoles i hi).1 (hRoles i hi).2 u x hu hx
  rw [hZero,Nat.add_zero]

/-- Apply the scale Hall bound to the star jobs read from the
current–later partitions. The phase avoids the old edges and has
no internal current edge. -/
theorem placement_pack_stars_from_partitions [LinearOrder C]
    (G : Host V I) (F : Set (Multiset I)) (active current : Finset C)
    (demand : J → PlacementDemand cell) (bulk : J → Prop) (used : Finset (Sym2 V))
    {pairs : Finset (C × C)} (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (parts : ∀ p : pairs, PlacementPairPartition demand (placementReserveKind bulk)
      (edges G \ used) p.1.1 p.1.2)
    (ids : List J) (hDistinct : ids.Nodup) (q : ℕ) {m H W ε R : ℝ}
    (hq : 1 ≤ q) (hm : 0 < m) (hH : 0 ≤ H) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hSmall : 2*(q : ℝ)*ε ≤ 1/8) (hCut : 4*(4*(q : ℝ)+3)*(H+W+1) ≤ R)
    (hSize : ∀ x ∈ active, m ≤ (Fintype.card (ReserveFibre cell x) : ℝ))
    (hOrder : ids.Pairwise (fun i j => (demand i).count ≤ (demand j).count))
    (hLen : ids.length ≤ q)
    (hTypes : ∀ i ∈ ids, (demand i).Allows G F ∧ ¬ bulk i ∧
      (demand i).x ∈ current ∧ (demand i).y ∉ current ∧ (demand i).z ∉ current ∧
      ((demand i).x,(demand i).y) ∈ pairs ∧ ((demand i).x,(demand i).z) ∈ pairs)
    (hActive : ∀ i ∈ ids, ∀ x, (demand i).Contains x → x ∈ active)
    (hWidth : ∀ i ∈ ids, ∀ u, (demand i).Contains (cell u) →
      ((demand i).degree u : ℝ) ≤ ((demand i).count : ℝ)/Fintype.card (ReserveFibre cell (cell u))+W)
    (hRoot : ∀ i ∈ ids, ∀ u, cell u = (demand i).x →
      ((demand i).count : ℝ)/Fintype.card (ReserveFibre cell (demand i).x)-W ≤ ((demand i).first u : ℝ))
    (hHigh : ∀ i ∈ ids, R ≤ ((demand i).count : ℝ)/Fintype.card (ReserveFibre cell (demand i).x))
    (hSepScale : ∀ i ∈ ids, (Fintype.card (ReserveFibre cell (demand i).x) : ℝ) ≤
      ε*Fintype.card (ReserveFibre cell (demand i).y) ∧
      (Fintype.card (ReserveFibre cell (demand i).x) : ℝ) ≤ ε*Fintype.card (ReserveFibre cell (demand i).z))
    (hOld : ∀ u x, cell u ∈ active → x ∈ active → cell u ∉ current → x ∉ current →
      (placementDirectedDegree cell used u x : ℝ) ≤ H+q*(ε*R+W)) :
    ∃ D : Finset (Finset V),
      IsDecomposition G F (D.biUnion triEdges) D ∧ Disjoint (D.biUnion triEdges) used ∧
      placementWithin cell current (D.biUnion triEdges) = ∅ ∧
      (∀ u x, placementDirectedDegree cell (D.biUnion triEdges) u x =
        placementLoadSum (ids.map demand) u x) := by
  have hAvail : Disjoint (edges G \ used) used := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  obtain ⟨jobs,hJobs,hSep,hFree⟩ :=
    placement_star_jobs_from_partitions demand bulk (edges G \ used) used hAvail ordered parts ids hDistinct
      (fun i hi => (hTypes i hi).2.2.2.2.2.1) (fun i hi => (hTypes i hi).2.2.2.2.2.2)
      (fun i hi => (hTypes i hi).2.1)
  have hMem (j : PlacementStarJob cell) (hj : j ∈ jobs) : ∃ i ∈ ids, demand i = j.demand :=
    List.mem_map.mp (hJobs ▸ List.mem_map_of_mem hj)
  have hJobOrder : jobs.Pairwise (fun a b => a.demand.count ≤ b.demand.count) := by
    have h : (ids.map demand).Pairwise (fun P Q => P.count ≤ Q.count) := List.pairwise_map.mpr hOrder
    rw [← hJobs] at h
    exact (List.pairwise_map (f := PlacementStarJob.demand)
      (R := fun P Q : PlacementDemand cell => P.count ≤ Q.count)).mp h
  have hJobLen : jobs.length ≤ q := by
    have h := congrArg List.length hJobs
    simp only [List.length_map] at h
    exact h.trans_le hLen
  let size x := (Fintype.card (ReserveFibre cell x) : ℝ)
  let size' x := max m (size x)
  have hSize' (x : C) (hx : x ∈ active) : size' x = size x := max_eq_right (hSize x hx)
  have hJobActive (j : PlacementStarJob cell) (hj : j ∈ jobs) (x : C) (hx : j.demand.Contains x) :
      x ∈ active := by
    obtain ⟨i,hi,he⟩ := hMem j hj
    exact hActive i hi x (he.symm ▸ hx)
  have hRoles (j : PlacementStarJob cell) (hj : j ∈ jobs) :
      j.demand.Allows G F ∧ j.demand.x ∈ current ∧ j.demand.y ∉ current ∧ j.demand.z ∉ current := by
    obtain ⟨i,hi,he⟩ := hMem j hj
    rw [← he]
    obtain ⟨ha,_,hx,hy,hz,_,_⟩ := hTypes i hi
    exact ⟨ha,hx,hy,hz⟩
  have plan : PlacementStarPlan current G F (placementDirectedDegree cell used) jobs := by
    refine placement_star_plan_of_scale current G F jobs (placementDirectedDegree cell used) size'
      q hq hH hW hε hSmall hCut (fun _ => hm.trans_le (le_max_left _ _)) hJobOrder hJobLen hRoles ?_ ?_ ?_ ?_ ?_
    · intro j hj u
      by_cases hu : j.demand.Contains (cell u)
      · rw [hSize' _ (hJobActive j hj _ hu)]
        obtain ⟨i,hi,he⟩ := hMem j hj
        rw [← he]
        exact hWidth i hi u (he.symm ▸ hu)
      · rw [j.demand.degree_eq_zero_outside u hu,Nat.cast_zero]
        have hp : 0 < size' (cell u) := hm.trans_le (le_max_left _ _)
        positivity
    · intro j hj u hu
      rw [hSize' _ (hJobActive j hj _ (Or.inl rfl))]
      obtain ⟨i,hi,he⟩ := hMem j hj
      rw [← he]
      exact hRoot i hi u (he.symm ▸ j.lists.rootCell u hu)
    · intro j hj
      rw [hSize' _ (hJobActive j hj _ (Or.inl rfl))]
      obtain ⟨i,hi,he⟩ := hMem j hj
      rw [← he]
      exact hHigh i hi
    · intro j hj
      rw [hSize' _ (hJobActive j hj _ (Or.inl rfl)),
        hSize' _ (hJobActive j hj _ (Or.inr (Or.inl rfl))),
        hSize' _ (hJobActive j hj _ (Or.inr (Or.inr rfl)))]
      obtain ⟨i,hi,he⟩ := hMem j hj
      rw [← he]
      exact hSepScale i hi
    · intro j hj u
      obtain ⟨_,_,hy,hz⟩ := hRoles j hj
      have hY := hJobActive j hj _ (Or.inr (Or.inl rfl))
      have hZ := hJobActive j hj _ (Or.inr (Or.inr rfl))
      exact ⟨fun hu => hOld u _ (hu.symm ▸ hY) hZ (hu.symm ▸ hy) hz,
        fun hu => hOld u _ (hu.symm ▸ hZ) hY (hu.symm ▸ hz) hy⟩
  obtain ⟨pieces,hPieces,hApart,hAvoid,_⟩ :=
    placement_pack_star_order current G F plan used (fun _ _ => le_rfl) hSep hFree
  have hReal : List.Forall₂ (fun P D => P.Realizes G F D) (ids.map demand) pieces := by
    rw [← hJobs,List.forall₂_map_left_iff]
    exact hPieces.imp (fun _ _ h => h.1)
  obtain ⟨hD,hDegree⟩ := placement_assemble_phase G F hReal hApart
  let D := pieces.foldr (fun Q S => Q ∪ S) ∅
  have hUnion : D.biUnion triEdges = placementEdgeUnion pieces := hD.2.2
  have hOldFree (ps : List (Finset (Finset V))) (h : ∀ P ∈ ps, Disjoint (P.biUnion triEdges) used) :
      Disjoint (placementEdgeUnion ps) used := by
    induction ps with
    | nil => simp [placementEdgeUnion]
    | cons P ps ih =>
        change Disjoint (P.biUnion triEdges ∪ placementEdgeUnion ps) used
        exact disjoint_union_left.mpr
          ⟨h P List.mem_cons_self,ih (fun T ht => h T (List.mem_cons_of_mem _ ht))⟩
  have hWithin {js : List (PlacementStarJob cell)} {ps : List (Finset (Finset V))}
      (h : List.Forall₂ (fun j D => j.demand.Realizes G F D ∧
        ∀ T ∈ D, j.lists.TriangleOn j.lists.roots T) js ps)
      (hSides : ∀ j ∈ js, j.demand.y ∉ current ∧ j.demand.z ∉ current) :
      placementWithin cell current (placementEdgeUnion ps) = ∅ := by
    induction h with
    | nil => simp [placementWithin,placementEdgeUnion]
    | @cons j Q js ps hHead hTail ih =>
        change placementWithin cell current (Q.biUnion triEdges ∪ placementEdgeUnion ps) = ∅
        have hHead' := hSides j List.mem_cons_self
        have hQ := placement_one_current_within_empty current j.demand Q hHead.1 hHead'.1 hHead'.2
        have hRest := ih (fun k hk => hSides k (List.mem_cons_of_mem _ hk))
        unfold placementWithin at *
        rw [filter_union,hQ,hRest,empty_union]
  refine ⟨D,hUnion.symm ▸ hD,hUnion.symm ▸ hOldFree pieces hAvoid,?_,hUnion.symm ▸ hDegree⟩
  rw [hUnion]
  exact hWithin hPieces (fun j hj => (hRoles j hj).2.2)

#print axioms placement_fixed_opposite_loss
#print axioms placement_pack_stars_from_partitions

end

end DLP.PaperC
