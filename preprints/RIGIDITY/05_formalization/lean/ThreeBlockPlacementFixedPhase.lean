import ThreeBlockPlacementFixedInput
import ThreeBlockPlacementFixedScaleOrder
import ThreeBlockPlacementReserveProtection
import ThreeBlockPlacementConservation
import ThreeBlockPlacementCrossProfile

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I J : Type*} [Fintype V] [Fintype J] {cell : V → C}

/-- Place the high two-current types using the sampled internal
pairs as fixed rows. The scale bounds control the two moving pairs,
and every reserved color class stays available. -/
theorem placement_pack_fixed_from_partitions [LinearOrder C]
    (G : Host V I) (F : Set (Multiset I)) (active current : Finset C)
    (demand : J → PlacementDemand cell) (bulk : J → Prop) (used : Finset (Sym2 V))
    {pairs : Finset (C × C)} (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (hInternal : ∀ p ∈ pairs, p.1 ∈ current ∧ p.2 ∈ current)
    (parts : ∀ p : pairs, PlacementPairPartition demand (placementReserveKind bulk)
      (edges G \ used) p.1.1 p.1.2)
    (ids : List J) (hDistinct : ids.Nodup) (E F₀ q W B : ℕ) {m M ε : ℝ}
    (hB : 1 ≤ B) (hm : 0 < m)
    (hSize : ∀ x ∈ active, m ≤ (Fintype.card (ReserveFibre cell x) : ℝ))
    (hEarly : (E : ℝ) ≤ ε*m)
    (hBudget : placementTwoCurrentBudget m W F₀ q B ε < 1)
    (hOrder : ids.Pairwise (fun i j => (demand i).count ≤ (demand j).count))
    (hLen : ids.length ≤ q)
    (hType : ∀ i ∈ ids, (demand i).Allows G F ∧ ¬ bulk i ∧
      (demand i).x ∉ current ∧ ((demand i).y,(demand i).z) ∈ pairs)
    (hActive : ∀ i ∈ ids, ∀ x, (demand i).Contains x → x ∈ active)
    (hWidth : ∀ i ∈ ids, ∀ u, (demand i).Contains (cell u) →
      ((demand i).degree u : ℝ) ≤ ((demand i).count : ℝ)/Fintype.card (ReserveFibre cell (cell u))+W)
    (hUsed : let H := E+F₀+q*(B*(E+F₀+W+1)+W)
      ∀ u x, cell u ∈ active → x ∈ active →
        ((cell u ∈ current ∧ x ∉ current) ∨ (cell u ∉ current ∧ x ∈ current)) →
        placementDirectedDegree cell used u x ≤ H)
    (hCurrent : ∀ x ∈ current, (Fintype.card (ReserveFibre cell x) : ℝ) ≤ M)
    (hLater : ∀ i ∈ ids, M ≤ ε*Fintype.card (ReserveFibre cell (demand i).x))
    (hHigh : ∀ i ∈ ids, (B : ℝ)*(E+F₀+W+1)*m ≤ ((demand i).count : ℝ)) :
    ∃ D : Finset (Finset V),
      IsDecomposition G F (D.biUnion triEdges) D ∧ Disjoint (D.biUnion triEdges) used ∧
      (∀ p : pairs, Disjoint (D.biUnion triEdges)
        (placementFibreEdges ((parts p).part none) (ordered p.1 p.2).ne)) ∧
      (∀ u x, placementDirectedDegree cell (D.biUnion triEdges) u x =
        placementLoadSum (ids.map demand) u x) ∧
      (∀ x y, x ∈ current → y ∉ current → ∀ u z,
        ((cell u = x ∧ z = y) ∨ (cell u = y ∧ z = x)) →
        (placementDirectedDegree cell (D.biUnion triEdges) u z : ℝ) ≤
          (Fintype.card (ReserveFibre cell x) : ℝ) *
            ((univ : Finset V).filter (fun v => cell v ∈ current)).card /
              Fintype.card (ReserveFibre cell (cell u)) + (q : ℝ)*W) := by
  have hAvail : Disjoint (edges G \ used) used :=
    disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  obtain ⟨jobs,hJobs,hRows,hCount,hSep,hFree,hReserve⟩ :=
    placement_fixed_jobs_from_partitions demand bulk (edges G \ used) used hAvail ordered parts
      ids hDistinct (fun i hi => (hType i hi).2.2.2) (fun i hi => (hType i hi).2.1)
  have hMem (j : PlacementAssignedJob cell) (hj : j ∈ jobs) :
      ∃ i ∈ ids, demand i = j.1 :=
    List.mem_map.mp (hJobs ▸ List.mem_map_of_mem hj)
  have hJobOrder : jobs.Pairwise (fun a b => a.1.count ≤ b.1.count) := by
    have h : (ids.map demand).Pairwise (fun P Q => P.count ≤ Q.count) :=
      List.pairwise_map.mpr hOrder
    rw [← hJobs] at h
    exact (List.pairwise_map (f := Prod.fst)
      (R := fun P Q : PlacementDemand cell => P.count ≤ Q.count)).mp h
  have hJobLen : jobs.length ≤ q := by
    have h := congrArg List.length hJobs
    simp only [List.length_map] at h
    exact h.trans_le hLen
  let H := E+F₀+q*(B*(E+F₀+W+1)+W)
  let size (x : C) := (Fintype.card (ReserveFibre cell x) : ℝ)
  let size' (x : C) := max m (size x)
  have hSize' (x : C) (hx : x ∈ active) : size' x = size x := max_eq_right (hSize x hx)
  let crosses (a b : C) : Prop := a ∈ active ∧ b ∈ active ∧
    ((a ∈ current ∧ b ∉ current) ∨ (a ∉ current ∧ b ∈ current))
  let base (a b : C) := if crosses a b then H else Fintype.card V
  have hState (u : V) (x : C) : placementDirectedDegree cell used u x ≤ base (cell u) x := by
    unfold base
    split
    · rename_i h
      exact hUsed u x h.1 h.2.1 h.2.2
    · exact card_le_univ _
  have hRoles (j : PlacementAssignedJob cell) (hj : j ∈ jobs) :
      j.1.x ∉ current ∧ j.1.y ∈ current ∧ j.1.z ∈ current := by
    obtain ⟨i,hi,he⟩ := hMem j hj
    rw [← he]
    exact ⟨(hType i hi).2.2.1,(hInternal _ ((hType i hi).2.2.2)).1,
      (hInternal _ ((hType i hi).2.2.2)).2⟩
  have hJobActive (j : PlacementAssignedJob cell) (hj : j ∈ jobs) (x : C) (hx : j.1.Contains x) :
      x ∈ active := by
    obtain ⟨i,hi,he⟩ := hMem j hj
    exact hActive i hi x (he.symm ▸ hx)
  have plan : PlacementAssignedPlan current G F (fun u x => base (cell u) x) jobs := by
    refine placement_assigned_plan_of_scale current G F jobs base size' E F₀ q W B (M := M)
      hB hm (fun _ => le_max_left _ _) hEarly hBudget hJobOrder hJobLen ?_ ?_ ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨i,hi,he⟩ := hMem j hj
      obtain ⟨hx,hy,hz⟩ := hRoles j hj
      exact ⟨he ▸ (hType i hi).1,hRows j hj,hx,hy,hz⟩
    · intro j hj u
      by_cases hu : j.1.Contains (cell u)
      · rw [hSize' _ (hJobActive j hj _ hu)]
        obtain ⟨i,hi,he⟩ := hMem j hj
        rw [← he]
        exact hWidth i hi u (he.symm ▸ hu)
      · rw [j.1.degree_eq_zero_outside u hu,Nat.cast_zero]
        have hp : 0 < size' (cell u) := hm.trans_le (le_max_left _ _)
        positivity
    · dsimp only
      intro j hj
      obtain ⟨hx,hy,hz⟩ := hRoles j hj
      have ha := hJobActive j hj _ (Or.inl rfl)
      have hb := hJobActive j hj _ (Or.inr (Or.inl rfl))
      have hc := hJobActive j hj _ (Or.inr (Or.inr rfl))
      simp [base,crosses,ha,hb,hc,hx,hy,hz,H]
    · intro j hj
      rw [hSize' _ (hJobActive j hj _ (Or.inl rfl))]
      obtain ⟨i,hi,he⟩ := hMem j hj
      rw [← he]
      exact hLater i hi
    · intro j hj
      obtain ⟨_,hy,hz⟩ := hRoles j hj
      rw [hSize' _ (hJobActive j hj _ (Or.inr (Or.inl rfl))),
        hSize' _ (hJobActive j hj _ (Or.inr (Or.inr rfl)))]
      have h : (j.1.count : ℝ) ≤ size j.1.y*size j.1.z := by
        dsimp [size]
        exact_mod_cast hCount j hj
      have hp (x : C) : 0 ≤ size x := Nat.cast_nonneg _
      exact ⟨h.trans (mul_le_mul_of_nonneg_left (hCurrent _ hz) (hp _)),
        h.trans (by simpa only [mul_comm (size j.1.y) (size j.1.z)] using
          mul_le_mul_of_nonneg_left (hCurrent _ hy) (hp j.1.z))⟩
    · intro j hj
      obtain ⟨i,hi,he⟩ := hMem j hj
      rw [← he]
      exact hHigh i hi
  obtain ⟨pieces,hPlaced,hSep',hAvoid,_⟩ :=
    placement_pack_assigned_order current G F plan used hState hSep hFree
  have hReal : List.Forall₂ (fun P D => P.Realizes G F D) (ids.map demand) pieces := by
    rw [← hJobs,List.forall₂_map_left_iff]
    exact hPlaced.imp (fun _ _ h => h.1)
  obtain ⟨hD,hDegree⟩ := placement_assemble_phase G F hReal hSep'
  let D := pieces.foldr (fun Q S => Q ∪ S) ∅
  have hUnion : D.biUnion triEdges = placementEdgeUnion pieces := hD.2.2
  have combine (ps : List (Finset (Finset V))) (S : Finset (Sym2 V))
      (h : ∀ P ∈ ps, Disjoint (P.biUnion triEdges) S) : Disjoint (placementEdgeUnion ps) S := by
    induction ps with
    | nil => simp [placementEdgeUnion]
    | cons P ps ih =>
        exact disjoint_union_left.mpr
          ⟨h P List.mem_cons_self,ih (fun T ht => h T (List.mem_cons_of_mem _ ht))⟩
  have read (p : pairs) : Disjoint (placementEdgeUnion pieces)
      (placementFibreEdges ((parts p).part none) (ordered p.1 p.2).ne) := by
    let reserve := placementFibreEdges ((parts p).part none) (ordered p.1 p.2).ne
    have hInside : ∀ e ∈ reserve, ∀ u ∈ e, cell u ∈ current := by
      intro e he u hu
      obtain ⟨r,_,rfl⟩ := mem_map.mp he
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact r.1.2.symm ▸ (hInternal p.1 p.2).1
      · exact r.2.2.symm ▸ (hInternal p.1 p.2).2
    have hPart {js : List (PlacementAssignedJob cell)} {ps : List (Finset (Finset V))}
        (h : List.Forall₂ (fun j D => j.1.Realizes G F D ∧
          placementWithin cell current (D.biUnion triEdges) = placementAssignedEdges j) js ps)
        (hFree : ∀ j ∈ js, Disjoint (placementAssignedEdges j) reserve) :
        ∀ Q ∈ ps, Disjoint (Q.biUnion triEdges) reserve := by
      induction h with
      | nil => simp
      | @cons j Q js ps hHead hTail ih =>
          intro T hT
          rcases List.mem_cons.mp hT with rfl | hRest
          · apply (placement_reserve_disjoint_from_phase current reserve _ hInside ?_).symm
            rw [hHead.2]
            exact (hFree _ List.mem_cons_self).symm
          · exact ih (fun k hk => hFree k (List.mem_cons_of_mem _ hk)) T hRest
    exact combine pieces reserve (hPart hPlaced (fun j hj => hReserve j hj p))
  refine ⟨D,hUnion.symm ▸ hD,hUnion.symm ▸ combine pieces used hAvoid,
    fun p => hUnion.symm ▸ read p,hUnion.symm ▸ hDegree,?_⟩
  intro x y hx hy u z hEnds
  rw [hUnion,hDegree,← hJobs]
  let size₀ (r : C) := @Fintype.card (ReserveFibre cell r)
    (@Subtype.fintype V (fun v => cell v = r) (fun v => Classical.propDecidable (cell v = r)) _)
  let order₀ := (@filter V (fun v => cell v ∈ current)
    (fun v => @Finset.decidableMem C (fun a b => Classical.propDecidable (a = b)) (cell v) current)
      univ).card
  have hCard (r : C) : size₀ r = Fintype.card (ReserveFibre cell r) :=
    congrArg (fun v : Fintype (ReserveFibre cell r) => @Fintype.card _ v) (Subsingleton.elim _ _)
  have hOrder₀ : order₀ = ((univ : Finset V).filter (fun v => cell v ∈ current)).card := by
    apply congrArg Finset.card
    ext v
    simp only [mem_filter]
  have hWidths (j : PlacementAssignedJob cell) (hj : j ∈ jobs)
      (hu : j.1.Contains (cell u)) : (j.1.degree u : ℝ) ≤
        (j.1.count : ℝ)/size₀ (cell u)+W := by
    obtain ⟨i,hi,he⟩ := hMem j hj
    rw [← he,hCard]
    exact hWidth i hi u (he.symm ▸ hu)
  have hProfile := placement_assigned_cross_profile current jobs x y hx hy u z hEnds
    (Nat.cast_nonneg W) hRows hRoles hSep hWidths
  change _ ≤ (size₀ x : ℝ)*order₀/size₀ (cell u)+(jobs.length : ℝ)*W at hProfile
  simp only [hCard,hOrder₀] at hProfile
  exact hProfile.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJobLen) (Nat.cast_nonneg W)))

#print axioms placement_pack_fixed_from_partitions

end

end DLP.PaperC
