import ThreeBlockPlacementNamedLists

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

theorem placement_load_sum_sublist {types all : List (PlacementDemand cell)}
    (h : types.Sublist all) (u : V) (v : C) :
    placementLoadSum types u v ≤ placementLoadSum all u v := by
  induction h with
  | slnil => exact le_rfl
  | cons t h ih =>
      simp only [placementLoadSum,List.map_cons,List.sum_cons] at ih ⊢
      omega
  | cons_cons t h ih =>
      simp only [placementLoadSum,List.map_cons,List.sum_cons] at ih ⊢
      omega

/-- At a later vertex, charge each type meeting the current group
to one of its current cells. This bounds directed loss by the sum
of the available degrees into the group. -/
theorem placement_meeting_load_budget (current : Finset C) (types : List (PlacementDemand cell))
    (hRoot : ∀ P ∈ types, ∃ x ∈ current, P.Contains x)
    (u : V) (z : C) (hu : cell u ∉ current) :
    placementLoadSum types u z ≤ ∑ x ∈ current, placementLoadSum types u x := by
  have hOne (P : PlacementDemand cell) (hp : P ∈ types) :
      P.directedLoad u z ≤ ∑ x ∈ current, P.directedLoad u x := by
    obtain ⟨x,hx,hP⟩ := hRoot P hp
    have hne : cell u ≠ x := fun h => hu (h.symm ▸ hx)
    have he : P.directedLoad u x = P.degree u := ite_eq_left ⟨hP,hne⟩
    have hCap : P.directedLoad u z ≤ P.degree u := by
      unfold PlacementDemand.directedLoad
      split <;> omega
    rw [← he] at hCap
    exact hCap.trans (single_le_sum (fun x _ => Nat.zero_le (P.directedLoad u x)) hx)
  have hSum (ts : List (PlacementDemand cell)) :
      ((ts.map fun P => ∑ x ∈ current, P.directedLoad u x)).sum =
        ∑ x ∈ current, placementLoadSum ts u x := by
    induction ts with
    | nil => simp [placementLoadSum]
    | cons P tail ih =>
        simp only [List.map_cons,List.sum_cons,placementLoadSum] at ih ⊢
        rw [ih,Finset.sum_add_distrib]
  have hLe (ts : List (PlacementDemand cell)) (ht : ∀ P ∈ ts, P ∈ types) :
      placementLoadSum ts u z ≤ ((ts.map fun P => ∑ x ∈ current, P.directedLoad u x)).sum := by
    induction ts with
    | nil => simp [placementLoadSum]
    | cons P tail ih =>
        simp only [placementLoadSum,List.map_cons,List.sum_cons]
        exact Nat.add_le_add (hOne P (ht P List.mem_cons_self))
          (ih (fun Q hQ => ht Q (List.mem_cons_of_mem _ hQ)))
  calc
    _ ≤ ((types.map fun P => ∑ x ∈ current, P.directedLoad u x)).sum := hLe types (fun _ h => h)
    _ = ∑ x ∈ current, placementLoadSum types u x := hSum types

/-- Each named cell has only one vertex. -/
theorem placement_named_load_budget (current : Finset C) (types : List (PlacementDemand cell))
    (hRoot : ∀ P ∈ types, P.x ∈ current)
    (hLedger : ∀ u x, x ∈ current → placementLoadSum types u x ≤ 1)
    (u : V) (z : C) (hu : cell u ∉ current) :
    placementLoadSum types u z ≤ current.card := by
  calc
    _ ≤ ∑ x ∈ current, placementLoadSum types u x :=
      placement_meeting_load_budget current types (fun P h => ⟨P.x,hRoot P h,Or.inl rfl⟩) u z hu
    _ ≤ ∑ _x ∈ current, 1 := sum_le_sum (hLedger u)
    _ = current.card := by simp

/-- The exact ledger bounds each aggregate later-pair loss by the
order of the current group. -/
theorem placement_group_later_load_budget (current : Finset C)
    (types all : List (PlacementDemand cell)) (available : Finset (Sym2 V))
    (hTypes : types.Sublist all) (hRoot : ∀ P ∈ types, ∃ x ∈ current, P.Contains x)
    (hLedger : ∀ u x, placementLoadSum all u x ≤ placementDirectedDegree cell available u x)
    (u : V) (z : C) (hu : cell u ∉ current) :
    placementLoadSum types u z ≤ ((univ : Finset V).filter (fun v => cell v ∈ current)).card := by
  let row (x : C) := (univ : Finset V).filter (fun v => cell v = x ∧ s(u,v) ∈ available)
  have hDisj : (current : Set C).PairwiseDisjoint row := by
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro v hx hy
    exact hne ((mem_filter.mp hx).2.1.symm.trans (mem_filter.mp hy).2.1)
  have hSub : current.biUnion row ⊆ (univ : Finset V).filter (fun v => cell v ∈ current) := by
    intro v hv
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1.symm ▸ hx⟩
  calc
    _ ≤ ∑ x ∈ current, placementLoadSum types u x := placement_meeting_load_budget current types hRoot u z hu
    _ ≤ ∑ x ∈ current, (row x).card := sum_le_sum (fun x _ =>
      (placement_load_sum_sublist hTypes u x).trans (hLedger u x))
    _ = (current.biUnion row).card := (card_biUnion hDisj).symm
    _ ≤ _ := card_le_card hSub

/-- The cumulative bound includes the current job, which is the
quantity checked by Hall in the star construction. -/
theorem placement_named_star_plan (current : Finset C) (G : Host V I) (F : Set (Multiset I))
    (d : ℕ) (jobs : List (PlacementStarJob cell)) (state : V → C → ℕ)
    (hTypes : ∀ J ∈ jobs, J.demand.Allows G F ∧
      J.demand.x ∈ current ∧ J.demand.y ∉ current ∧ J.demand.z ∉ current)
    (hSize : ∀ J ∈ jobs, ∀ u ∈ J.lists.roots, 2*d ≤ J.demand.first u)
    (hBudget : ∀ u v, cell u ∉ current → v ∉ current →
      state u v + placementLoadSum (jobs.map PlacementStarJob.demand) u v ≤ d) :
    PlacementStarPlan current G F state jobs := by
  induction jobs generalizing state with
  | nil => exact .nil _
  | cons J tail ih =>
      obtain ⟨ha,hx,hy,hz⟩ := hTypes J List.mem_cons_self
      refine .cons ha hx hy hz d (hSize J List.mem_cons_self) ?_ ?_ ?_
      · intro v hv
        have h := hBudget v J.demand.z (hv ▸ hy) hz
        have hne : cell v ≠ J.demand.z := fun he => J.demand.yz (hv.symm.trans he)
        simp only [List.map_cons,placementLoadSum,List.sum_cons] at h
        have hContains : J.demand.Contains J.demand.z := Or.inr (Or.inr rfl)
        have he : J.demand.directedLoad v J.demand.z = J.demand.degree v :=
          ite_eq_left ⟨hContains,hne⟩
        rw [he] at h
        unfold PlacementDemand.degree at h
        omega
      · intro w hw
        have h := hBudget w J.demand.y (hw ▸ hz) hy
        have hne : cell w ≠ J.demand.y := fun he => J.demand.yz (he.symm.trans hw)
        simp only [List.map_cons,placementLoadSum,List.sum_cons] at h
        have hContains : J.demand.Contains J.demand.y := Or.inr (Or.inl rfl)
        have he : J.demand.directedLoad w J.demand.y = J.demand.degree w :=
          ite_eq_left ⟨hContains,hne⟩
        rw [he] at h
        unfold PlacementDemand.degree at h
        omega
      · refine ih (fun u v => state u v + J.demand.directedLoad u v)
          (fun K h => hTypes K (List.mem_cons_of_mem _ h))
          (fun K h => hSize K (List.mem_cons_of_mem _ h))
          (fun u v hu hv => ?_)
        simpa only [List.map_cons,placementLoadSum,List.sum_cons,Nat.add_assoc] using hBudget u v hu hv

#print axioms placement_load_sum_sublist
#print axioms placement_meeting_load_budget
#print axioms placement_named_load_budget
#print axioms placement_group_later_load_budget
#print axioms placement_named_star_plan

end

end DLP.PaperC
