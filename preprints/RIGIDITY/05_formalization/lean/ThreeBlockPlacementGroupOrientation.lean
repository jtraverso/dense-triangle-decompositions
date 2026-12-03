import ThreeBlockPlacementDemandCycle

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

private def placement_swap_sides (P : PlacementDemand cell) : PlacementDemand cell where
  x := P.x
  y := P.z
  z := P.y
  xy := P.xz
  xz := P.xy
  yz := P.yz.symm
  count := P.count
  first := P.first
  second := P.third
  third := P.second
  firstTotal := P.firstTotal
  secondTotal := P.thirdTotal
  thirdTotal := P.secondTotal
  firstSupport := P.firstSupport
  secondSupport := P.thirdSupport
  thirdSupport := P.secondSupport

private theorem placement_swap_sides_allows {G : Host V I} {F : Set (Multiset I)}
    {P : PlacementDemand cell} (h : P.Allows G F) : (placement_swap_sides P).Allows G F := by
  intro u v w hu hv hw
  have he : ({u,w,v} : Finset V) = {u,v,w} := by
    ext a
    simp only [mem_insert,mem_singleton]
    tauto
  exact he ▸ h u w v hu hw hv

private theorem placement_swap_sides_load (P : PlacementDemand cell) (u : V) (x : C) :
    (placement_swap_sides P).directedLoad u x = P.directedLoad u x := by
  have hContains : (placement_swap_sides P).Contains x ↔ P.Contains x := by
    simp only [PlacementDemand.Contains,placement_swap_sides]
    tauto
  have hDegree : (placement_swap_sides P).degree u = P.degree u := by
    simp only [PlacementDemand.degree,placement_swap_sides]
    omega
  simp only [PlacementDemand.directedLoad,hContains,hDegree]

set_option maxHeartbeats 1000000 in
/-- Orient a crossing type at its unique vertex on one side of the
current–later split. The other two cells are in canonical order. -/
theorem placement_orient_crossing_record [LinearOrder C] {G : Host V I} {F : Set (Multiset I)}
    (current : Finset C) (P : PlacementDemand cell) (hAllow : P.Allows G F)
    (hMeet : ∃ x ∈ current, P.Contains x)
    (hOutside : ¬ (∀ x, P.Contains x → x ∈ current)) :
    ∃ Q : PlacementDemand cell, Q.Allows G F ∧ Q.count = P.count ∧ Q.y < Q.z ∧
      (∀ x, Q.Contains x ↔ P.Contains x) ∧ (∀ u, Q.degree u = P.degree u) ∧
      (∀ u x, Q.directedLoad u x = P.directedLoad u x) ∧
      ((Q.x ∈ current ∧ Q.y ∉ current ∧ Q.z ∉ current) ∨
        (Q.x ∉ current ∧ Q.y ∈ current ∧ Q.z ∈ current)) := by
  have hMeet' : P.x ∈ current ∨ P.y ∈ current ∨ P.z ∈ current := by
    obtain ⟨x,hx,he⟩ := hMeet
    rcases he with rfl | rfl | rfl
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hOutside' : ¬ (P.x ∈ current ∧ P.y ∈ current ∧ P.z ∈ current) := by
    intro h
    apply hOutside
    intro x he
    rcases he with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  let shape (D : PlacementDemand cell) :=
    (D.x ∈ current ∧ D.y ∉ current ∧ D.z ∉ current) ∨
    (D.x ∉ current ∧ D.y ∈ current ∧ D.z ∈ current)
  have hShape : shape P ∨ shape (placement_cycle_demand P) ∨
      shape (placement_cycle_demand (placement_cycle_demand P)) := by
    simp only [shape,placement_cycle_demand]
    tauto
  have sort (D : PlacementDemand cell) (hD : D.Allows G F) (hCnt : D.count = P.count)
      (hCont : ∀ x, D.Contains x ↔ P.Contains x) (hDeg : ∀ u, D.degree u = P.degree u)
      (hLoad : ∀ u x, D.directedLoad u x = P.directedLoad u x) (hS : shape D) :
      ∃ Q : PlacementDemand cell, Q.Allows G F ∧ Q.count = P.count ∧ Q.y < Q.z ∧
        (∀ x, Q.Contains x ↔ P.Contains x) ∧ (∀ u, Q.degree u = P.degree u) ∧
        (∀ u x, Q.directedLoad u x = P.directedLoad u x) ∧ shape Q := by
    rcases lt_or_gt_of_ne D.yz with hlt | hgt
    · exact ⟨D,hD,hCnt,hlt,hCont,hDeg,hLoad,hS⟩
    · refine ⟨placement_swap_sides D,placement_swap_sides_allows hD,hCnt,hgt,?_,?_,
        fun u x => (placement_swap_sides_load D u x).trans (hLoad u x),?_⟩
      · intro x
        rw [← hCont x]
        change (D.x = x ∨ D.z = x ∨ D.y = x) ↔ (D.x = x ∨ D.y = x ∨ D.z = x)
        tauto
      · intro u
        rw [← hDeg u]
        change D.first u + D.third u + D.second u = D.first u + D.second u + D.third u
        omega
      · simp only [shape,placement_swap_sides] at hS ⊢
        tauto
  rcases hShape with h | h | h
  · exact sort P hAllow rfl (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl) h
  · refine sort (placement_cycle_demand P) (placement_cycle_demand_allows hAllow) rfl ?_ ?_
      (placement_cycle_demand_load P) h
    · intro x
      simp only [PlacementDemand.Contains,placement_cycle_demand]
      tauto
    · intro u
      simp only [PlacementDemand.degree,placement_cycle_demand]
      omega
  · refine sort _ (placement_cycle_demand_allows (placement_cycle_demand_allows hAllow))
      rfl ?_ ?_ (fun u x => (placement_cycle_demand_load _ u x).trans
        (placement_cycle_demand_load P u x)) h
    · intro x
      simp only [PlacementDemand.Contains,placement_cycle_demand]
      tauto
    · intro u
      simp only [PlacementDemand.degree,placement_cycle_demand]
      omega

#print axioms placement_orient_crossing_record

end

end DLP.PaperC
