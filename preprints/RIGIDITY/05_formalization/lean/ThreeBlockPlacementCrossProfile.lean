import ThreeBlockPlacementCrossCapacity
import ThreeBlockPlacementFibrePairs
import ThreeBlockPlacementPairRecords

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] {cell : V → C}

/-- The fixed rows bound the degree lost on a current–later pair
in either direction. The numerator depends on the current cell
in both directions, whereas the denominator is the root's cell. -/
theorem placement_assigned_cross_profile
    (current : Finset C) (jobs : List (PlacementAssignedJob cell))
    (x y : C) (hx : x ∈ current) (hy : y ∉ current) (u : V) (z : C)
    (hEnds : (cell u = x ∧ z = y) ∨ (cell u = y ∧ z = x))
    {W : ℝ} (hW : 0 ≤ W)
    (hRows : ∀ j ∈ jobs, PlacementFixedRows j.1 ∅ j.2)
    (hRoles : ∀ j ∈ jobs, j.1.x ∉ current ∧ j.1.y ∈ current ∧ j.1.z ∈ current)
    (hSep : jobs.Pairwise (fun a b => Disjoint (placementAssignedEdges a) (placementAssignedEdges b)))
    (hWidth : ∀ j ∈ jobs, j.1.Contains (cell u) →
      (j.1.degree u : ℝ) ≤ (j.1.count : ℝ)/Fintype.card (ReserveFibre cell (cell u))+W) :
    let M := ((univ : Finset V).filter (fun v => cell v ∈ current)).card
    (placementLoadSum (jobs.map Prod.fst) u z : ℝ) ≤
      (Fintype.card (ReserveFibre cell x) : ℝ)*M/Fintype.card (ReserveFibre cell (cell u))+
        (jobs.length : ℝ)*W := by
  intro M
  let relevant (j : PlacementAssignedJob cell) := decide (j.1.x = y ∧ (j.1.y = x ∨ j.1.z = x))
  let chosen := jobs.filter relevant
  let size := (Fintype.card (ReserveFibre cell (cell u)) : ℝ)
  have hSize : 0 < size := by
    have : Nonempty (ReserveFibre cell (cell u)) := ⟨⟨u,rfl⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hClass (j : PlacementAssignedJob cell) (hj : j ∈ jobs) :
      relevant j = true ↔ j.1.Contains x ∧ j.1.Contains y := by
    obtain ⟨h₁,h₂,h₃⟩ := hRoles j hj
    have hx₁ : j.1.x ≠ x := fun h => h₁ (h.symm ▸ hx)
    have hy₂ : j.1.y ≠ y := fun h => hy (h ▸ h₂)
    have hy₃ : j.1.z ≠ y := fun h => hy (h ▸ h₃)
    simp only [relevant,decide_eq_true_eq,PlacementDemand.Contains,hx₁,hy₂,hy₃,
      false_or,or_false]
    exact and_comm
  have hDegree (j : PlacementAssignedJob cell) (hj : j ∈ jobs) :
      j.1.directedLoad u z = if relevant j then j.1.degree u else 0 := by
    have he : x ≠ y := fun h => hy (h ▸ hx)
    rcases hEnds with ⟨hu,hz⟩ | ⟨hu,hz⟩
    all_goals
      by_cases hr : relevant j = true
      · obtain ⟨hX,hY⟩ := (hClass j hj).mp hr
        simp [PlacementDemand.directedLoad,hr,hu,hz,hX,hY,he,he.symm]
      · have hn : ¬ (j.1.Contains x ∧ j.1.Contains y) := fun h => hr ((hClass j hj).mpr h)
        by_cases hz' : j.1.Contains z
        · have hu' : ¬ j.1.Contains (cell u) := by
            intro h
            apply hn
            simp only [hu,hz] at h hz'
            exact ⟨by assumption,by assumption⟩
          simp [PlacementDemand.directedLoad,hr,j.1.degree_eq_zero_outside u hu']
        · simp [PlacementDemand.directedLoad,hr,hz']
  have hSum (js : List (PlacementAssignedJob cell)) (hJs : ∀ j ∈ js, j ∈ jobs) :
      (placementLoadSum (js.map Prod.fst) u z : ℝ) ≤
        (((js.filter relevant).map (fun j => j.1.count)).sum : ℝ)/size+
          (js.length : ℝ)*W := by
    induction js with
    | nil => simp [placementLoadSum]
    | cons j js ih =>
      have hj := hJs j List.mem_cons_self
      have hTail := ih (fun k hk => hJs k (List.mem_cons_of_mem _ hk))
      rw [List.map_cons,placementLoadSum,List.map_cons,List.sum_cons,Nat.cast_add,hDegree j hj]
      change _ + (placementLoadSum (js.map Prod.fst) u z : ℝ) ≤ _
      by_cases h : relevant j = true
      · obtain ⟨hx',hy'⟩ := (hClass j hj).mp h
        have hCell : j.1.Contains (cell u) := hEnds.elim
          (fun h => h.1.symm ▸ hx') (fun h => h.1.symm ▸ hy')
        have hd := hWidth j hj hCell
        change (j.1.degree u : ℝ) ≤ (j.1.count : ℝ)/size+W at hd
        simp only [h,ite_true,List.filter_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
          Nat.cast_one,add_div]
        linarith only [hTail,hd]
      · simp [h]
        linarith only [hTail,hW]
  have hCount := placement_assigned_count_at_cell current x chosen
    (fun j hj => hRows j (List.mem_filter.mp hj).1)
    (fun j hj => by
      obtain ⟨ha,hb⟩ := List.mem_filter.mp hj
      obtain ⟨_,hc,hd⟩ := hRoles j ha
      exact ⟨hc,hd,(of_decide_eq_true hb).2⟩)
    (hSep.sublist List.filter_sublist)
  have he : ((univ : Finset V).filter (fun v => cell v = x)).card =
      Fintype.card (ReserveFibre cell x) := by
    rw [Fintype.card_subtype]
  rw [he] at hCount
  have hCount' : ((chosen.map (fun j => j.1.count)).sum : ℝ) ≤
      (Fintype.card (ReserveFibre cell x) : ℝ)*M := by
    have hc : (↑((chosen.map (fun j => j.1.count)).sum : ℕ) : ℝ) ≤
        ((Fintype.card (ReserveFibre cell x)*M : ℕ) : ℝ) := Nat.cast_le.mpr hCount
    simpa only [Nat.cast_mul,Nat.cast_list_sum,List.map_map,Function.comp_def] using hc
  exact (hSum jobs (fun _ h => h)).trans
    (add_le_add (div_le_div_of_nonneg_right hCount' hSize.le) le_rfl)

#print axioms placement_assigned_cross_profile

end

end DLP.PaperC
