import ThreeBlockPlacementFixedOrdered
import ThreeBlockPlacementCrossBudget
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace DLP.PaperC

open Finset TypedTriangle

noncomputable section

/-- The high two-current placement uses its numerical cutoff only on
the moving column. In particular, holes on the fixed pair can have a
different initial bound. -/
theorem placement_assigned_plan_of_count_order {V C I : Type*} [Fintype V] {cell : V → C}
    (current : Finset C) (G : Host V I) (F : Set (Multiset I))
    (jobs : List (PlacementAssignedJob cell)) (base : C → C → ℕ) (H q : ℕ)
    (cap : ℕ → C → ℕ) (hMono : ∀ x, Monotone (fun p => cap p x))
    (hOrder : jobs.Pairwise (fun a b => a.1.count ≤ b.1.count)) (hLen : jobs.length ≤ q)
    (hTypes : ∀ j ∈ jobs, j.1.Allows G F ∧ PlacementFixedRows j.1 ∅ j.2 ∧
      j.1.x ∉ current ∧ j.1.y ∈ current ∧ j.1.z ∈ current)
    (hWidth : ∀ j ∈ jobs, ∀ u, j.1.degree u ≤ cap j.1.count (cell u))
    (hBase : ∀ j ∈ jobs, base j.1.x j.1.y ≤ H ∧ base j.1.y j.1.x ≤ H ∧
      base j.1.x j.1.z ≤ H ∧ base j.1.z j.1.x ≤ H)
    (hCost : ∀ j ∈ jobs, placementCountCost (cap j.1.count) H q j.1.x j.1.y j.1.z < j.1.count) :
    PlacementAssignedPlan current G F (fun u v => base (cell u) v) jobs := by
  have main (todo done : List (PlacementAssignedJob cell)) (he : done ++ todo = jobs) :
      PlacementAssignedPlan current G F
        (fun u v => base (cell u) v + placementLoadSum (done.map Prod.fst) u v) todo := by
    induction todo generalizing done with
    | nil => exact .nil _
    | cons j js ih =>
        have hj : j ∈ jobs := he ▸ List.mem_append_right done List.mem_cons_self
        have hAll : (done ++ j :: js).Pairwise (fun a b => a.1.count ≤ b.1.count) :=
          he.symm ▸ hOrder
        have hCount (k : PlacementAssignedJob cell) (hk : k ∈ done) : k.1.count ≤ j.1.count :=
          (List.pairwise_append.mp hAll).2.2 k hk j List.mem_cons_self
        have hLength : done.length ≤ 2*q := by
          have h := hLen
          rw [← he,List.length_append] at h
          omega
        have hUsed (u : V) (v : C) :
            placementLoadSum (done.map Prod.fst) u v ≤ 2*q*cap j.1.count (cell u) := by
          unfold placementLoadSum
          rw [List.map_map]
          have h := List.sum_le_length_nsmul (l := done.map (fun k => k.1.directedLoad u v))
            (cap j.1.count (cell u)) (fun s hs => by
              obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
              exact (k.1.directedLoad_le_degree u v).trans
                ((hWidth k (he ▸ List.mem_append_left _ hk) u).trans (hMono _ (hCount k hk))))
          exact (show _ ≤ done.length*cap j.1.count (cell u) by
            simpa only [List.length_map,nsmul_eq_mul,Nat.cast_id,Function.comp_def] using h).trans
              (Nat.mul_le_mul_right _ hLength)
        let bounds : PlacementCaps j.1 :=
          { degree := cap j.1.count
            holes := fun x y => base x y + 2*q*cap j.1.count x
            first := fun u => by
              by_cases h : 0 < j.1.first u
              · rw [← j.1.firstSupport u h]
                exact (show j.1.first u ≤ j.1.degree u by unfold PlacementDemand.degree; omega).trans (hWidth j hj u)
              · rw [Nat.eq_zero_of_not_pos h]
                exact Nat.zero_le _
            second := fun u => by
              by_cases h : 0 < j.1.second u
              · rw [← j.1.secondSupport u h]
                exact (show j.1.second u ≤ j.1.degree u by unfold PlacementDemand.degree; omega).trans (hWidth j hj u)
              · rw [Nat.eq_zero_of_not_pos h]
                exact Nat.zero_le _
            third := fun u => by
              by_cases h : 0 < j.1.third u
              · rw [← j.1.thirdSupport u h]
                exact (show j.1.third u ≤ j.1.degree u by unfold PlacementDemand.degree; omega).trans (hWidth j hj u)
              · rw [Nat.eq_zero_of_not_pos h]
                exact Nat.zero_le _ }
        obtain ⟨hXY,hYX,hXZ,hZX⟩ := hBase j hj
        have hSwap : bounds.swapCost j.1.x j.1.y j.1.z ≤
            placementCountCost (cap j.1.count) H q j.1.x j.1.y j.1.z := by
          dsimp only [PlacementCaps.swapCost,placementCountCost,bounds]
          gcongr
        obtain ⟨hAllow,hRows,hX,hY,hZ⟩ := hTypes j hj
        refine .cons hAllow hRows hX hY hZ bounds
          (fun u v _ _ _ => Nat.add_le_add_left (hUsed u v) _) (hSwap.trans_lt (hCost j hj)) ?_
        have hRest := ih (done ++ [j]) (by simpa only [List.append_assoc,List.singleton_append] using he)
        have hEq : (fun u v => base (cell u) v + placementLoadSum ((done ++ [j]).map Prod.fst) u v) =
              (fun u v => base (cell u) v + placementLoadSum (done.map Prod.fst) u v + j.1.directedLoad u v) := by
          funext u v
          simp only [placementLoadSum,List.map_append,List.sum_append,List.map_singleton,
            List.sum_singleton,Nat.add_assoc]
        rwa [hEq] at hRest
  simpa only [placementLoadSum,List.map_nil,List.sum_nil,Nat.add_zero] using main jobs [] rfl

/-- Instantiate the fixed-pair order from the high two-current
cutoff and the separation of the later cell. -/
theorem placement_assigned_plan_of_scale {V C I : Type*} [Fintype V] {cell : V → C}
    (current : Finset C) (G : Host V I) (F : Set (Multiset I))
    (jobs : List (PlacementAssignedJob cell)) (base : C → C → ℕ) (size : C → ℝ)
    (E F₀ q W B : ℕ) {m₀ M ε : ℝ}
    (hB : 1 ≤ B) (hm₀ : 0 < m₀) (hSize : ∀ x, m₀ ≤ size x)
    (hEarly : (E : ℝ) ≤ ε*m₀)
    (hBudget : placementTwoCurrentBudget m₀ W F₀ q B ε < 1)
    (hOrder : jobs.Pairwise (fun a b => a.1.count ≤ b.1.count)) (hLen : jobs.length ≤ q)
    (hTypes : ∀ j ∈ jobs, j.1.Allows G F ∧ PlacementFixedRows j.1 ∅ j.2 ∧
      j.1.x ∉ current ∧ j.1.y ∈ current ∧ j.1.z ∈ current)
    (hWidth : ∀ j ∈ jobs, ∀ u, (j.1.degree u : ℝ) ≤ (j.1.count : ℝ)/size (cell u)+W)
    (hBase : let H := E+F₀+q*(B*(E+F₀+W+1)+W)
      ∀ j ∈ jobs, base j.1.x j.1.y ≤ H ∧ base j.1.y j.1.x ≤ H ∧
        base j.1.x j.1.z ≤ H ∧ base j.1.z j.1.x ≤ H)
    (hLater : ∀ j ∈ jobs, M ≤ ε*size j.1.x)
    (hTotal : ∀ j ∈ jobs, (j.1.count : ℝ) ≤ size j.1.y*M ∧
      (j.1.count : ℝ) ≤ size j.1.z*M)
    (hHigh : ∀ j ∈ jobs, (B : ℝ)*(E+F₀+W+1)*m₀ ≤ (j.1.count : ℝ)) :
    PlacementAssignedPlan current G F (fun u v => base (cell u) v) jobs := by
  let H := E+F₀+q*(B*(E+F₀+W+1)+W)
  have hH : (H : ℝ) = (E : ℝ)+F₀+q*((B : ℝ)*(E+F₀+W+1)+W) := by
    simp only [H,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hBp : (0 : ℝ) < B := zero_lt_one.trans_le hB'
  have hPos x : 0 < size x := hm₀.trans_le (hSize x)
  refine placement_assigned_plan_of_count_order current G F jobs base H q
    (placementProfileCap size W) ?_ hOrder hLen hTypes ?_ hBase ?_
  · intro x p p' hp
    exact Nat.floor_mono (add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) (hPos x).le) le_rfl)
  · intro j hj u
    exact Nat.le_floor (hWidth j hj u)
  · intro j hj
    have hj' : (0 : ℝ) < j.1.count :=
      (show 0 < (B : ℝ)*(E+F₀+W+1)*m₀ by positivity).trans_le (hHigh j hj)
    have hRel := placement_two_current_relative_bound hm₀ (hSize j.1.x) (hSize j.1.y)
      (hSize j.1.z) (Nat.cast_nonneg W) (Nat.cast_nonneg E) (Nat.cast_nonneg F₀)
      (Nat.cast_nonneg q) hB' hEarly (hLater j hj) (hTotal j hj).1 (hTotal j hj).2 (hHigh j hj)
    dsimp only at hRel
    apply placement_count_cost_of_relative size W j.1.count H q j.1.x j.1.y j.1.z
      (by exact_mod_cast hj') (Nat.cast_nonneg W) (hPos _) (hPos _) (hPos _)
    rw [hH]
    exact hRel.trans_lt hBudget

#print axioms placement_assigned_plan_of_count_order
#print axioms placement_assigned_plan_of_scale

end

end DLP.PaperC
