import ThreeBlockPlacementOrdered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

/-- The numerical table bound when all earlier types have count at
most the current count. The factor two is the allowance in (9). -/
def placementCountCost {C : Type*} (degree : C → ℕ) (H q : ℕ) (a b c : C) : ℕ :=
  degree a +
    degree a*(H+2*q*degree b+degree b) + degree b*(H+2*q*degree a+degree a) +
    degree a*(H+2*q*degree c+degree c) + degree c*(H+2*q*degree a+degree a)

namespace PlacementDemand

variable {V C : Type*} [Fintype V] {cell : V → C}

theorem directedLoad_le_degree (P : PlacementDemand cell) (u : V) (v : C) :
    P.directedLoad u v ≤ P.degree u := by
  unfold directedLoad
  split <;> omega

end PlacementDemand

private theorem placement_prefix_load_bound {V C : Type*} [Fintype V] {cell : V → C}
    (done : List (PlacementDemand cell)) (u : V) (v : C) (B : ℕ)
    (h : ∀ T ∈ done, T.directedLoad u v ≤ B) :
    placementLoadSum done u v ≤ done.length * B := by
  induction done with
  | nil => simp [placementLoadSum]
  | cons t ts ih =>
      have ht := h t (List.mem_cons_self)
      have hs := ih (fun P hP => h P (List.mem_cons_of_mem _ hP))
      simpa only [placementLoadSum,List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,
        Nat.one_mul,Nat.add_comm] using Nat.add_le_add ht hs

theorem placement_plan_of_count_order {V C I : Type*} [Fintype V] {cell : V → C}
    (G : Host V I) (F : Set (Multiset I)) (cap : ℕ → C → ℕ)
    (H q : ℕ) (types : List (PlacementDemand cell))
    (hOrder : types.Pairwise (fun P T => P.count ≤ T.count)) (hLen : types.length ≤ q)
    (hMono : ∀ c, Monotone (fun p => cap p c))
    (hAllow : ∀ P ∈ types, P.Allows G F)
    (hWidth : ∀ P ∈ types, ∀ u, P.degree u ≤ cap P.count (cell u))
    (hCost : ∀ P ∈ types,
      placementCountCost (cap P.count) H q P.x P.y P.z < P.count ∧
        placementCountCost (cap P.count) H q P.y P.x P.z < P.count) :
    PlacementPlan G F (fun _ _ => H) types := by
  have main (todo done : List (PlacementDemand cell)) (he : done++todo = types) :
      PlacementPlan G F (fun u v => H + placementLoadSum done u v) todo := by
    induction todo generalizing done with
    | nil => exact .nil _
    | cons T tail ih =>
        have hT : T ∈ types := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
        have hOrd : (done++T::tail).Pairwise (fun P Q => P.count ≤ Q.count) := by rwa [he]
        have hPrefix (P : PlacementDemand cell) (hP : P ∈ done) : P.count ≤ T.count :=
          (List.pairwise_append.mp hOrd).2.2 P hP T List.mem_cons_self
        have hDone : done.length ≤ q := by
          have h := hLen
          rw [← he,List.length_append] at h
          omega
        have hBudget (u : V) (v : C) :
            H + placementLoadSum done u v ≤ H+2*q*cap T.count (cell u) := by
          have hCap (P : PlacementDemand cell) (hP : P ∈ done) :
              P.directedLoad u v ≤ cap T.count (cell u) :=
            (P.directedLoad_le_degree u v).trans
              ((hWidth P (by rw [← he]; exact List.mem_append_left _ hP) u).trans
                (hMono _ (hPrefix P hP)))
          have hLength : done.length ≤ 2*q := by omega
          exact Nat.add_le_add_left
            ((placement_prefix_load_bound done u v _ hCap).trans (Nat.mul_le_mul_right _ hLength)) _
        let B : PlacementCaps T :=
          { degree := cap T.count
            holes := fun x _ => H+2*q*cap T.count x
            first := fun u => by
              by_cases h : 0 < T.first u
              · rw [← T.firstSupport u h]
                exact (show T.first u ≤ T.degree u by unfold PlacementDemand.degree; omega).trans (hWidth T hT u)
              · rw [Nat.eq_zero_of_not_pos h]
                exact Nat.zero_le _
            second := fun u => by
              by_cases h : 0 < T.second u
              · rw [← T.secondSupport u h]
                exact (show T.second u ≤ T.degree u by unfold PlacementDemand.degree; omega).trans (hWidth T hT u)
              · rw [Nat.eq_zero_of_not_pos h]
                exact Nat.zero_le _
            third := fun u => by
              by_cases h : 0 < T.third u
              · rw [← T.thirdSupport u h]
                exact (show T.third u ≤ T.degree u by unfold PlacementDemand.degree; omega).trans (hWidth T hT u)
              · rw [Nat.eq_zero_of_not_pos h]
                exact Nat.zero_le _ }
        refine .cons (hAllow T hT) B (fun u v _ _ _ => hBudget u v) (hCost T hT).1 (hCost T hT).2 ?_
        have hRest := ih (done++[T]) (by simpa only [List.append_assoc,List.singleton_append] using he)
        have hEq : (fun u v => H + placementLoadSum (done++[T]) u v) =
            fun u v => H + placementLoadSum done u v + T.directedLoad u v := by
          funext u v
          simp only [placementLoadSum,List.map_append,List.sum_append,List.map_singleton,
            List.sum_singleton,Nat.add_assoc]
        rwa [hEq] at hRest
  simpa only [placementLoadSum,List.map_nil,List.sum_nil,Nat.add_zero] using main types [] rfl

/-- In increasing count order the numerical bounds of the table
switch yield a disjoint packing with the exact recorded degrees. -/
theorem placement_pack_by_count {V C I : Type*} [Fintype V] {cell : V → C}
    (G : Host V I) (F : Set (Multiset I)) (cap : ℕ → C → ℕ)
    (H q : ℕ) (types : List (PlacementDemand cell)) (used : Finset (Sym2 V))
    (hUsed : ∀ u v, placementDirectedDegree cell used u v ≤ H)
    (hOrder : types.Pairwise (fun P T => P.count ≤ T.count)) (hLen : types.length ≤ q)
    (hMono : ∀ c, Monotone (fun p => cap p c))
    (hAllow : ∀ P ∈ types, P.Allows G F)
    (hWidth : ∀ P ∈ types, ∀ u, P.degree u ≤ cap P.count (cell u))
    (hCost : ∀ P ∈ types,
      placementCountCost (cap P.count) H q P.x P.y P.z < P.count ∧
        placementCountCost (cap P.count) H q P.y P.x P.z < P.count) :
    ∃ pieces : List (Finset (Finset V)),
      List.Forall₂ (fun P D => P.Realizes G F D) types pieces ∧
      pieces.Pairwise (fun D E => Disjoint (D.biUnion triEdges) (E.biUnion triEdges)) ∧
      (∀ D ∈ pieces, Disjoint (D.biUnion triEdges) used) ∧
      ∀ u v, placementDirectedDegree cell (used ∪ placementEdgeUnion pieces) u v ≤
        H + placementLoadSum types u v :=
  placement_pack_ordered G F (placement_plan_of_count_order G F cap H q types hOrder hLen hMono
    hAllow hWidth hCost) used hUsed

#print axioms placement_plan_of_count_order
#print axioms placement_pack_by_count

end DLP.PaperC
