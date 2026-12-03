import ThreeBlockPlacementStarOrdered
import ThreeBlockPlacementHallBudget
import ThreeBlockPlacementCountOrder
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace DLP.PaperC

open Finset TypedTriangle

noncomputable section

/-- From the scale separation and the exact star records, obtain the
Hall caps for the entire one-current phase in increasing count order. -/
theorem placement_star_plan_of_scale {V C I : Type*} [Fintype V] {cell : V → C}
    (current : Finset C) (G : Host V I) (F : Set (Multiset I))
    (jobs : List (PlacementStarJob cell)) (initial : V → C → ℕ) (size : C → ℝ)
    (q : ℕ) {H W ε R : ℝ}
    (hq : 1 ≤ q) (hH : 0 ≤ H) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hSmall : 2*(q : ℝ)*ε ≤ 1/8)
    (hCut : 4*(4*(q : ℝ)+3)*(H+W+1) ≤ R)
    (hSize : ∀ x, 0 < size x)
    (hOrder : jobs.Pairwise (fun a b => a.demand.count ≤ b.demand.count))
    (hLen : jobs.length ≤ q)
    (hTypes : ∀ j ∈ jobs, j.demand.Allows G F ∧ j.demand.x ∈ current ∧
      j.demand.y ∉ current ∧ j.demand.z ∉ current)
    (hWidth : ∀ j ∈ jobs, ∀ u, (j.demand.degree u : ℝ) ≤
      (j.demand.count : ℝ)/size (cell u)+W)
    (hRoot : ∀ j ∈ jobs, ∀ u ∈ j.lists.roots,
      (j.demand.count : ℝ)/size j.demand.x-W ≤ (j.demand.first u : ℝ))
    (hHigh : ∀ j ∈ jobs, R ≤ (j.demand.count : ℝ)/size j.demand.x)
    (hSep : ∀ j ∈ jobs, size j.demand.x ≤ ε*size j.demand.y ∧
      size j.demand.x ≤ ε*size j.demand.z)
    (hOld : ∀ j ∈ jobs, ∀ u,
      (cell u = j.demand.y → (initial u j.demand.z : ℝ) ≤ H+q*(ε*R+W)) ∧
      (cell u = j.demand.z → (initial u j.demand.y : ℝ) ≤ H+q*(ε*R+W))) :
    PlacementStarPlan current G F initial jobs := by
  have main (todo done : List (PlacementStarJob cell)) (he : done ++ todo = jobs) :
      PlacementStarPlan current G F
        (fun u v => initial u v + placementLoadSum (done.map PlacementStarJob.demand) u v) todo := by
    induction todo generalizing done with
    | nil => exact .nil _
    | cons j js ih =>
        have hf : j ∈ jobs := he ▸ List.mem_append_right done List.mem_cons_self
        have hAll : (done ++ j :: js).Pairwise (fun a b => a.demand.count ≤ b.demand.count) :=
          he.symm ▸ hOrder
        have hCount (k : PlacementStarJob cell) (hk : k ∈ done) :
            k.demand.count ≤ j.demand.count :=
          (List.pairwise_append.mp hAll).2.2 k hk j List.mem_cons_self
        have hLength : done.length+1 ≤ q := by
          have h := hLen
          rw [← he,List.length_append,List.length_cons] at h
          omega
        let P : ℝ := (j.demand.count : ℝ)/size j.demand.x
        let b : ℕ := ⌊ε*P+W⌋₊
        let D : ℝ := H+q*ε*(R+P)+2*q*W
        let d : ℕ := ⌊D⌋₊
        have hCap := placement_high_star_integer_cap hH (by exact_mod_cast hq)
          hW hε hSmall hCut (hHigh j hf)
        have hTaken (u : V) (v : C) (hGap : size j.demand.x ≤ ε*size (cell u))
            (hEarly : (initial u v : ℝ) ≤ H+q*(ε*R+W)) :
            initial u v + placementLoadSum (done.map PlacementStarJob.demand) u v + j.demand.degree u ≤ d := by
          have hP : 0 ≤ P := div_nonneg (Nat.cast_nonneg _) (hSize _).le
          have hScale : (j.demand.count : ℝ)/size (cell u) ≤ ε*P := by
            apply (div_le_iff₀ (hSize _)).2
            calc
              _ = P*size j.demand.x := (div_mul_cancel₀ _ (hSize _).ne').symm
              _ ≤ P*(ε*size (cell u)) := mul_le_mul_of_nonneg_left hGap hP
              _ = _ := by ring
          have hEntry (k : PlacementStarJob cell) (hk : k ∈ jobs)
              (hK : k.demand.count ≤ j.demand.count) : k.demand.degree u ≤ b := by
            apply Nat.le_floor
            have hScaleK : (k.demand.count : ℝ)/size (cell u) ≤ ε*P :=
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (hSize _).le).trans hScale
            exact (hWidth k hk u).trans (add_le_add hScaleK le_rfl)
          have hPrefix : placementLoadSum (done.map PlacementStarJob.demand) u v ≤ done.length*b := by
            unfold placementLoadSum
            rw [List.map_map]
            simpa only [List.length_map,nsmul_eq_mul,Nat.cast_id,Function.comp_def] using
              (List.sum_le_length_nsmul (l := done.map
                (fun k => k.demand.directedLoad u v)) b (fun s hs => by
                  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
                  exact (k.demand.directedLoad_le_degree u v).trans
                    (hEntry k (he ▸ List.mem_append_left _ hk) (hCount k hk))))
          have hSum : placementLoadSum (done.map PlacementStarJob.demand) u v+j.demand.degree u ≤ q*b :=
            (Nat.add_le_add hPrefix (hEntry j hf le_rfl)).trans
              (by simpa only [Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul_right b hLength)
          have hb : (b : ℝ) ≤ ε*P+W := Nat.floor_le (add_nonneg (mul_nonneg hε hP) hW)
          have hRecord := (show (placementLoadSum (done.map PlacementStarJob.demand) u v : ℝ) +
              (j.demand.degree u : ℝ) ≤ q*b by exact_mod_cast hSum).trans
            (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg q))
          apply hCap.1
          push_cast
          nlinarith only [hEarly,hRecord]
        obtain ⟨hAllow,hX,hY,hZ⟩ := hTypes j hf
        refine .cons hAllow hX hY hZ d (fun u hu => hCap.2 _ (hRoot j hf u hu)) ?_ ?_ ?_
        · intro v hv
          exact (Nat.add_le_add_left (show j.demand.second v ≤ j.demand.degree v by
            unfold PlacementDemand.degree
            omega) _).trans (hTaken v _ (by rw [hv]; exact (hSep j hf).1) ((hOld j hf v).1 hv))
        · intro w hw
          exact (Nat.add_le_add_left (show j.demand.third w ≤ j.demand.degree w by
            unfold PlacementDemand.degree
            omega) _).trans (hTaken w _ (by rw [hw]; exact (hSep j hf).2) ((hOld j hf w).2 hw))
        · have hRest := ih (done ++ [j]) (by simpa only [List.append_assoc,List.singleton_append] using he)
          have hEq : (fun u v => initial u v +
              placementLoadSum ((done ++ [j]).map PlacementStarJob.demand) u v) =
              (fun u v => initial u v + placementLoadSum (done.map PlacementStarJob.demand) u v +
                j.demand.directedLoad u v) := by
            funext u v
            simp only [placementLoadSum,List.map_append,List.sum_append,List.map_singleton,
              List.sum_singleton,Nat.add_assoc]
          rwa [hEq] at hRest
  simpa only [placementLoadSum,List.map_nil,List.sum_nil,Nat.add_zero] using main jobs [] rfl

#print axioms placement_star_plan_of_scale

end

end DLP.PaperC
