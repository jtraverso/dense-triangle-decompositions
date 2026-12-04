module

public import PhysicalLeePairs

@[expose] public section


namespace DLP.PaperC

open Finset DLP.Structural
open scoped Classical

variable {V : Type} [Fintype V]

private theorem leeMissingMean_row_le (C : Complex V) (c : V → Fin 4)
    (i : Fin 4) (D : ℕ) (hi : 0 < Fintype.card {v : V // c v = i})
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D) :
    (∑ k, leeMissingMean C c i k) ≤ (D : ℚ) := by
  unfold leeMissingMean
  rw [← sum_div, sum_comm]
  have hp : (0 : ℚ) < Fintype.card {v : V // c v = i} := by exact_mod_cast hi
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ _u : {v : V // c v = i}, (D : ℚ) := by
      apply sum_le_sum
      intro u _
      have hu := hD u.val
      rw [← sum_leeMissingCount C c u.val] at hu
      exact_mod_cast hu
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 400000 in
/-- The total physical defect, with each present edge counted once,
is at most three times the squared maximum class size times the slack. -/
theorem physical_lee_defect_sum_le [LinearOrder V] (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, SlackTransfer.LeeFamily.color (c w)) ≠ 0)
    (D M cmax : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card {v : V // c v = i})
    (hmax : ∀ i, Fintype.card {v : V // c v = i} ≤ cmax)
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) :
    (∑ u : V, ∑ v : V, if u < v ∧ C.graph.Adj u v then leeEdgeDefect C c M u v else 0) ≤
      3 * (cmax : ℚ) ^ 2 * (2 * (D : ℚ) + 4 * (M : ℚ) - (Fintype.card V : ℚ)) := by
  let a (i : Fin 4) : ℚ := Fintype.card {v : V // c v = i}
  let h (u v : V) : ℚ := if C.graph.Adj u v then leeEdgeDefect C c M u v else 0
  let z (i j : Fin 4) := ∑ u : {v : V // c v = i}, ∑ v : {w : V // c w = j}, h u.val v.val
  have ha : ∑ i, a i = (Fintype.card V : ℚ) := by
    simpa [a, nsmul_eq_mul] using Fintype.sum_fiberwise c (fun _ => (1 : ℚ))
  have ha_pos (i : Fin 4) : 0 < a i := by
    change 0 < (Fintype.card {v : V // c v = i} : ℚ)
    exact_mod_cast (show 0 < Fintype.card {v : V // c v = i} from (by omega : 0 < 4 * D + 1).trans (hclass i))
  have hclasses (i : Fin 4) : 0 ≤ a i ∧ a i ≤ (cmax : ℚ) := by
    refine ⟨(ha_pos i).le, ?_⟩
    change (Fintype.card {v : V // c v = i} : ℚ) ≤ cmax
    exact_mod_cast hmax i
  have hrows (i : Fin 4) : (∑ k, leeMissingMean C c i k) ≤ (D : ℚ) :=
    leeMissingMean_row_le C c i D (by have := hclass i; omega) hD
  have hinst : (fun a b : V => LinearOrder.toDecidableEq a b) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have hM' (u v : V) (huv : C.graph.Adj u v) :
      (@Complex.missing V _ (fun a b => Classical.propDecidable (a = b)) C u v).card ≤ M :=
    hinst ▸ hM u v huv
  have hpairs (i j : Fin 4) :
      2 * z i j ≤ 3 * a i * a j * leePairDeficit (leeMissingMean C c) a M i j :=
    physical_lee_pair_defect_bound C c hface D M hclass hD hM' i j
  have hdef (i j : Fin 4) : 0 ≤ leePairDeficit (leeMissingMean C c) a M i j := by
    have hz : 0 ≤ z i j := by
      apply sum_nonneg
      intro u _
      apply sum_nonneg
      intro v _
      by_cases huv : C.graph.Adj u.val v.val
      · unfold h
        rw [ite_eq_left huv]
        exact leeEdgeDefect_nonneg C c hface u.val v.val M (hM' _ _ huv)
      · simp [h, huv]
    have hmul : 0 ≤ (3 * a i * a j) * leePairDeficit (leeMissingMean C c) a M i j :=
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hz).trans (hpairs i j)
    have hpos : 0 < 3 * a i * a j := mul_pos (mul_pos (by norm_num) (ha_pos i)) (ha_pos j)
    exact nonneg_of_mul_nonneg_right hmul hpos
  have hpart : (∑ u, ∑ v, h u v) = ∑ i, ∑ j, z i j := by
    calc
      _ = ∑ i, ∑ u : {v : V // c v = i}, ∑ v, h u.val v :=
        (Fintype.sum_fiberwise c (fun u => ∑ v, h u v)).symm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        calc
          _ = ∑ u : {v : V // c v = i}, ∑ j, ∑ v : {w : V // c w = j}, h u.val v.val :=
            sum_congr rfl (fun u _ => (Fintype.sum_fiberwise c (h u.val)).symm)
          _ = _ := sum_comm
  have hsym (u v : V) : h u v = h v u := by
    by_cases huv : C.graph.Adj u v
    · simp only [h, ite_eq_left huv, ite_eq_left huv.symm]
      unfold leeEdgeDefect
      rw [leeCompletion_symm (c v) (c u)]
      ring
    · have hvu : ¬C.graph.Adj v u := fun hvu => huv hvu.symm
      simp [h, huv, hvu]
  have hdiag (u : V) : h u u = 0 := by simp [h]
  have hsingle : (∑ u : V, ∑ v : V, if u < v then h u v else 0) =
      ∑ u : V, ∑ v : V, if u < v ∧ C.graph.Adj u v then leeEdgeDefect C c M u v else 0 := by
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases huv : u < v <;> simp [h, huv]
  have hb := ordered_lee_defect_le_slack (leeMissingMean C c) z a
    (Fintype.card V) D M cmax ha hclasses hrows hdef hpairs
  rw [← hpart, ordered_defect_eq_twice_unordered h hsym hdiag, hsingle] at hb
  have hscale : 6 * (cmax : ℚ) ^ 2 * (2 * (D : ℚ) + 4 * (M : ℚ) - (Fintype.card V : ℚ)) =
      2 * (3 * (cmax : ℚ) ^ 2 * (2 * (D : ℚ) + 4 * (M : ℚ) - (Fintype.card V : ℚ))) := by ring
  rw [hscale] at hb
  linarith only [hb]

#print axioms physical_lee_defect_sum_le

end DLP.PaperC
