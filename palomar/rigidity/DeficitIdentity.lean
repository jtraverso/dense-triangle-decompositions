module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace DLP.PaperC

/-- The four row deficits and four completion-column deficits account for
exactly twice the slack in the mixed Lee boundary inequality. -/
theorem mixed_deficit_sum
    (x : Fin 4 → Fin 4 → ℚ) (c : Fin 4 → ℚ) (n D M : ℚ)
    (hc : ∑ k, c k = n) :
    (∑ i, (D - ∑ k, x i k)) +
        (∑ k, ((∑ i, x i k) - 2 * (c k - M))) = 2 * (2 * D + 4 * M - n) := by
  have hD : (∑ _i : Fin 4, D) = 4 * D := by simp [nsmul_eq_mul]
  have hM : (∑ _k : Fin 4, M) = 4 * M := by simp [nsmul_eq_mul]
  have htranspose : (∑ i, ∑ k, x i k) = ∑ k, ∑ i, x i k := Finset.sum_comm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hD, hM, hc, htranspose]
  ring

theorem mixed_boundary_of_mean_budgets
    (x : Fin 4 → Fin 4 → ℚ) (c : Fin 4 → ℚ) (n D M : ℚ)
    (hc : ∑ k, c k = n)
    (hrow : ∀ i, (∑ k, x i k) ≤ D)
    (hcolumn : ∀ k, 2 * (c k - M) ≤ ∑ i, x i k) :
    n ≤ 2 * D + 4 * M := by
  have hrows : 0 ≤ ∑ i, (D - ∑ k, x i k) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hrow i)
  have hcolumns : 0 ≤ ∑ k, ((∑ i, x i k) - 2 * (c k - M)) :=
    Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hcolumn k)
  linarith [mixed_deficit_sum x c n D M hc]

/-- In the recognition region the class bounds give a linear margin
above the size required for the Lee couplings near the mixed boundary. -/
theorem mixed_recognition_class_margin
    (n D M c : ℚ) (hregion : 3 * M + 6 * D < n)
    (hclass : n + 1 ≤ c + 3 * M + 2 * D) :
    (n - 3 * (2 * D + 4 * M - n)) / 9 + 1 < c - 2 * D := by
  linarith

/-- In a diagonal color class each present unordered edge is counted twice
when transportation uses the two endpoint slots. -/
theorem ordered_defect_eq_twice_unordered
    {V : Type*} [Fintype V] [LinearOrder V] (h : V → V → ℚ)
    (hsymm : ∀ u v, h u v = h v u) (hdiag : ∀ u, h u u = 0) :
    (∑ u, ∑ v, h u v) = 2 * ∑ u, ∑ v, if u < v then h u v else 0 := by
  let forward (u v : V) : ℚ := if u < v then h u v else 0
  have hsplit (u v : V) : h u v = forward u v + forward v u := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · simp [forward, huv, not_lt_of_gt huv]
    · simp [forward, hdiag]
    · simp [forward, hvu, not_lt_of_gt hvu, hsymm u v]
  calc
    (∑ u, ∑ v, h u v) = (∑ u, ∑ v, forward u v) + ∑ u, ∑ v, forward v u := by
      simp_rw [hsplit, Finset.sum_add_distrib]
    _ = 2 * ∑ u, ∑ v, forward u v := by
      rw [Finset.sum_comm (f := fun u v => forward v u)]
      ring

/-- Closed missing neighborhoods give the pointwise decomposition of a
completion deficit into overlap, extra forbidden faces, and unused budget. -/
theorem completion_defect_identity
    {V : Type*} [DecidableEq V] (color left right : Finset V)
    (forbidden extra budget : ℕ)
    (hleft : left ⊆ color) (hright : right ⊆ color)
    (hcount : forbidden = (color \ (left ∪ right)).card + extra)
    (hbudget : forbidden ≤ budget) :
    left.card + right.card + budget =
      color.card + (left ∩ right).card + extra + (budget - forbidden) := by
  have hunion := Finset.card_union_add_card_inter left right
  have hcommon := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hleft hright)
  omega

#print axioms mixed_deficit_sum
#print axioms mixed_boundary_of_mean_budgets
#print axioms mixed_recognition_class_margin
#print axioms ordered_defect_eq_twice_unordered
#print axioms completion_defect_identity

end DLP.PaperC
