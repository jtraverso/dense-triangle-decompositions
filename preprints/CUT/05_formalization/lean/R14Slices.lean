module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace DLP.Round14

open Finset

/-- Double counting over ordered witness–partner pairs. A robust column can
contribute at most `X.card`; all other columns contribute at most `cutoff`. -/
theorem robust_slice_double_count {X Z : Finset α} (r : α → α → Prop) [DecidableRel r]
    (rowMin cutoff : ℝ) (hcut : 0 ≤ cutoff)
    (hrows : ∀ x ∈ X, rowMin ≤ ((Z.filter (r x)).card : ℝ)) :
    rowMin * X.card ≤
      ((Z.filter (fun z => cutoff ≤ ((X.filter fun x => r x z).card : ℝ))).card : ℝ) * X.card +
        Z.card * cutoff := by
  classical
  let count (z : α) : ℝ := (X.filter fun x => r x z).card
  let good := Z.filter (fun z => cutoff ≤ count z)
  let bad := Z.filter (fun z => ¬ cutoff ≤ count z)
  change rowMin * X.card ≤ (good.card : ℝ) * X.card + Z.card * cutoff
  calc
    rowMin * X.card = ∑ _x ∈ X, rowMin := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ X, ((Z.filter (r x)).card : ℝ) := sum_le_sum hrows
    _ = ∑ z ∈ Z, count z := by
      simp only [count, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [sum_comm]
    _ = (∑ z ∈ good, count z) + ∑ z ∈ bad, count z := by
      exact (sum_filter_add_sum_filter_not Z (fun z => cutoff ≤ count z) count).symm
    _ ≤ (good.card : ℝ) * X.card + bad.card * cutoff := by
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const]
      apply add_le_add
      · apply sum_le_sum
        intro z _
        dsimp [count]
        exact_mod_cast card_filter_le X (fun x => r x z)
      · exact sum_le_sum (fun z hz => le_of_lt (lt_of_not_ge (mem_filter.mp hz).2))
    _ ≤ (good.card : ℝ) * X.card + Z.card * cutoff := by
      have hb : (bad.card : ℝ) ≤ Z.card := by exact_mod_cast card_filter_le Z (fun z => ¬ cutoff ≤ count z)
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hb hcut)

/-- The loss bound used in the robust partner calculation of R14 §2. -/
theorem robust_slice_card {X Z : Finset α} (r : α → α → Prop) [DecidableRel r]
    {n γ : ℝ} (hn : 1000 ≤ n) (hX : (9 / 100 : ℝ) * n ≤ X.card)
    (hZ : (Z.card : ℝ) ≤ n)
    (hrows : ∀ x ∈ X, γ * n - 5 ≤ ((Z.filter (r x)).card : ℝ)) :
    (γ - 1 / 100) * n ≤
      ((Z.filter (fun z => n / 10000 ≤ ((X.filter fun x => r x z).card : ℝ))).card : ℝ) := by
  have hn₀ : 0 ≤ n := by linarith
  have hXpos : (0 : ℝ) < X.card := by linarith
  have hcounts := robust_slice_double_count r (γ * n - 5) (n / 10000)
    (by positivity) hrows
  have hcap := mul_le_mul_of_nonneg_right hZ (show 0 ≤ n / 10000 by positivity)
  have hloss := mul_le_mul_of_nonneg_left hX (show 0 ≤ n / 900 by positivity)
  have hlower : γ * n - 5 - n / 900 ≤
      ((Z.filter (fun z => n / 10000 ≤ ((X.filter fun x => r x z).card : ℝ))).card : ℝ) := by
    apply le_of_mul_le_mul_right _ hXpos
    nlinarith only [hcounts, hcap, hloss]
  linarith

end DLP.Round14

#print axioms DLP.Round14.robust_slice_double_count
#print axioms DLP.Round14.robust_slice_card
