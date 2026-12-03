import ThreeBlockReservePairCorrection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DLP.PaperC

open Finset
open scoped Classical

/-- An available entry of an exactly filled column has marginal close
to the label's original density. The denominator is the available
column degree, which can be much smaller than the number of columns. -/
theorem reserve_rectangular_marginal_error {m d a μ ε : ℝ}
    (hm : 0 < m) (hε : 0 ≤ ε ∧ ε ≤ 1/2) (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (hCount : |d-μ*m| ≤ ε*m) (hAvail : a ≤ m) (hHoles : m-a ≤ ε*m) :
    |d/a-μ| ≤ 4*ε := by
  have hHalf : m/2 ≤ a := by
    have hh := mul_le_mul_of_nonneg_right hε.2 hm.le
    linarith only [hh,hHoles]
  have ha : 0 < a := (half_pos hm).trans_le hHalf
  have hDiff : d/a-μ = (d-μ*a)/a := by rw [sub_div,mul_div_cancel_right₀ _ ha.ne']
  have hAbs : |d-μ*a| ≤ 2*ε*m := calc
    _ = |(d-μ*m) + μ*(m-a)| := by congr 1; ring
    _ ≤ |d-μ*m| + |μ*(m-a)| := abs_add_le _ _
    _ ≤ 2*ε*m := by
      rw [abs_of_nonneg (mul_nonneg hμ.1 (sub_nonneg.mpr hAvail))]
      linarith only [hCount, mul_le_mul_of_nonneg_right hμ.2 (sub_nonneg.mpr hAvail),hHoles]
  rw [hDiff,abs_div,abs_of_pos ha]
  apply (div_le_iff₀ ha).2
  exact hAbs.trans (by
    have hb := mul_le_mul_of_nonneg_left hHalf hε.1
    linarith only [hb])

/-- Sum the per-column deviations and account for unavailable entries
at the row. The comparison is against the actual target record. -/
theorem reserve_rectangular_row_mean {Y : Type*} [Fintype Y]
    (live : Finset Y) (rate : Y → ℝ) (μ goal ε : ℝ) (hε : 0 ≤ ε)
    (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (hRate : ∀ c ∈ live, |rate c-μ| ≤ 4*ε)
    (hHoles : (Fintype.card Y : ℝ)-live.card ≤ ε*Fintype.card Y)
    (hGoal : |goal-μ*Fintype.card Y| ≤ ε*Fintype.card Y) :
    |(∑ c ∈ live, rate c)-goal| ≤ 6*ε*Fintype.card Y := by
  have hCount : (live.card : ℝ) ≤ Fintype.card Y := by exact_mod_cast card_le_univ live
  have hRateSum : |(∑ c ∈ live, rate c)-μ*live.card| ≤ 4*ε*Fintype.card Y := by
    rw [show (∑ c ∈ live, rate c)-μ*live.card = ∑ c ∈ live, (rate c-μ) by
      simp [sum_sub_distrib,mul_comm]]
    calc
      _ ≤ ∑ c ∈ live, |rate c-μ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ live, 4*ε := sum_le_sum hRate
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hCount (by positivity : 0 ≤ 4*ε)
  have hLost : |μ*(live.card : ℝ)-μ*Fintype.card Y| ≤ ε*Fintype.card Y := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hμ.1,abs_of_nonpos (sub_nonpos.mpr hCount),neg_sub]
    exact (mul_le_mul_of_nonneg_right hμ.2 (sub_nonneg.mpr hCount)).trans (by simpa using hHoles)
  have hCompare : |(∑ c ∈ live, rate c)-goal| ≤
      |(∑ c ∈ live, rate c)-μ*live.card| +
        |μ*(live.card : ℝ)-μ*Fintype.card Y| + |μ*Fintype.card Y-goal| := by
    calc
      _ = |(((∑ c ∈ live, rate c)-μ*live.card) + (μ*(live.card : ℝ)-μ*Fintype.card Y)) +
          (μ*Fintype.card Y-goal)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (μ*Fintype.card Y) goal] at hCompare
  linarith only [hCompare,hRateSum,hLost,hGoal]

/-- Convert a uniform real error per label into a bound for the
integer excess at the row, without a rounding loss. -/
theorem reserve_rectangular_row_excess {R C L : Type*} [Fintype C] [Fintype L]
    (A : R → C → Option L) (goal : R → L → ℤ) (r : R) {a : ℝ} (ha : 0 ≤ a)
    (hError : ∀ l, (reserveRowCount A r l - goal r l : ℝ) ≤ a) :
    reserveRowExcess A goal r ≤ ⌊(Fintype.card L : ℝ)*a⌋₊ := by
  apply Nat.le_floor
  unfold reserveRowExcess
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _l : L, a := by
      apply sum_le_sum
      intro l _
      let d := reserveRowCount A r l - goal r l
      have hd : (d : ℝ) ≤ a := by simpa [d] using hError l
      by_cases hNeg : d < 0
      · rw [Int.toNat_of_nonpos hNeg.le,Nat.cast_zero]
        exact ha
      · have he : (d.toNat : ℝ) = (d : ℝ) := by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg (le_of_not_gt hNeg)]
        rw [he]
        exact hd
    _ = _ := by simp

#print axioms reserve_rectangular_marginal_error
#print axioms reserve_rectangular_row_mean
#print axioms reserve_rectangular_row_excess

end DLP.PaperC
