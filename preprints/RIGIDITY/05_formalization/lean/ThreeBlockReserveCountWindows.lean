import ThreeBlockReservePairCorrection
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DLP.PaperC

open Finset
open scoped Classical

/-- A relative error n/(2kd) for each label bounds the integral excess
by n/d once n is at least d. -/
theorem reserve_row_excess_from_count_windows {R C L : Type*} [Fintype C] [Fintype L]
    (raw : R → C → Option L) (target : R → L → ℤ) (r : R) (n d : ℕ)
    (hL : 0 < Fintype.card L) (hd : 0 < d) (hn : d ≤ n)
    (hWindow : ∀ l, (reserveRowCount raw r l : ℝ) - (target r l : ℝ) ≤
      (n : ℝ)/(2 * Fintype.card L * d)) :
    reserveRowExcess raw target r ≤ n/d := by
  have hnonneg : 0 ≤ (n : ℝ)/(2 * Fintype.card L * d) := by positivity
  have hInt (l : L) : ((reserveRowCount raw r l - target r l).toNat : ℝ) ≤
      (n : ℝ)/(2 * Fintype.card L * d) := by
    by_cases h : 0 ≤ reserveRowCount raw r l - target r l
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg h,Int.cast_sub]
      exact hWindow l
    · rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
      exact hnonneg
  have hSum : (reserveRowExcess raw target r : ℝ) ≤
      (Fintype.card L : ℝ) * (n / (2 * Fintype.card L * d)) := by
    unfold reserveRowExcess
    rw [Nat.cast_sum]
    simpa using sum_le_sum (fun l (_ : l ∈ (univ : Finset L)) => hInt l)
  have hFloor : n ≤ 2*d*(n/d) := by
    have hrem := Nat.mod_lt n hd
    have he := Nat.mod_add_div n d
    have hbase : d ≤ d*(n/d) := by
      simpa using Nat.mul_le_mul_left d (Nat.div_pos hn hd)
    nlinarith only [hrem,he,hbase]
  have hFloorR : (n : ℝ) ≤ 2*(d : ℝ)*(↑(n/d : ℕ) : ℝ) := by exact_mod_cast hFloor
  have hCancel : (Fintype.card L : ℝ) * (n / (2 * Fintype.card L * d)) =
      (n : ℝ) / (2 * d) := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hL' : (0 : ℝ) < Fintype.card L := by exact_mod_cast hL
    field_simp
  rw [hCancel] at hSum
  have hFinal : (n : ℝ)/(2*(d : ℝ)) ≤ ((n/d : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(d : ℝ))).2
    nlinarith only [hFloorR]
  exact_mod_cast hSum.trans hFinal

#print axioms reserve_row_excess_from_count_windows

end DLP.PaperC
