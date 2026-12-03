import ThreeBlockReserveConcentration
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field

namespace DLP.PaperC

open Finset Filter
open scoped Topology

/-- Linear count windows, test pools of size at most the ambient order,
and a polynomial number of tests give a common probability budget. -/
theorem reserve_polynomial_tail_budget {C ε : ℝ} (k : ℕ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {Q : Type*} (tests : Finset Q) (m : Q → ℕ) (width : Q → ℝ),
      (tests.card : ℝ) ≤ C * (n : ℝ)^k →
      (∀ q ∈ tests, 0 < m q ∧ m q ≤ n ∧ ε * n ≤ width q) →
      (∑ q ∈ tests, 2 * Real.exp (-(width q)^2 / (2 * (m q : ℝ) * (1/4)))) < 1 := by
  let a : ℝ := 2 * ε^2
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : Tendsto (fun n : ℕ => a * (n : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ha).2 tendsto_natCast_atTop_atTop
  have hLimit : Tendsto (fun n : ℕ => (2*C/a^k) *
      ((a * (n : ℝ))^k * Real.exp (-(a * (n : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hc)
  have hEventually : ∀ᶠ n : ℕ in atTop, 2*C*(n : ℝ)^k * Real.exp (-a*n) < 1 := by
    filter_upwards [hLimit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    have he : 2*C/a^k * ((a * (n : ℝ))^k * Real.exp (-(a*(n : ℝ)))) =
        2*C*(n : ℝ)^k * Real.exp (-a*n) := by
      rw [mul_pow,neg_mul]
      field_simp [ha.ne']
      <;> ring
    rwa [he] at hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEventually
  refine ⟨N,?_⟩
  intro n hn Q tests m width hCard hQuery
  have hTerm (q : Q) (hq : q ∈ tests) :
      2 * Real.exp (-(width q)^2 / (2 * (m q : ℝ) * (1/4))) ≤ 2 * Real.exp (-a*n) := by
    obtain ⟨hm,hSize,hWidth⟩ := hQuery q hq
    have hmp : 0 < (m q : ℝ) := by exact_mod_cast hm
    have hSizeR : (m q : ℝ) ≤ n := by exact_mod_cast hSize
    have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hSq : (ε*(n : ℝ))^2 ≤ (width q)^2 := pow_le_pow_left₀ (mul_nonneg hε.le hnn) hWidth 2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ (by positivity)).2
    have hProduct := mul_le_mul_of_nonneg_left hSizeR (mul_nonneg (sq_nonneg ε) hnn)
    dsimp [a]
    nlinarith only [hSq,hProduct]
  calc
    _ ≤ (tests.card : ℝ) * (2 * Real.exp (-a*n)) := by simpa using sum_le_sum hTerm
    _ ≤ (C*(n : ℝ)^k) * (2 * Real.exp (-a*n)) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = 2*C*(n : ℝ)^k * Real.exp (-a*n) := by ring
    _ < 1 := hN n hn

#print axioms reserve_polynomial_tail_budget

end DLP.PaperC
