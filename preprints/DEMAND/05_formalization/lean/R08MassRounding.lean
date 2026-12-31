module

public import R08QuadraticMassFactorial

@[expose] public section

namespace DLP.Round8
open Finset

private theorem log_shift_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ a+1) :
    |Real.log b-Real.log a| ≤ 1/a := by
  have hb₀ : 0 < b := ha.trans_le hab
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha hab)),← Real.log_div hb₀.ne' ha.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hb₀ ha)).trans ?_
  rw [show b/a-1 = (b-a)/a by field_simp [ha.ne']]
  exact div_le_div_of_nonneg_right (by linarith) ha.le

private theorem quadratic_mass_log_expansion {b : ℝ} {i : ℕ}
    (hb : 0 < b) (hi : 0 < b-i) :
    Real.log ((b-i)*relativeScale b i) = 3*Real.log (b-i)-2*Real.log b := by
  simp only [relativeScale]
  rw [Real.log_mul hi.ne' (pow_pos (div_pos hi hb) 2).ne',Real.log_pow,
    Real.log_div hi.ne' hb.ne']
  push_cast
  ring

set_option maxHeartbeats 1600000 in
/-- A real initial mass need not be integral. Relative to the floor
mass, rounding changes the log of the reference product by at most
five times the prefix length divided by the next remaining mass. -/
theorem quadratic_mass_rounding (b : ℝ) (m t : ℕ) (hm : (m : ℝ) ≤ b) (hb : b ≤ (m : ℝ)+1) (ht : t ≤ m) :
    |(∑ i ∈ range t, Real.log ((b-i)*relativeScale b i)) -
      (3*(Real.log (m.factorial : ℝ)-Real.log ((m-t).factorial : ℝ)) - 2*t*Real.log m)| ≤
      5*(t : ℝ)/((m : ℝ)+1-t) := by
  rw [← quadratic_mass_log_sum m t ht,← sum_sub_distrib]
  have hstep (i : ℕ) (hi : i ∈ range t) :
      |Real.log ((b-i)*relativeScale b i) - Real.log (((m : ℝ)-i)*relativeScale m i)| ≤
        5/((m : ℝ)+1-t) := by
    have hi₀ := (mem_range.mp hi).trans_le ht
    have hi' : (i : ℝ)+1 ≤ t := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
    have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hi₀)
    have hd : 0 < (m : ℝ)-i := by linarith [show (t : ℝ) ≤ m by exact_mod_cast ht]
    have hD : 0 < (m : ℝ)+1-t := by linarith [show (t : ℝ) ≤ m by exact_mod_cast ht]
    have ht₀ : (1 : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hs := log_shift_bound hd (show (m : ℝ)-i ≤ b-i by linarith)
      (show b-i ≤ ((m : ℝ)-i)+1 by linarith)
    have hM := log_shift_bound hm₀ hm hb
    have hr₁ : 1/((m : ℝ)-i) ≤ 1/((m : ℝ)+1-t) := one_div_le_one_div_of_le hD (by linarith)
    have hr₂ : 1/(m : ℝ) ≤ 1/((m : ℝ)+1-t) := one_div_le_one_div_of_le hD (by linarith)
    rw [quadratic_mass_log_expansion (hm₀.trans_le hm) (by linarith : 0 < b-i),
      quadratic_mass_log_expansion hm₀ hd]
    have he : (3*Real.log (b-i)-2*Real.log b) - (3*Real.log ((m : ℝ)-i)-2*Real.log m) =
        3*(Real.log (b-i)-Real.log ((m : ℝ)-i)) - 2*(Real.log b-Real.log m) := by ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 3*(1/((m : ℝ)+1-t)) + 2*(1/((m : ℝ)+1-t)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hs.trans hr₁) (by norm_num))
          (mul_le_mul_of_nonneg_left (hM.trans hr₂) (by norm_num))
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ range t, |Real.log ((b-i)*relativeScale b i) -
        Real.log (((m : ℝ)-i)*relativeScale m i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range t, 5/((m : ℝ)+1-t) := sum_le_sum hstep
    _ = _ := by simp [nsmul_eq_mul]; ring

end DLP.Round8

#print axioms DLP.Round8.quadratic_mass_rounding
