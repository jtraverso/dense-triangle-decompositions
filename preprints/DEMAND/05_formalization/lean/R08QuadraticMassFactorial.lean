module

public import R08RelativeScale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace DLP.Round8
open Finset

/-- The logarithms of the successive positive remaining masses
telescope to a factorial ratio. -/
theorem descending_mass_log_sum (m t : ℕ) (ht : t ≤ m) :
    (∑ i ∈ range t, Real.log ((m : ℝ)-i)) =
      Real.log (m.factorial : ℝ) - Real.log ((m-t).factorial : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,ih (by omega)]
    have ht' : m-t = (m-(t+1))+1 := by omega
    have hcast : ((m : ℝ)-t) = (((m-(t+1))+1 : ℕ) : ℝ) := by
      rw [← ht',Nat.cast_sub (by omega : t ≤ m)]
    rw [hcast,ht',Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

/-- The quadratic row scale makes the reference mass 
`(m-i)^3/m^2`, giving an exact factorial expression for its product. -/
theorem quadratic_mass_log_sum (m t : ℕ) (ht : t ≤ m) :
    (∑ i ∈ range t, Real.log (((m : ℝ)-i)*relativeScale m i)) =
      3*(Real.log (m.factorial : ℝ) - Real.log ((m-t).factorial : ℝ)) - 2*t*Real.log m := by
  have he i (hi : i ∈ range t) :
      Real.log (((m : ℝ)-i)*relativeScale m i) = 3*Real.log ((m : ℝ)-i) - 2*Real.log m := by
    have hn : i < m := (mem_range.mp hi).trans_le ht
    have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hi' : 0 < (m : ℝ)-i := sub_pos.mpr (by exact_mod_cast hn)
    simp only [relativeScale]
    rw [Real.log_mul hi'.ne' (pow_pos (div_pos hi' hm) 2).ne',Real.log_pow,
      Real.log_div hi'.ne' hm.ne']
    push_cast
    ring
  calc
    _ = ∑ i ∈ range t, (3*Real.log ((m : ℝ)-i) - 2*Real.log m) := sum_congr rfl he
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,descending_mass_log_sum m t ht]
      simp [nsmul_eq_mul,mul_assoc,mul_left_comm,mul_comm]

end DLP.Round8

#print axioms DLP.Round8.descending_mass_log_sum
#print axioms DLP.Round8.quadratic_mass_log_sum
