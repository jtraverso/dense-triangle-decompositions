module

public import Mathlib

@[expose] public section

noncomputable section
namespace DLP.Published.Lee

/-- A quadratic number of bad events can be absorbed by any fixed positive
linear rate in the exponential. -/
theorem eventually_linear_exp_budget {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ N : ℕ, ∀ n ≥ N, A * ((n : ℝ) + 1)^2 * Real.exp (-(c*n)) < 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1 : ℝ) (24*A/c^3))
  refine ⟨N,fun n hn => ?_⟩
  have hbig : max (1 : ℝ) (24*A/c^3) < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) ≤ n := ((le_max_left _ _).trans_lt hbig).le
  have hn0 : (0 : ℝ) < n := by linarith
  have h24 : 24*A < (n : ℝ)*c^3 :=
    (div_lt_iff₀ (pow_pos hc _)).mp ((le_max_right _ _).trans_lt hbig)
  have hsq : ((n : ℝ)+1)^2 ≤ (2*(n : ℝ))^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hlt : A*((n : ℝ)+1)^2 < (c*(n : ℝ))^3/6 := by
    have hmul := mul_lt_mul_of_pos_right h24 (sq_pos_of_pos hn0)
    have hle := mul_le_mul_of_nonneg_left hsq hA
    nlinarith only [hmul,hle]
  have hterm : (c*(n : ℝ))^3/6 ≤ Real.exp (c*n) := by
    have ht := Real.pow_div_factorial_le_exp (x := c*(n : ℝ)) (by positivity) 3
    norm_num [Nat.factorial] at ht
    exact ht
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).mpr (hlt.trans_le hterm)

/-- The matching-selection budget follows from a linear gap between the
logarithm of the allowed potential and the total influence bound. -/
theorem eventual_matching_exp_budget {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (x : ℝ) (L : ℕ), x + c*n ≤ L * Real.log 2 →
      A*((n : ℝ)+1)^2 * Real.exp x < (2 : ℝ)^L := by
  obtain ⟨N,hN⟩ := eventually_linear_exp_budget hc hA
  refine ⟨N,fun n hn x L hx => ?_⟩
  have hpos := Real.exp_pos (c*(n : ℝ))
  have hh := hN n hn
  rw [Real.exp_neg, ← div_eq_mul_inv] at hh
  have hpoly := (div_lt_one hpos).mp hh
  calc
    _ < Real.exp (c*n)*Real.exp x := mul_lt_mul_of_pos_right hpoly (Real.exp_pos _)
    _ ≤ Real.exp ((L : ℝ)*Real.log 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hx]
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]

end DLP.Published.Lee

#print axioms DLP.Published.Lee.eventually_linear_exp_budget
#print axioms DLP.Published.Lee.eventual_matching_exp_budget
