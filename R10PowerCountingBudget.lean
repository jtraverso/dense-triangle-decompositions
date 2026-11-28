module

public import R08PowerCountingHorizon

@[expose] public section

namespace DLP.R10
open Filter
open scoped Topology

noncomputable section

/-- Absorb the logarithmic loss of entropy comparison and the completion
error into the strict exponent slack requested by Paper B. -/
theorem eventually_power_log_error {s e B : ℝ} (hse : s < e) (hB : 0 ≤ B) :
    ∃ N : ℕ, ∀ n ≥ N, (Real.log n+B)*(n : ℝ)^(2-e) ≤
      (1+B)*(n : ℝ)^(2-s) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hse)).eventuallyLE.natCast_atTop)
  refine ⟨max N 1,?_⟩
  intro n hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hlog := hN n ((le_max_left _ _).trans hn)
  rw [Real.norm_of_nonneg (Real.log_nonneg hn₁),Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] at hlog
  have hpow : 1 ≤ (n : ℝ)^(e-s) := Real.one_le_rpow hn₁ (sub_nonneg.mpr hse.le)
  calc
    _ ≤ ((1+B)*(n : ℝ)^(e-s))*(n : ℝ)^(2-e) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn₀.le _)
      have h := mul_le_mul_of_nonneg_left hpow hB
      linarith only [h,hlog]
    _ = _ := by
      rw [mul_assoc,← Real.rpow_add hn₀]
      congr 2
      ring

end
end DLP.R10

#print axioms DLP.R10.eventually_power_log_error
