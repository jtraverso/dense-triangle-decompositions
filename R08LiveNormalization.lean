module

public import R08ActiveDrift

@[expose] public section

namespace DLP.Round8
open Finset

variable {E : Type*} [DecidableEq E]

/-- Each live face contributes its weight to three rows. -/
theorem sum_live_row_loads (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hH : ∀ T ∈ H, T ⊆ F ∧ T.card = 3) :
    (∑ e ∈ F, availableLoad H w e) = 3*(∑ T ∈ H, w T) := by
  classical
  calc
    _ = ∑ e ∈ F, ∑ T ∈ H, if e ∈ T then w T else 0 := by
      simp only [availableLoad,sum_filter]
    _ = ∑ T ∈ H, ∑ e ∈ F, if e ∈ T then w T else 0 := sum_comm
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro T hT
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hH T hT).1,sum_const]
      simp [(hH T hT).2,nsmul_eq_mul]

/-- Normalization on the actual free rows, with m the remaining number
of triples and d their average relative row deviation. -/
theorem live_mass_normalization (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (y : E → ℝ) {k m : ℝ} (hm : 0 < m) (hF : (F.card : ℝ) = 3*m)
    (hH : ∀ T ∈ H, T ⊆ F ∧ T.card = 3)
    (hload : ∀ e ∈ F, availableLoad H w e = k*(1+y e)) :
    (∑ T ∈ H, w T) = m*k*(1+(∑ e ∈ F, y e)/(3*m)) := by
  have hs := sum_live_row_loads F H w hH
  have hrow : (∑ e ∈ F, availableLoad H w e) =
      3*m*k+k*(∑ e ∈ F, y e) := calc
    _ = ∑ e ∈ F, (k+k*y e) := by
      apply sum_congr rfl
      intro e he
      rw [hload e he]
      ring
    _ = _ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,hF,← mul_sum]
  rw [hrow] at hs
  field_simp [hm.ne']
  linarith only [hs]

omit [DecidableEq E] in
/-- The mean deviation is bounded by the common absolute row bound. -/
theorem abs_mean_live_deviation_le (F : Finset E) (y : E → ℝ) {m U : ℝ}
    (hm : 0 < m) (hF : (F.card : ℝ) = 3*m) (hU : ∀ e ∈ F, |y e| ≤ U) :
    |(∑ e ∈ F, y e)/(3*m)| ≤ U := by
  rw [abs_div,abs_of_pos (by positivity : (0 : ℝ) < 3*m)]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 3*m)).mpr
  calc
    _ ≤ ∑ e ∈ F, |y e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ F, U := sum_le_sum hU
    _ = _ := by simp [nsmul_eq_mul,hF,mul_comm]

end DLP.Round8

#print axioms DLP.Round8.sum_live_row_loads
#print axioms DLP.Round8.live_mass_normalization
#print axioms DLP.Round8.abs_mean_live_deviation_le
