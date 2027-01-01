module

public import R10PriorityProductMeasure
public import R10UpperEntropyIntegral

@[expose] public section

namespace DLP.R10
open MeasureTheory Set

noncomputable section

/-- The unit load bounds the total alternative weight. The true face
weight pays the regularization error of the upper entropy integral. -/
theorem upper_priority_scalar_bound {q W : ℝ}
    (hq : 0 < q) (hW : 0 ≤ W) (hW₁ : W ≤ 1) :
    (∫ t, t^2*Real.log (q+t^6*W) ∂unitPriority) ≤
      (-2+Real.pi*Real.sqrt q)/3 := by
  have hcont (u : ℝ) (hu : 0 ≤ u) :
      Continuous (fun t : ℝ => t^2*Real.log (q+t^6*u)) := by
    refine (continuous_id.pow 2).mul ((continuous_const.add ((continuous_id.pow 6).mul continuous_const)).log ?_)
    intro t
    exact ne_of_gt (hq.trans_le (le_add_of_nonneg_right (mul_nonneg
      ((by decide : Even 6).pow_nonneg _) hu)))
  have hmono : (∫ t, t^2*Real.log (q+t^6*W) ∂unitPriority) ≤
      ∫ t, t^2*Real.log (q+t^6) ∂unitPriority := by
    have hi : ∀ᵐ t ∂unitPriority, t ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have hL : Integrable (fun t : ℝ => t^2*Real.log (q+t^6*W)) unitPriority :=
      (hcont W hW).continuousOn.integrableOn_Icc
    have hR : Integrable (fun t : ℝ => t^2*Real.log (q+t^6)) unitPriority := by
      change IntegrableOn (fun t : ℝ => t^2*Real.log (q+t^6)) (Icc 0 1) volume
      simpa only [mul_one] using (show IntegrableOn (fun t : ℝ => t^2*Real.log (q+t^6*1)) (Icc 0 1) volume from
        (hcont 1 zero_le_one).continuousOn.integrableOn_Icc)
    refine integral_mono_ae hL hR ?_
    filter_upwards [hi] with t ht
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
    have ht₀ : 0 ≤ t^6 := pow_nonneg ht.1 _
    refine Real.log_le_log (hq.trans_le (le_add_of_nonneg_right (mul_nonneg ht₀ hW))) ?_
    simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left hW₁ ht₀) q
  refine hmono.trans ?_
  have hc : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h := upper_entropy_integral_bound (Real.sqrt q) hc
  rw [Real.sq_sqrt hq.le,intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc] at h
  simpa only [unitPriority,add_comm q] using h

end
end DLP.R10

#print axioms DLP.R10.upper_priority_scalar_bound
