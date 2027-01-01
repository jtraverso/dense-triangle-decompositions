module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace DLP.R10
open MeasureTheory intervalIntegral
open scoped Interval

set_option maxHeartbeats 1700000 in
/-- Evaluate the weighted log of the reference mass in the entropy
upper bound, including the positive diffuse-weight regularization. -/
theorem upper_entropy_integral_exact (c : ℝ) (hc : 0 < c) :
    (∫ x in (0 : ℝ)..1, x^2 * Real.log (x^6+c^2)) =
      (Real.log (1+c^2)-2+2*c*Real.arctan (1/c))/3 := by
  let F (u : ℝ) := u*Real.log (c^2+u^2)-2*u+2*c*Real.arctan (u/c)
  have hF (u : ℝ) : HasDerivAt F (Real.log (c^2+u^2)) u := by
    have h₁ := ((hasDerivAt_pow 2 u).const_add (c^2)).log (by positivity)
    have h₂ := (Real.hasDerivAt_arctan (u/c)).comp u ((hasDerivAt_id u).div_const c)
    have h := (((hasDerivAt_id u).mul h₁).sub ((hasDerivAt_id u).const_mul 2)).add (h₂.const_mul (2*c))
    convert! h using 1
    norm_num
    field_simp [hc.ne',show c^2+u^2 ≠ 0 by positivity,show 1+(u/c)^2 ≠ 0 by positivity] <;> ring
  have hcont : Continuous (fun x : ℝ => x^2 * Real.log (x^6+c^2)) := by
    have harg : Continuous (fun x : ℝ => x^6+c^2) := (continuous_id.pow 6).add continuous_const
    have hlog := harg.log (fun x => show x^6+c^2 ≠ 0 by positivity)
    exact (continuous_id.pow 2).mul hlog
  calc
    _ = F (1^3)/3 - F (0^3)/3 := by
      apply integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F (x^3)/3) (fun x _ => ?_)
        (hcont.intervalIntegrable _ _)
      have h := ((hF (x^3)).comp x (hasDerivAt_pow 3 x)).div_const 3
      convert! h using 1
      rw [show c^2+(x^3)^2=x^6+c^2 by ring]
      norm_num <;> ring
    _ = _ := by simp [F,add_comm]

/-- The coefficient of the square-root error is the limiting slope
of the exact integral as the regularization tends to zero. -/
theorem upper_entropy_integral_bound (c : ℝ) (hc : 0 < c) :
    (∫ x in (0 : ℝ)..1, x^2 * Real.log (x^6+c^2)) ≤ (-2+Real.pi*c)/3 := by
  let gap (t : ℝ) := 2*t*Real.arctan t-Real.log (1+t^2)
  have hderiv (t : ℝ) : HasDerivAt gap (2*Real.arctan t) t := by
    have hleft := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul (Real.hasDerivAt_arctan t)
    have hright := ((hasDerivAt_pow 2 t).const_add 1).log (by positivity)
    convert hleft.sub hright using 1
    · funext x
      simp only [gap,Pi.sub_apply,Pi.mul_apply,id_eq]
    · norm_num
      ring
  have hmono : MonotoneOn gap (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)).continuousOn
    · exact (show Differentiable ℝ gap from fun t => (hderiv t).differentiableAt).differentiableOn
    · intro t ht
      rw [(hderiv t).deriv]
      exact mul_nonneg (by norm_num)
        (Real.arctan_nonneg.mpr (interior_subset ht))
  have hgap : 0 ≤ gap c := by
    have h := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hc.le hc.le
    simpa [gap] using h
  rw [upper_entropy_integral_exact c hc,one_div,Real.arctan_inv_of_pos hc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  dsimp [gap] at hgap
  nlinarith only [hgap]

end DLP.R10

#print axioms DLP.R10.upper_entropy_integral_exact
#print axioms DLP.R10.upper_entropy_integral_bound
