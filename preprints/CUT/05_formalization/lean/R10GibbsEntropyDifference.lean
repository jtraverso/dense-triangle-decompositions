module

public import R10GibbsKL
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace DLP.R10
open Finset

private theorem entropy_difference_term (x m : ℝ) (hm : 0 < m) :
    Real.negMulLog x-Real.negMulLog m =
      (m-x)*Real.log m+(m-x)-generalizedKL x m := by
  by_cases hx : x = 0
  · subst x
    simp [Real.negMulLog,generalizedKL] <;> ring
  · unfold Real.negMulLog generalizedKL
    rw [Real.log_div hx hm.ne']
    ring

/-- The Gibbs entropy difference is the change in edge potentials and mass,
minus the divergence from the original optimizer. Zero coordinates in the
comparison family are included. -/
theorem gibbs_entropy_difference {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (m x : T → ℝ) (potential : E → ℝ)
    (hm : ∀ t, 0 < m t) (hg : ∀ t, Real.log (m t) = ∑ e, A e t*potential e) :
    (∑ t, Real.negMulLog (x t))-(∑ t, Real.negMulLog (m t)) =
      (∑ e, potential e*((∑ t, A e t*m t)-(∑ t, A e t*x t)))+
      ((∑ t, m t)-(∑ t, x t))-(∑ t, generalizedKL (x t) (m t)) := by
  calc
    _ = ∑ t, (Real.negMulLog (x t)-Real.negMulLog (m t)) :=
      (sum_sub_distrib _ _).symm
    _ = ∑ t, ((m t-x t)*Real.log (m t)+(m t-x t)-generalizedKL (x t) (m t)) :=
      sum_congr rfl (fun t _ => entropy_difference_term (x t) (m t) (hm t))
    _ = _ := by
      simp only [hg,mul_sub,sum_sub_distrib,sum_add_distrib]
      have h := incidence_pairing A (fun t => m t-x t) potential
      simp only [mul_sub,sum_sub_distrib] at h
      linarith only [h]

/-- On a fixed load and mass fiber, maximizing entropy is equivalent to
minimizing divergence to the Gibbs reference. -/
theorem entropy_le_iff_KL_le_on_fiber {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (m x y : T → ℝ) (potential : E → ℝ)
    (hm : ∀ t, 0 < m t) (hg : ∀ t, Real.log (m t) = ∑ e, A e t*potential e)
    (hload : ∀ e, (∑ t, A e t*x t) = ∑ t, A e t*y t)
    (hmass : (∑ t, x t) = ∑ t, y t) :
    (∑ t, Real.negMulLog (x t)) ≤ (∑ t, Real.negMulLog (y t)) ↔
      (∑ t, generalizedKL (y t) (m t)) ≤ ∑ t, generalizedKL (x t) (m t) := by
  have hx := gibbs_entropy_difference A m x potential hm hg
  have hy := gibbs_entropy_difference A m y potential hm hg
  simp only [hload,hmass] at hx
  constructor <;> intro h <;> linarith only [hx,hy,h]

end DLP.R10

#print axioms DLP.R10.gibbs_entropy_difference
#print axioms DLP.R10.entropy_le_iff_KL_le_on_fiber
