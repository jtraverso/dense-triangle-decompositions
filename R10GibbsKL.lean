module

public import R10PotentialAlgebra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace DLP.R10
open Finset

noncomputable def generalizedKL (p q : ℝ) : ℝ :=
  p*Real.log (p/q)-p+q

theorem generalizedKL_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ generalizedKL p q := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  have hcancel : p*(q/p) = q := by field_simp [hp.ne']
  simp only [Real.log_div hq.ne' hp.ne', mul_sub, mul_one, hcancel] at h
  unfold generalizedKL
  rw [Real.log_div hp.ne' hq.ne']
  nlinarith only [h]

/-- The three-point identity on finite families. It applies to a restricted
family as well, by taking its subtype as the index set. -/
theorem generalizedKL_three_point {T : Type*} [Fintype T] (p m q : T → ℝ)
    (hp : ∀ t, 0 < p t) (hm : ∀ t, 0 < m t) (hq : ∀ t, 0 < q t)
    (horth : ∑ t, ((m t-p t)*Real.log (q t/m t)) = 0) :
    (∑ t, generalizedKL (p t) (q t)) =
      (∑ t, generalizedKL (p t) (m t)) + ∑ t, generalizedKL (m t) (q t) := by
  calc
    _ = ∑ t, (generalizedKL (p t) (m t) + generalizedKL (m t) (q t) +
        (m t-p t)*Real.log (q t/m t)) := by
      apply sum_congr rfl
      intro t _
      simp only [generalizedKL, Real.log_div (hp t).ne' (hq t).ne',
        Real.log_div (hp t).ne' (hm t).ne', Real.log_div (hm t).ne' (hq t).ne',
        Real.log_div (hq t).ne' (hm t).ne']
      ring
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,horth,add_zero]

/-- Identical edge loads and normalized Gibbs potentials give a KL bound
against the constant reference weight. -/
theorem generalizedKL_le_constant_reference {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (p m : T → ℝ) (potential : E → ℝ) {n : ℝ} (hn : 0 < n)
    (hp : ∀ t, 0 < p t) (hm : ∀ t, 0 < m t)
    (hg : ∀ t, Real.log (n*m t) = ∑ e, A e t*potential e)
    (hload : ∀ e, ∑ t, A e t*p t = ∑ t, A e t*m t) :
    (∑ t, generalizedKL (p t) (m t)) ≤ ∑ t, generalizedKL (p t) (1/n) := by
  have hq : 0 < 1/n := by positivity
  have hlog (t : T) : Real.log ((1/n)/m t) = -(∑ e, A e t*potential e) := by
    rw [← hg, Real.log_mul hn.ne' (hm t).ne', Real.log_div hq.ne' (hm t).ne',
      Real.log_div one_ne_zero hn.ne', Real.log_one]
    ring
  have horth : (∑ t, (m t-p t)*Real.log ((1/n)/m t)) = 0 := by
    calc
      _ = -(∑ t, (m t-p t)*(∑ e, A e t*potential e)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro t _
        rw [hlog,mul_neg]
      _ = -(∑ e, potential e*(∑ t, A e t*(m t-p t))) := by
        rw [incidence_pairing A (fun t => m t-p t) potential]
      _ = 0 := by simp [mul_sub,sum_sub_distrib,hload]
  rw [generalizedKL_three_point p m (fun _ => 1/n) hp hm (fun _ => hq) horth]
  exact le_add_of_nonneg_right (sum_nonneg fun t _ => generalizedKL_nonneg (hm t) hq)

end DLP.R10

#print axioms DLP.R10.generalizedKL_nonneg
#print axioms DLP.R10.generalizedKL_three_point
#print axioms DLP.R10.generalizedKL_le_constant_reference
