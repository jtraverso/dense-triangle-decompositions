module

public import R10GibbsKL

@[expose] public section

namespace DLP.R10
open Finset

/-- The negative logarithm of a positive optimizer coordinate is controlled
by the reference-to-optimizer divergence and the lower reference weight. -/
theorem negative_log_le_kl {C p m : ℝ} (hC : 1 ≤ C) (hp : 1/C ≤ p) (hm : 0 < m) :
    max 0 (-Real.log m) ≤ C*generalizedKL p m + (Real.log C+1) := by
  have hC' : 0 < C := by linarith
  have hpinv : 0 < 1/C := by positivity
  have hp' := hpinv.trans_le hp
  have hcLog := Real.log_nonneg hC
  have hkl := generalizedKL_nonneg hp' hm
  apply max_le
  · nlinarith only [mul_nonneg hC'.le hkl, hcLog]
  by_cases hsmall : -Real.log m ≤ Real.log C+1
  · exact hsmall.trans (le_add_of_nonneg_left (mul_nonneg hC'.le hkl))
  have hlp := Real.log_le_log hpinv hp
  rw [Real.log_div one_ne_zero hC'.ne', Real.log_one] at hlp
  have hlower : -Real.log m-Real.log C-1 ≤ Real.log (p/m)-1 := by
    rw [Real.log_div hp'.ne' hm.ne']
    linarith only [hlp]
  have hb : 0 ≤ -Real.log m-Real.log C-1 := by linarith only [le_of_not_ge hsmall]
  have hmul : 1/C * (-Real.log m-Real.log C-1) ≤ generalizedKL p m := calc
    _ ≤ p * (-Real.log m-Real.log C-1) := mul_le_mul_of_nonneg_right hp hb
    _ ≤ p * (Real.log (p/m)-1) := mul_le_mul_of_nonneg_left hlower hp'.le
    _ ≤ _ := by unfold generalizedKL; nlinarith only [hm]
  have hscaled := mul_le_mul_of_nonneg_left hmul hC'.le
  rw [← mul_assoc, show C*(1/C)=1 by field_simp [hC'.ne'], one_mul] at hscaled
  linarith only [hscaled]

/-- The normalized global absolute logarithmic budget in R10 (10.11).
The mass and cardinality conditions are the ones supplied by unit loads and
the maximum number of allowed extensions of an edge. -/
theorem global_absolute_log_budget {T : Type*} [Fintype T] (p m : T → ℝ) {C : ℝ}
    (hC : 1 ≤ C) (hp : ∀ t, 1/C ≤ p t ∧ p t ≤ C)
    (hm : ∀ t, 0 < m t) (hmass : ∑ t, m t = ∑ t, p t)
    (hcard : (Fintype.card T : ℝ) ≤ ∑ t, p t)
    (hkl : (∑ t, generalizedKL (p t) (m t)) ≤ ∑ t, generalizedKL (p t) 1) :
    (∑ t, |Real.log (m t)|) ≤ ((C+1)*(Real.log C+1)+1) * ∑ t, p t := by
  have hC' : 0 < C := by linarith
  have hlogC := Real.log_nonneg hC
  have hpos (t : T) : 0 < p t := (by positivity : 0 < 1/C).trans_le (hp t).1
  have hupper (t : T) : generalizedKL (p t) 1 ≤ p t*Real.log C+1 := by
    have hpLog := mul_le_mul_of_nonneg_left
      (Real.log_le_log (hpos t) (hp t).2) (hpos t).le
    unfold generalizedKL
    simp only [div_one]
    linarith only [hpLog, (hpos t).le]
  have hKLsum : (∑ t, generalizedKL (p t) (m t)) ≤ (Real.log C+1)*∑ t, p t := by
    calc
      _ ≤ ∑ t, generalizedKL (p t) 1 := hkl
      _ ≤ ∑ t, (p t*Real.log C+1) := sum_le_sum (fun t _ => hupper t)
      _ = (∑ t, p t)*Real.log C+Fintype.card T := by
        rw [sum_add_distrib, ← sum_mul]
        simp
      _ ≤ _ := by nlinarith only [hcard]
  have hterms (t : T) : |Real.log (m t)| ≤
      C*generalizedKL (p t) (m t)+(Real.log C+1)+m t := by
    have hneg := negative_log_le_kl hC (hp t).1 (hm t)
    have hnonneg := generalizedKL_nonneg (hpos t) (hm t)
    have hposlog := Real.log_le_sub_one_of_pos (hm t)
    rw [abs_le]
    constructor
    · have := (le_max_right (0 : ℝ) (-Real.log (m t))).trans hneg
      linarith only [this, (hm t).le]
    · nlinarith only [hposlog, mul_nonneg hC'.le hnonneg, hlogC]
  calc
    _ ≤ ∑ t, (C*generalizedKL (p t) (m t)+(Real.log C+1)+m t) :=
      sum_le_sum (fun t _ => hterms t)
    _ = C*(∑ t, generalizedKL (p t) (m t)) +
        (Fintype.card T : ℝ)*(Real.log C+1) + ∑ t, p t := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hmass]
      ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hKLsum hC'.le
      have h2 := mul_le_mul_of_nonneg_right hcard (by linarith : 0 ≤ Real.log C+1)
      nlinarith only [h1,h2]

end DLP.R10

#print axioms DLP.R10.negative_log_le_kl
#print axioms DLP.R10.global_absolute_log_budget
