module

public import R10GibbsKL
public import R10LogBudget

@[expose] public section

namespace DLP.R10
open Finset

/-- Equal loads on the selected rows annihilate a modification of the
corresponding potentials. This applies to the star comparison in R10
even when the new reference family is not feasible. -/
theorem generalizedKL_le_of_potential_shift {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (p m q : T → ℝ) (shift : E → ℝ)
    (hp : ∀ t, 0 < p t) (hm : ∀ t, 0 < m t) (hq : ∀ t, 0 < q t)
    (hshift : ∀ t, Real.log (q t/m t) = ∑ e, A e t*shift e)
    (hload : ∀ e, ∑ t, A e t*p t = ∑ t, A e t*m t) :
    (∑ t, generalizedKL (p t) (m t)) ≤ ∑ t, generalizedKL (p t) (q t) := by
  have horth : (∑ t, (m t-p t)*Real.log (q t/m t)) = 0 := calc
    _ = ∑ t, (m t-p t)*(∑ e, A e t*shift e) := by simp only [hshift]
    _ = ∑ e, shift e*(∑ t, A e t*(m t-p t)) :=
      (incidence_pairing A (fun t => m t-p t) shift).symm
    _ = 0 := by simp [mul_sub,sum_sub_distrib,hload]
  rw [generalizedKL_three_point p m q hp hm hq horth]
  exact le_add_of_nonneg_right (sum_nonneg fun t _ => generalizedKL_nonneg (hm t) (hq t))

/-- The normalized star KL comparison gives a local absolute-log budget
from the size and mass bounds and a one-sided log budget for the reference. -/
theorem local_absolute_log_budget {T : Type*} [Fintype T]
    (p m q : T → ℝ) {C M L : ℝ}
    (hC : 1 ≤ C) (hp : ∀ t, 1/C ≤ p t ∧ p t ≤ C)
    (hm : ∀ t, 0 < m t) (hq : ∀ t, 0 < q t ∧ q t ≤ 4)
    (hsize : (Fintype.card T : ℝ) ≤ M) (hpMass : ∑ t, p t ≤ M)
    (hmMass : ∑ t, m t ≤ M) (hlog : ∑ t, max 0 (-Real.log (q t)) ≤ L)
    (hkl : (∑ t, generalizedKL (p t) (m t)) ≤ ∑ t, generalizedKL (p t) (q t)) :
    (∑ t, |Real.log (m t)|) ≤
      C*((Real.log C+4)*M+C*L)+(Real.log C+2)*M := by
  have hC' : 0 < C := by linarith
  have hlogC := Real.log_nonneg hC
  have hpos (t : T) : 0 < p t := (by positivity : 0 < 1/C).trans_le (hp t).1
  have href (t : T) : generalizedKL (p t) (q t) ≤
      p t*Real.log C+C*max 0 (-Real.log (q t))+4 := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_log (hpos t) (hp t).2) (hpos t).le
    have h₂ : p t*(-Real.log (q t)) ≤ C*max 0 (-Real.log (q t)) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (hpos t).le).trans
        (mul_le_mul_of_nonneg_right (hp t).2 (le_max_left _ _))
    unfold generalizedKL
    rw [Real.log_div (hpos t).ne' (hq t).1.ne', mul_sub]
    linarith only [h₁,h₂,(hpos t).le,(hq t).2]
  have hklBudget : (∑ t, generalizedKL (p t) (m t)) ≤ (Real.log C+4)*M+C*L := calc
    _ ≤ ∑ t, generalizedKL (p t) (q t) := hkl
    _ ≤ ∑ t, (p t*Real.log C+C*max 0 (-Real.log (q t))+4) :=
      sum_le_sum (fun t _ => href t)
    _ = (∑ t, p t)*Real.log C+C*(∑ t, max 0 (-Real.log (q t)))+
        (Fintype.card T : ℝ)*4 := by
      simp [sum_add_distrib, ← sum_mul, ← mul_sum]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_right hpMass hlogC
      have h₂ := mul_le_mul_of_nonneg_left hlog hC'.le
      nlinarith only [h₁,h₂,hsize]
  have hterms (t : T) : |Real.log (m t)| ≤
      C*generalizedKL (p t) (m t)+(Real.log C+1)+m t := by
    have hneg := (le_max_right (0 : ℝ) (-Real.log (m t))).trans
      (negative_log_le_kl hC (hp t).1 (hm t))
    have hnonneg := mul_nonneg hC'.le (generalizedKL_nonneg (hpos t) (hm t))
    have hposlog := Real.log_le_sub_one_of_pos (hm t)
    rw [abs_le]
    constructor
    · linarith only [hneg,(hm t).le]
    · linarith only [hposlog,hnonneg,hlogC]
  calc
    _ ≤ ∑ t, (C*generalizedKL (p t) (m t)+(Real.log C+1)+m t) :=
      sum_le_sum (fun t _ => hterms t)
    _ = C*(∑ t, generalizedKL (p t) (m t)) +
        (Fintype.card T : ℝ)*(Real.log C+1) + ∑ t, m t := by
      simp [sum_add_distrib, ← mul_sum]
      ring
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_left hklBudget hC'.le
      have h₂ := mul_le_mul_of_nonneg_right hsize (by linarith : 0 ≤ Real.log C+1)
      nlinarith only [h₁,h₂,hmMass]

end DLP.R10

#print axioms DLP.R10.generalizedKL_le_of_potential_shift
#print axioms DLP.R10.local_absolute_log_budget
