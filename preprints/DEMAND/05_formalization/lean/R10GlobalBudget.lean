module

public import R10LogBudget
public import R10PotentialNorm

@[expose] public section

namespace DLP.R10
open Finset

/-- The global part of R10's Gibbs estimates. The inputs are expressed in
normalized face coordinates, so the reference weight for KL is one.
The repair bound must be for the same edge indexing as the potentials. -/
theorem global_gibbs_budgets {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (p m : T → ℝ) (potential : E → ℝ) {C R : ℝ}
    (hC : 1 ≤ C) (hR : 0 ≤ R) (hp : ∀ t, 1/C ≤ p t ∧ p t ≤ C)
    (hm : ∀ t, 0 < m t) (hmass : ∑ t, m t = ∑ t, p t)
    (hcard : (Fintype.card T : ℝ) ≤ ∑ t, p t)
    (hg : ∀ t, Real.log (m t) = ∑ e, A e t*potential e)
    (hload : ∀ e, ∑ t, A e t*p t = ∑ t, A e t*m t)
    (repair : ∀ z : E → ℝ, (∀ e, |z e| ≤ 1) →
      ∃ w : T → ℝ, (∀ t, |w t| ≤ R) ∧ (∀ e, ∑ t, A e t*w t = z e)) :
    (∑ t, |Real.log (m t)|) ≤ ((C+1)*(Real.log C+1)+1)*∑ t, p t ∧
    (∑ e, |potential e|) ≤ R*(((C+1)*(Real.log C+1)+1)*∑ t, p t) := by
  have hCpos : 0 < C := by linarith
  have hp' (t : T) : 0 < p t := (by positivity : 0 < 1/C).trans_le (hp t).1
  have hkl : (∑ t, generalizedKL (p t) (m t)) ≤ ∑ t, generalizedKL (p t) 1 := by
    simpa only [one_mul, div_one] using generalizedKL_le_constant_reference A p m potential
      (n := 1) (by norm_num) hp' hm (by simpa only [one_mul] using hg) hload
  have hl := global_absolute_log_budget p m hC hp hm hmass hcard hkl
  have hpot := potential_l1_of_bounded_repair A potential (fun t => Real.log (m t)) R hg repair
  exact ⟨hl, hpot.trans (mul_le_mul_of_nonneg_left hl hR)⟩

end DLP.R10

#print axioms DLP.R10.global_gibbs_budgets
