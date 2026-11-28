module

public import R10GibbsEntropyDifference
public import R10KLQuadratic

@[expose] public section

namespace DLP.R10
open Finset

/-- A positive feasible repair bounds the squared change in the maximizer
on the surviving columns. The reference may have different loads. -/
theorem squared_optimizer_change_le {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (m ψ y : T → ℝ) (potential : E → ℝ)
    {a B δ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hm : ∀ t, a ≤ m t ∧ m t ≤ B) (hψ : ∀ t, 0 < ψ t)
    (hy : ∀ t, 0 < y t ∧ y t ≤ B)
    (hg : ∀ t, Real.log (m t) = ∑ e, A e t*potential e)
    (hload : ∀ e, (∑ t, A e t*ψ t) = ∑ t, A e t*y t)
    (hmass : (∑ t, ψ t) = ∑ t, y t)
    (hscore : (∑ t, Real.negMulLog (ψ t)) ≤ ∑ t, Real.negMulLog (y t))
    (hrepair : ∀ t, |ψ t-m t| ≤ δ) :
    (∑ t, (y t-m t)^2) ≤ (4*B)*((Fintype.card T : ℝ)*(δ^2/a)) := by
  have hpos (t : T) : 0 < m t := ha.trans_le (hm t).1
  have hkl := (entropy_le_iff_KL_le_on_fiber A m ψ y potential hpos hg hload hmass).mp hscore
  have hrepairKL (t : T) : generalizedKL (ψ t) (m t) ≤ δ^2/a := calc
    _ ≤ (ψ t-m t)^2/(m t) := generalizedKL_le_sq_div (hψ t) (hpos t)
    _ ≤ δ^2/(m t) := by
      apply div_le_div_of_nonneg_right _ (hpos t).le
      have habs := hrepair t
      have hnon := abs_nonneg (ψ t-m t)
      have hs := mul_le_mul habs habs hnon hδ
      rw [← sq, sq_abs, ← sq] at hs
      exact hs
    _ ≤ δ^2/a := div_le_div_of_nonneg_left (sq_nonneg _) ha (hm t).1
  calc
    _ ≤ ∑ t, (4*B)*generalizedKL (y t) (m t) :=
      sum_le_sum (fun t _ =>
        sq_sub_le_four_mul_generalizedKL (hy t).1 (hpos t) (hy t).2 (hm t).2)
    _ = (4*B)*(∑ t, generalizedKL (y t) (m t)) := (mul_sum ..).symm
    _ ≤ (4*B)*(∑ t, generalizedKL (ψ t) (m t)) :=
      mul_le_mul_of_nonneg_left hkl (by positivity)
    _ ≤ (4*B)*(∑ _ : T, δ^2/a) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun t _ => hrepairKL t)) (by positivity)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

/-- In normalized entropy the change in total mass cancels the shift
from normalized Gibbs potentials to unscaled log weights. -/
theorem normalized_gibbs_entropy_difference {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (m x : T → ℝ) (p : E → ℝ) {n : ℝ}
    (hn : 0 < n) (hm : ∀ t, 0 < m t)
    (hcolumn : ∀ t, ∑ e, A e t = 3)
    (hg : ∀ t, Real.log (n*m t) = ∑ e, A e t*p e) :
    (∑ t, (Real.negMulLog (x t)-x t*Real.log n))-
        (∑ t, (Real.negMulLog (m t)-m t*Real.log n)) =
      (∑ e, p e*((∑ t, A e t*m t)-(∑ t, A e t*x t)))+
      ((∑ t, m t)-(∑ t, x t))-(∑ t, generalizedKL (x t) (m t)) := by
  let q (e : E) := p e-Real.log n/3
  let Δ (e : E) := (∑ t, A e t*m t)-(∑ t, A e t*x t)
  have hq (t : T) : Real.log (m t) = ∑ e, A e t*q e := by
    have h := hg t
    rw [Real.log_mul hn.ne' (hm t).ne'] at h
    simp only [q,mul_sub,sum_sub_distrib,← sum_mul,hcolumn]
    linarith only [h]
  have h := gibbs_entropy_difference A m x q hm hq
  change _ = (∑ e, q e*Δ e)+_ - _ at h
  have hmass : (∑ e, Δ e) = ((∑ t, m t)-(∑ t, x t))*3 := by
    have hd := incidence_pairing A (fun t => m t-x t) (fun _ => 1)
    simpa only [Δ,mul_sub,mul_one,one_mul,hcolumn,← sum_mul,sum_sub_distrib] using hd
  have hpot : (∑ e, q e*Δ e) =
      (∑ e, p e*Δ e)-((∑ t, m t)-(∑ t, x t))*Real.log n := by
    simp only [q,sub_mul,sum_sub_distrib,← mul_sum,hmass]
    ring
  rw [hpot] at h
  simp only [sum_sub_distrib,← sum_mul]
  change _ = (∑ e, p e*Δ e)+_ - _
  linarith only [h]

end DLP.R10

#print axioms DLP.R10.squared_optimizer_change_le
#print axioms DLP.R10.normalized_gibbs_entropy_difference
