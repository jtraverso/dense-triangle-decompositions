module

public import R08RelativeDrift
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace DLP.Round8
open Finset

/-- The conditional first absolute moment is of order the reciprocal
remaining mass. On a death outcome the relative increment is zero. -/
theorem relative_expected_absolute_increment {I : Type*} [Fintype I]
    (p L : I → ℝ) (dead : I → Prop) [DecidablePred dead]
    {R y k h C : ℝ} (hR : 1 ≤ R) (hy : -1 ≤ y) (hk : 0 < k) (hh : 0 ≤ h)
    (hscale : R*(1-h)^2 = 1)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hL : ∀ i, 0 ≤ L i)
    (hmean : (∑ i, p i*L i) ≤ C*k*h) :
    (∑ i, p i*|if dead i then 0 else (R-1)*(1+y)-R/k*L i|) ≤
      R*(2*(1+y)+C)*h := by
  have hr : 0 ≤ R := by linarith
  have hm : 0 ≤ 1+y := by linarith
  have hcoef : 0 ≤ (R-1)*(1+y) := mul_nonneg (sub_nonneg.mpr hR) hm
  have hterm (i : I) :
      |if dead i then 0 else (R-1)*(1+y)-R/k*L i| ≤ (R-1)*(1+y)+R/k*L i := by
    have hi : 0 ≤ R/k*L i := mul_nonneg (div_nonneg hr hk.le) (hL i)
    by_cases hd : dead i
    · rw [ite_eq_left hd,abs_zero]
      exact add_nonneg hcoef hi
    · rw [ite_eq_right hd]
      have hh := abs_add_le ((R-1)*(1+y)) (-(R/k*L i))
      rw [abs_of_nonneg hcoef,abs_neg,abs_of_nonneg hi] at hh
      simpa only [sub_eq_add_neg] using hh
  have hnorm : R-1 ≤ 2*R*h := by
    have heq : R-1 = R*(2*h-h^2) := by nlinarith only [hscale]
    rw [heq]
    nlinarith only [mul_nonneg hr (sq_nonneg h)]
  calc
    _ ≤ ∑ i, p i*((R-1)*(1+y)+R/k*L i) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hp i))
    _ = ∑ i, (p i*((R-1)*(1+y))+R/k*(p i*L i)) :=
      sum_congr rfl (fun i _ => by ring)
    _ = (R-1)*(1+y)+R/k*(∑ i, p i*L i) := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,hpsum,one_mul]
    _ ≤ (2*R*h)*(1+y)+R/k*(C*k*h) := add_le_add
      (mul_le_mul_of_nonneg_right hnorm hm) (mul_le_mul_of_nonneg_left hmean (by positivity))
    _ = _ := by field_simp [hk.ne'] <;> ring

end DLP.Round8

#print axioms DLP.Round8.relative_expected_absolute_increment
