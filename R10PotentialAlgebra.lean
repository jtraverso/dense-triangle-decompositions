module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite potential algebra for the entropy proof. -/

open scoped BigOperators
namespace DLP.R10

noncomputable section

/-- The local reconstruction inequality for a triangle in a link graph. -/
theorem pair_sum_reconstruct (a b c : ℝ) :
    2 * |a| ≤ |a+b| + |a+c| + |b+c| := by
  have h₁ := abs_add_le (a+b) (a+c)
  have h₂ := abs_add_le ((a+b)+(a+c)) (-(b+c))
  rw [show (a+b)+(a+c)+(-(b+c)) = 2*a by ring, abs_mul,
    show |(2:ℝ)| = 2 by norm_num, abs_neg] at h₂
  linarith

/-- The DLP optimized intercepts imply the stated uniform link margin. -/
theorem link_density_budget (d₁ d₂ σ : ℝ) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hσ : 0 ≤ σ)
    (hregion : d₁ / (137/637) + d₂ / (137/500) ≤ 1-σ) :
    2*d₁+d₂ ≤ 9/20 := by
  have h := mul_le_mul_of_nonneg_left hregion (by norm_num : (0:ℝ) ≤ 9/20)
  have hA := mul_nonneg h₁ (by norm_num : (0:ℝ) ≤ (9/20)/(137/637)-2)
  have hB := mul_nonneg h₂ (by norm_num : (0:ℝ) ≤ (9/20)/(137/500)-1)
  linarith

/-- Half of the available slack still realizes the common demand radius. -/
theorem demand_radius_budget (σ : ℝ) (hp : 0 < σ) (h₁ : σ ≤ 1) :
    σ/20 ≤ ((137/637)*σ/2) / (2+(137/637)*σ/2) := by
  have hden : 0 < (2+(137/637:ℝ)*σ/2) := by positivity
  apply (le_div_iff₀ hden).2
  have hlin : 2+(137/637:ℝ)*σ/2 ≤ 10*(137/637:ℝ) := by linarith
  calc
    σ/20*(2+(137/637)*σ/2) ≤ σ/20*(10*(137/637)) :=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = (137/637)*σ/2 := by ring

/-- Saturation at 2 gives the cap 12/sigma for scaled weights. -/
theorem demand_cap_budget (σ : ℝ) (hp : 0 < σ) :
    ((2+(21/20))*(21/20)) / (2*((137/500)*σ/2)) ≤ 12/σ := by
  have hden : 0 < 2*((137/500:ℝ)*σ/2) := by positivity
  apply (div_le_div_iff₀ hden hp).2
  have h := mul_le_mul_of_nonneg_right
    (by norm_num : (2+(21/20:ℝ))*(21/20) ≤ 12*(137/500:ℝ)) hp.le
  convert h using 1 <;> ring

/-- Transpose identity underlying the global L1 potential estimate. -/
theorem incidence_pairing {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (w : T → ℝ) (potential : E → ℝ) :
    (∑ e, potential e * (∑ t, A e t * w t)) =
      ∑ t, w t * (∑ e, A e t * potential e) := by
  calc
    _ = ∑ e, ∑ t, potential e * (A e t * w t) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
    _ = ∑ t, ∑ e, potential e * (A e t * w t) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring

/-- The difference of the two bounded nonnegative covers is a signed repair. -/
theorem paired_cover_repair {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (p m : T → ℝ) (z : E → ℝ) (r : ℝ)
    (hr : r ≠ 0)
    (hp : ∀ e, ∑ t, A e t * p t = 1+r*z e)
    (hm : ∀ e, ∑ t, A e t * m t = 1-r*z e) :
    ∀ e, (∑ t, A e t * ((p t-m t)/(2*r))) = z e := by
  intro e
  calc
    _ = ((∑ t, A e t * p t) - (∑ t, A e t * m t))/(2*r) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = z e := by rw [hp, hm]; field_simp [hr] <;> ring

end
end DLP.R10

#print axioms DLP.R10.pair_sum_reconstruct
#print axioms DLP.R10.link_density_budget
#print axioms DLP.R10.demand_radius_budget
#print axioms DLP.R10.demand_cap_budget
#print axioms DLP.R10.incidence_pairing
#print axioms DLP.R10.paired_cover_repair

