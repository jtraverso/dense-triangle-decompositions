/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.Imported.Farkas
public import DLP.Incidence

@[expose] public section

/-!
# Quantitative duality and robust demands

These finite-dimensional statements contain no graph-specific assumptions.  They convert a
quantitative dual margin into an entire box of feasible nonnegative edge demands.  The
complex-specific margin is established separately by the discharging argument.
-/

open Finset

namespace DLP.Robust

noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T]

/-- The dual inequalities associated to a finite incidence system. -/
def Covered (inc : E → T → Prop) (y : E → ℝ) : Prop :=
  ∀ t, 0 ≤ Incidence.load (fun t e => inc e t) y t

/-- Total absolute value of negative coordinates. -/
def negativeMass (y : E → ℝ) : ℝ := ∑ e, max (-y e) 0

/-- The finite `ℓ¹` norm, kept as an explicit sum for use with Farkas. -/
def absoluteMass (y : E → ℝ) : ℝ := ∑ e, |y e|

lemma abs_eq_self_add_twice_negative (a : ℝ) :
    |a| = a + 2 * max (-a) 0 := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha, max_eq_right (by linarith : -a ≤ 0)]
    ring
  · have ha' : a < 0 := lt_of_not_ge ha
    rw [abs_of_neg ha', max_eq_left (by linarith : 0 ≤ -a)]
    ring

lemma absoluteMass_eq (y : E → ℝ) :
    absoluteMass y = (∑ e, y e) + 2 * negativeMass y := by
  simp only [absoluteMass, negativeMass, abs_eq_self_add_twice_negative,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- A surplus of `h` times the negative mass controls the entire absolute mass. -/
theorem absolute_margin_of_negative_margin (h : ℝ) (hh : 0 ≤ h) (y : E → ℝ)
    (hmargin : h * negativeMass y ≤ ∑ e, y e) :
    (h / (2 + h)) * absoluteMass y ≤ ∑ e, y e := by
  have hden : 0 < 2 + h := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden, absoluteMass_eq]
  nlinarith

lemma demand_mul_lower_bound (θ b y : ℝ) (hb : |b - 1| ≤ θ) :
    y - θ * |y| ≤ b * y := by
  have hbounds := abs_le.mp hb
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy]
    nlinarith [mul_nonneg (by linarith : 0 ≤ b - 1 + θ) hy]
  · have hy' : y < 0 := lt_of_not_ge hy
    rw [abs_of_neg hy']
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + θ - b) (neg_nonneg.mpr hy'.le)]

/-- Farkas with a quantitative dual margin: every demand in a box around one is feasible. -/
theorem cover_of_absolute_margin (inc : E → T → Prop) (θ : ℝ)
    (hdual : ∀ y : E → ℝ, Covered inc y →
      θ * absoluteMass y ≤ ∑ e, y e)
    (b : E → ℝ) (hb : ∀ e, |b e - 1| ≤ θ) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ e, Incidence.load inc w e = b e := by
  classical
  let A : T → E → ℝ := fun t e => if inc e t then 1 else 0
  have hF : ∀ y : E → ℝ, (∀ t, 0 ≤ ∑ e, A t e * y e) →
      0 ≤ ∑ e, b e * y e := by
    intro y hy
    have hcov : Covered inc y := by
      intro t
      simpa only [A, Incidence.load, ite_mul, one_mul, zero_mul] using hy t
    have hm := hdual y hcov
    calc
      0 ≤ (∑ e, y e) - θ * absoluteMass y := sub_nonneg.mpr hm
      _ = ∑ e, (y e - θ * |y e|) := by
        simp only [absoluteMass, Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ ∑ e, b e * y e := Finset.sum_le_sum fun e _ =>
        demand_mul_lower_bound θ (b e) (y e) (hb e)
  obtain ⟨w, hw, hload⟩ := NashWilliams.Frac.farkas A b hF
  refine ⟨w, hw, fun e => ?_⟩
  have he := congrFun hload e
  simpa [A, Incidence.load, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_ite] using he

/-- The same robust-cover theorem in the form naturally supplied by discharging. -/
theorem cover_of_negative_margin (inc : E → T → Prop) (h : ℝ) (hh : 0 ≤ h)
    (hdual : ∀ y : E → ℝ, Covered inc y →
      h * negativeMass y ≤ ∑ e, y e)
    (b : E → ℝ) (hb : ∀ e, |b e - 1| ≤ h / (2 + h)) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ e, Incidence.load inc w e = b e := by
  apply cover_of_absolute_margin inc (h / (2 + h)) _ b hb
  intro y hy
  exact absolute_margin_of_negative_margin h hh y (hdual y hy)

/-- The exact rational demand radius resulting from a DLP slack of `σ`. -/
lemma dlp_radius (σ : ℝ) :
    ((21 / 100 : ℝ) * σ) / (2 + (21 / 100 : ℝ) * σ) =
      21 * σ / (200 + 21 * σ) := by
  field_simp
  <;> ring

end

end DLP.Robust
