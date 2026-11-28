module

public import Mathlib

@[expose] public section

/-!
# The analytic inequality for first-order simplicial triangle discharging

This file formalizes the numerical estimate in Delcourt--Lesgourgues--Postle,
arXiv:2611.28360v1, Proposition 3.4, and its quantitative interior margin.
The final univariate estimate is checked by three exact rational Bernstein
certificates, rather than the calculus argument in the article.
-/

namespace DLP.Analytic

noncomputable section

/-- The lower bound in DLP Proposition 3.3, using `max z 0` for the positive part. -/
def lowerBound (d₁ d₂ x y : ℝ) : ℝ :=
  (1 / (2 * (1 + d₂ - x)) + 1 / (2 * y) - 1 / (2 * x)) *
      max (x - d₂ - d₁) 0 +
    (1 / (2 * (1 + d₂ - y))) * max (y - d₂ - d₁) 0 +
    (1 - d₂ - 2 * d₁) / (2 * x)

/-- The rational function remaining after the Engel inequality. -/
def auxiliary (r : ℝ) : ℝ :=
  r ^ 2 / (1 - r ^ 2) + 1 / (r ^ 2 + 27 / 100) +
    (r + 1) ^ 2 / (1 + 27 / 100)

/-- The same rational function with a variable numerical intercept. -/
def auxiliaryAt (b r : ℝ) : ℝ :=
  r ^ 2 / (1 - r ^ 2) + 1 / (r ^ 2 + b) + (r + 1) ^ 2 / (1 + b)

/-- Exact numerator of `(auxiliary r - 4)` after positive denominators are cleared. -/
def certificatePolynomial (r : ℝ) : ℝ :=
  -10000 * r ^ 6 - 20000 * r ^ 5 + 60800 * r ^ 4 +
    14600 * r ^ 3 - 36355 * r ^ 2 + 5400 * r + 1684

/-- Degree-six Bernstein form, with the binomial coefficients written explicitly. -/
def bernsteinSix (t c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) : ℝ :=
  c₀ * (1 - t) ^ 6 + 6 * c₁ * t * (1 - t) ^ 5 +
    15 * c₂ * t ^ 2 * (1 - t) ^ 4 +
    20 * c₃ * t ^ 3 * (1 - t) ^ 3 +
    15 * c₄ * t ^ 4 * (1 - t) ^ 2 +
    6 * c₅ * t ^ 5 * (1 - t) + c₆ * t ^ 6

theorem bernsteinSix_nonneg {t c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄) (h₅ : 0 ≤ c₅) (h₆ : 0 ≤ c₆) :
    0 ≤ bernsteinSix t c₀ c₁ c₂ c₃ c₄ c₅ c₆ := by
  have htail : 0 ≤ 1 - t := by linarith
  unfold bernsteinSix
  positivity

theorem certificate_first_interval (r : ℝ) :
    certificatePolynomial r - 1 =
      bernsteinSix (10 * r / 3)
        1683 1953 (200487 / 100) (46458 / 25)
        (391473 / 250) (60243 / 50) (21546 / 25) := by
  unfold certificatePolynomial bernsteinSix
  ring

theorem certificate_middle_interval (r : ℝ) :
    certificatePolynomial r - 1 =
      bernsteinSix (5 * r - 3 / 2)
        (21546 / 25) (15829 / 25) (154682 / 375) (5637 / 25)
        (7474 / 75) (187 / 3) 138 := by
  unfold certificatePolynomial bernsteinSix
  ring

theorem certificate_last_interval (r : ℝ) :
    certificatePolynomial r - 1 =
      bernsteinSix (2 * r - 1)
        138 (1963 / 6) (2445 / 2) (6413 / 2)
        (78605 / 12) (66923 / 6) 16128 := by
  unfold certificatePolynomial bernsteinSix
  ring

/-- All 21 rational Bernstein coefficients are strictly positive.
We record the weaker, convenient uniform lower bound one. -/
theorem certificatePolynomial_ge_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    1 ≤ certificatePolynomial r := by
  have hnonneg : 0 ≤ certificatePolynomial r - 1 := by
    by_cases hfirst : r ≤ 3 / 10
    · rw [certificate_first_interval]
      apply bernsteinSix_nonneg <;> nlinarith
    · by_cases hmiddle : r ≤ 1 / 2
      · rw [certificate_middle_interval]
        apply bernsteinSix_nonneg <;> nlinarith
      · rw [certificate_last_interval]
        apply bernsteinSix_nonneg <;> nlinarith
  linarith

theorem auxiliary_numerator {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (auxiliary r - 4) * ((1 - r ^ 2) * (100 * r ^ 2 + 27) * 127) =
      certificatePolynomial r := by
  have h₁ : 0 < 1 - r ^ 2 := by
    have hp : 0 < (1 - r) * (1 + r) := mul_pos (by linarith) (by linarith)
    nlinarith
  have h₂ : 0 < r ^ 2 + (27 : ℝ) / 100 := by positivity
  unfold auxiliary certificatePolynomial
  field_simp [ne_of_gt h₁, ne_of_gt h₂]
  ring

theorem auxiliary_ge_four {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    4 ≤ auxiliary r := by
  have hpoly := certificatePolynomial_ge_one hr₀ (le_of_lt hr₁)
  have hidentity := auxiliary_numerator hr₀ hr₁
  have hfirst : 0 < 1 - r ^ 2 := by
    have hp : 0 < (1 - r) * (1 + r) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hden : 0 < (1 - r ^ 2) * (100 * r ^ 2 + 27) * 127 := by positivity
  have hprod : 0 ≤ (auxiliary r - 4) *
      ((1 - r ^ 2) * (100 * r ^ 2 + 27) * 127) := by
    rw [hidentity]
    linarith
  have hsub : 0 ≤ auxiliary r - 4 := (mul_nonneg_iff_of_pos_right hden).mp hprod
  linarith

/-- The two-variable Engel inequality with one numerator normalized to one. -/
theorem engel_two {r u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (r + 1) ^ 2 / (u + v) ≤ r ^ 2 / u + 1 / v := by
  have huv : 0 < u + v := by positivity
  have hidentity : r ^ 2 / u + 1 / v - (r + 1) ^ 2 / (u + v) =
      (r * v - u) ^ 2 / (u * v * (u + v)) := by
    field_simp [ne_of_gt hu, ne_of_gt hv, ne_of_gt huv]
    ring
  have hnonneg : 0 ≤ (r * v - u) ^ 2 / (u * v * (u + v)) := by positivity
  linarith

/-- A larger deficiency in the graph can only lower the first-order bound.
The last summand supplies an explicit decrement `h / x`. -/
theorem lowerBound_shift {d₁ d₂ x y h : ℝ}
    (hd₂ : 0 ≤ d₂) (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) (hh : 0 ≤ h) :
    lowerBound (d₁ + h) d₂ x y + h / x ≤ lowerBound d₁ d₂ x y := by
  have hxpos : 0 < x := lt_of_lt_of_le hy hyx
  have hdx : 0 < 1 + d₂ - x := by linarith
  have hdy : 0 < 1 + d₂ - y := by linarith
  have hrecip : 1 / (2 * x) ≤ 1 / (2 * y) := by
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hcoef : 0 ≤ 1 / (2 * (1 + d₂ - x)) + 1 / (2 * y) -
      1 / (2 * x) := by
    have : 0 < 1 / (2 * (1 + d₂ - x)) := by positivity
    linarith
  have hpx : max (x - d₂ - (d₁ + h)) 0 ≤ max (x - d₂ - d₁) 0 := by
    exact max_le_max (by linarith) le_rfl
  have hpy : max (y - d₂ - (d₁ + h)) 0 ≤ max (y - d₂ - d₁) 0 := by
    exact max_le_max (by linarith) le_rfl
  have hterm₁ := mul_le_mul_of_nonneg_left hpx hcoef
  have hterm₂ := mul_le_mul_of_nonneg_left hpy
    (show 0 ≤ 1 / (2 * (1 + d₂ - y)) by positivity)
  have hlast : (1 - d₂ - 2 * (d₁ + h)) / (2 * x) + h / x =
      (1 - d₂ - 2 * d₁) / (2 * x) := by
    field_simp [ne_of_gt hxpos]
    ring
  unfold lowerBound
  linarith

/-- Parameterized first-order reduction: the analytic certificate is the only
place where the numerical intercept is chosen. -/
theorem lowerBound_ge_one_of_auxiliary {b d₁ d₂ x y : ℝ}
    (hb : 0 < b) (hb3 : 3 * b ≤ 1)
    (haux : ∀ r : ℝ, 0 ≤ r → r < 1 → 4 ≤ auxiliaryAt b r)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hdomain : (1 + b) * d₁ + d₂ ≤ b)
    (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) :
    1 ≤ lowerBound d₁ d₂ x y := by
  have hxpos : 0 < x := lt_of_lt_of_le hy hyx
  have hd₁bound : d₁ < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 1 + b by linarith)).mp
    nlinarith
  let a : ℝ := 1 - d₁
  let d : ℝ := d₁ + d₂
  have ha : 0 < a := by dsimp [a]; linarith
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hdbound : d ≤ (b) * a := by
    dsimp [d, a]
    nlinarith
  have hthree : 3 * d ≤ a := by
    have h := mul_le_mul_of_nonneg_right hb3 ha.le
    nlinarith
  have hdx : 0 < 1 + d₂ - x := by linarith
  have hdy : 0 < 1 + d₂ - y := by linarith
  have hxrel : x - d₂ - d₁ = x - d := by dsimp [d]; ring
  have hyrel : y - d₂ - d₁ = y - d := by dsimp [d]; ring
  by_cases hsmall : x ≤ d
  · have hmaxx : max (x - d₂ - d₁) 0 = 0 := by
      rw [hxrel]
      exact max_eq_right (by linarith)
    have hmaxy : max (y - d₂ - d₁) 0 = 0 := by
      rw [hyrel]
      exact max_eq_right (by linarith)
    unfold lowerBound
    rw [hmaxx, hmaxy]
    simp only [mul_zero, zero_add]
    apply (le_div_iff₀ (show 0 < 2 * x by positivity)).2
    dsimp [a, d] at hthree hsmall
    linarith
  · have hdle : d ≤ x := by linarith
    let v : ℝ := a - max (y - d) 0
    have hv : 0 < v := by
      by_cases hyd : y ≤ d
      · dsimp [v]
        rw [max_eq_right (show y - d ≤ 0 by linarith)]
        simpa using ha
      · dsimp [v]
        rw [max_eq_left (show 0 ≤ y - d by linarith)]
        dsimp [a, d]
        linarith
    have hyv : y + v ≤ a + d := by
      have hm : y - d ≤ max (y - d) 0 := le_max_left _ _
      dsimp [v]
      linarith
    have hpositive_identity : 1 + max (y - d) 0 / (1 + d₂ - y) = a / v := by
      by_cases hyd : y ≤ d
      · have hmax : max (y - d) 0 = 0 := max_eq_right (by linarith)
        dsimp [v]
        rw [hmax]
        field_simp [ne_of_gt ha]
        ring
      · have hmax : max (y - d) 0 = y - d := max_eq_left (by linarith)
        have hav : a - (y - d) = 1 + d₂ - y := by dsimp [a, d]; ring
        dsimp [v]
        rw [hmax, hav]
        dsimp [a, d]
        field_simp [ne_of_gt hdy]
        ring
    have hshape : 2 * lowerBound d₁ d₂ x y + 2 =
        (x - d) / (1 + d₂ - x) + (x - d) / y + a / v + a / x := by
      rw [← hpositive_identity]
      unfold lowerBound
      rw [hxrel, hyrel, max_eq_left (show 0 ≤ x - d by linarith)]
      dsimp [a, d]
      field_simp [ne_of_gt hxpos, ne_of_gt hy, ne_of_gt hdx, ne_of_gt hdy]
      ring
    let r : ℝ := Real.sqrt ((x - d) / a)
    have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
    have hrsq : r ^ 2 = (x - d) / a := by
      exact Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt ha))
    have hrrelation : a * r ^ 2 = x - d := by
      rw [hrsq]
      field_simp [ne_of_gt ha]
    have hrpow : r ^ 2 < 1 := by
      rw [hrsq]
      apply (div_lt_one ha).2
      dsimp [a, d]
      linarith
    have hr₁ : r < 1 := by nlinarith [sq_nonneg (r - 1)]
    have hrden : 0 < 1 - r ^ 2 := by linarith
    have hden_identity : 1 + d₂ - x = a * (1 - r ^ 2) := by
      dsimp [a, d] at hrrelation ⊢
      nlinarith
    have hfirst_identity : (x - d) / (1 + d₂ - x) = r ^ 2 / (1 - r ^ 2) := by
      rw [← hrrelation, hden_identity]
      field_simp [ne_of_gt ha, ne_of_gt hrden]
    have hengel := engel_two (r := r) hy hv
    have hscaled_engel : a * (r + 1) ^ 2 / (y + v) ≤
        (x - d) / y + a / v := by
      have hm := mul_le_mul_of_nonneg_left hengel (le_of_lt ha)
      rw [← hrrelation]
      convert hm using 1 <;> ring
    have hden_compare : a * (r + 1) ^ 2 / (a + d) ≤
        a * (r + 1) ^ 2 / (y + v) := by
      apply (div_le_div_iff₀ (show 0 < a + d by positivity)
        (show 0 < y + v by positivity)).2
      exact mul_le_mul_of_nonneg_left hyv (by positivity)
    have hbase_compare : 1 / (1 + b) ≤ a / (a + d) := by
      apply (div_le_div_iff₀ (show 0 < 1 + b by linarith) (show 0 < a + d by positivity)).2
      nlinarith
    have hlast_compare : (r + 1) ^ 2 / (1 + b) ≤
        a * (r + 1) ^ 2 / (a + d) := by
      have hm := mul_le_mul_of_nonneg_left hbase_compare (sq_nonneg (r + 1))
      convert hm using 1 <;> ring
    have hcombined : (r + 1) ^ 2 / (1 + b) ≤
        (x - d) / y + a / v := le_trans hlast_compare (le_trans hden_compare hscaled_engel)
    have hx_bound : x ≤ a * (r ^ 2 + b) := by nlinarith only [hrrelation, hdbound]
    have hmiddle_compare : 1 / (r ^ 2 + b) ≤ a / x := by
      apply (div_le_div_iff₀ (show 0 < r ^ 2 + b by positivity) hxpos).2
      simpa only [one_mul] using hx_bound
    have hcompare : auxiliaryAt b r ≤ 2 * lowerBound d₁ d₂ x y + 2 := by
      rw [hshape, hfirst_identity]
      unfold auxiliaryAt
      linarith only [hcombined, hmiddle_compare]
    have hfour := haux r hr₀ hr₁
    linarith only [hcompare, hfour]

/-- DLP Proposition 3.4, retained as a specialization of the shared reduction. -/
theorem lowerBound_ge_one {d₁ d₂ x y : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hdomain : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1)
    (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) :
    1 ≤ lowerBound d₁ d₂ x y := by
  apply lowerBound_ge_one_of_auxiliary (b := 27 / 100) (by norm_num) (by norm_num)
    (fun r hr₀ hr₁ => auxiliary_ge_four hr₀ hr₁) hd₁ hd₂ _ hy hyx hx
  nlinarith

/-- An explicit uniform improvement throughout the interior of the DLP domain. -/
theorem lowerBound_ge_margin {d₁ d₂ x y σ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 ≤ σ)
    (hdomain : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1 - σ)
    (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) :
    1 + (21 / 100) * σ ≤ lowerBound d₁ d₂ x y := by
  have hxpos : 0 < x := lt_of_lt_of_le hy hyx
  have hh : 0 ≤ (21 / 100 : ℝ) * σ := by positivity
  have hshifted : (d₁ + (21 / 100) * σ) / (21 / 100) + d₂ / (27 / 100) ≤ 1 := by
    nlinarith
  have hbase := lowerBound_ge_one (show 0 ≤ d₁ + (21 / 100) * σ by positivity)
    hd₂ hshifted hy hyx hx
  have hshift := lowerBound_shift (d₁ := d₁) hd₂ hy hyx hx hh
  have hquotient : (21 / 100 : ℝ) * σ ≤ ((21 / 100) * σ) / x := by
    apply (le_div_iff₀ hxpos).2
    simpa using mul_le_mul_of_nonneg_left (le_of_lt hx) hh
  linarith

end

end DLP.Analytic
