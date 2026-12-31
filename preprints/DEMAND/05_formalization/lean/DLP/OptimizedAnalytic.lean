/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.Analytic

@[expose] public section
noncomputable section

namespace DLP.OptimizedAnalytic

open Analytic

/-- A rational point strictly inside the optimized first-order range. -/
def beta : ℝ := 137 / 500
def alpha : ℝ := 137 / 637

def polynomial (r : ℝ) : ℝ :=
  -250000 * r^6 - 500000 * r^5 + 1524000 * r^4 +
    363000 * r^3 - 906155 * r^2 + 137000 * r + 37924

theorem interval_0 (r : ℝ) :
    polynomial r = bernsteinSix ((r - 0) / (1 / 4))
      37924 (130897 / 3) (2187121 / 48) (1408181 / 32) (951233 / 24) (2140681 / 64) (6813439 / 256) := by
  unfold polynomial bernsteinSix
  ring

theorem interval_1 (r : ℝ) :
    polynomial r = bernsteinSix ((r - (1 / 4)) / (1 / 8))
      (6813439 / 256) (11877593 / 512) (60273277 / 3072) (32822225 / 2048) (154511533 / 12288) (231668939 / 24576) (110561071 / 16384) := by
  unfold polynomial bernsteinSix
  ring

theorem interval_2 (r : ℝ) :
    polynomial r = bernsteinSix ((r - (3 / 8)) / (1 / 16))
      (110561071 / 16384) (531711761 / 98304) (823167781 / 196608) (406668611 / 131072) (1711912189 / 786432) (749655787 / 524288) (924809479 / 1048576) := by
  unfold polynomial bernsteinSix
  ring

theorem interval_3 (r : ℝ) :
    polynomial r = bernsteinSix ((r - (7 / 16)) / (1 / 32))
      (924809479 / 1048576) (1275116863 / 2097152) (4829896357 / 12582912) (1778040815 / 8388608) (4774910773 / 50331648) (3529003229 / 100663296) (2347234711 / 67108864) := by
  unfold polynomial bernsteinSix
  ring

theorem interval_4 (r : ℝ) :
    polynomial r = bernsteinSix ((r - (15 / 32)) / (1 / 32))
      (2347234711 / 67108864) (439087613 / 12582912) (24784419 / 262144) (110785 / 512) (618721 / 1536) (62999 / 96) 979 := by
  unfold polynomial bernsteinSix
  ring

theorem interval_5 (r : ℝ) :
    polynomial r = bernsteinSix ((r - (1 / 2)) / (1 / 2))
      979 (36859 / 6) (174341 / 6) 79320 (1965217 / 12) (559923 / 2) 405769 := by
  unfold polynomial bernsteinSix
  ring

theorem polynomial_nonneg {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    0 ≤ polynomial r := by
  by_cases h0 : r ≤ (1 / 4)
  · rw [interval_0]
    apply bernsteinSix_nonneg <;> nlinarith
  ·
    by_cases h1 : r ≤ (3 / 8)
    · rw [interval_1]
      apply bernsteinSix_nonneg <;> nlinarith
    ·
      by_cases h2 : r ≤ (7 / 16)
      · rw [interval_2]
        apply bernsteinSix_nonneg <;> nlinarith
      ·
        by_cases h3 : r ≤ (15 / 32)
        · rw [interval_3]
          apply bernsteinSix_nonneg <;> nlinarith
        ·
          by_cases h4 : r ≤ (1 / 2)
          · rw [interval_4]
            apply bernsteinSix_nonneg <;> nlinarith
          · rw [interval_5]
            apply bernsteinSix_nonneg <;> nlinarith

theorem auxiliary_numerator {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    (auxiliaryAt beta r - 4) * ((1 - r^2) * (500 * r^2 + 137) * 637) =
      polynomial r := by
  have h₁ : 0 < 1 - r^2 := by
    have hp : 0 < (1-r)*(1+r) := mul_pos (by linarith) (by linarith)
    nlinarith
  have h₂ : 0 < r^2 + (137 : ℝ)/500 := by positivity
  unfold auxiliaryAt beta polynomial
  field_simp [ne_of_gt h₁, ne_of_gt h₂]
  ring

theorem auxiliary_ge_four {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    4 ≤ auxiliaryAt beta r := by
  have hp := polynomial_nonneg hr₀ hr₁.le
  have hi := auxiliary_numerator hr₀ hr₁
  have h₁ : 0 < 1-r^2 := by
    have hp' : 0 < (1-r)*(1+r) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hd : 0 < (1-r^2)*(500*r^2+137)*637 := by positivity
  have hn : 0 ≤ (auxiliaryAt beta r - 4)*((1-r^2)*(500*r^2+137)*637) := by
    rwa [hi]
  have h := (mul_nonneg_iff_of_pos_right hd).mp hn
  linarith

theorem lowerBound_ge_one {d₁ d₂ x y : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hregion : d₁ / alpha + d₂ / beta ≤ 1)
    (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) :
    1 ≤ lowerBound d₁ d₂ x y := by
  apply Analytic.lowerBound_ge_one_of_auxiliary (b := beta)
    (by norm_num [beta]) (by norm_num [beta])
    (fun r hr₀ hr₁ => auxiliary_ge_four hr₀ hr₁) hd₁ hd₂ _ hy hyx hx
  dsimp [alpha, beta] at hregion ⊢
  nlinarith

theorem lowerBound_ge_margin {d₁ d₂ x y σ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 ≤ σ)
    (hregion : d₁ / alpha + d₂ / beta ≤ 1 - σ)
    (hy : 0 < y) (hyx : y ≤ x) (hx : x < 1) :
    1 + alpha * σ ≤ lowerBound d₁ d₂ x y := by
  have hxpos : 0 < x := lt_of_lt_of_le hy hyx
  have ha : 0 ≤ alpha := by norm_num [alpha]
  have hh : 0 ≤ alpha * σ := mul_nonneg ha hσ
  have hs : (d₁ + alpha * σ) / alpha + d₂ / beta ≤ 1 := by
    dsimp [alpha, beta] at hregion ⊢
    nlinarith
  have hb := lowerBound_ge_one (add_nonneg hd₁ hh) hd₂ hs hy hyx hx
  have hm := Analytic.lowerBound_shift (d₁ := d₁) hd₂ hy hyx hx hh
  have hq : alpha * σ ≤ (alpha * σ) / x := by
    apply (le_div_iff₀ hxpos).mpr
    simpa using mul_le_mul_of_nonneg_left hx.le hh
  linarith

/-- The original DLP region embeds in the certified larger one. -/
theorem original_region_subset {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (h : d₁ / (21/100) + d₂ / (27/100) ≤ 1) :
    d₁ / alpha + d₂ / beta ≤ 1 := by
  dsimp [alpha, beta]
  nlinarith

/-- A barrier for this analytic lower bound, not a counterexample graph.
It explains why improving the first-order numerical search alone cannot
reach the conjectured 1/4 intercept. -/
theorem first_order_bound_fails :
    lowerBound (11/51) 0 ((40/51)*(47/100)^2 + 11/51) (47/147) < 1 := by
  norm_num [lowerBound]

end DLP.OptimizedAnalytic
