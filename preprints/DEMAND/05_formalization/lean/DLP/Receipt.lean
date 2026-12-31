module

public import DLP.LocalCounts
public import DLP.Discharging
public import DLP.Analytic

@[expose] public section

/-!
# The receipt estimate

Proposition 3.3 of Delcourt--Lesgourgues--Postle, with the proportional
first-order rule and an arbitrary prescribed family of triangles.
-/

open Finset
open scoped Classical

noncomputable section

namespace DLP.FirstOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

def base (C : Complex V) (φ : Sym2 V → ℝ) (u : V) : ℝ :=
  1 / (2 * C.redDegree φ u)

def opposite (C : Complex V) (φ : Sym2 V → ℝ) (d₂ : ℝ) (u : V) : ℝ :=
  1 / (2 * ((1 + d₂) * C.order - C.redDegree φ u))

def leftCoefficient (C : Complex V) (φ : Sym2 V → ℝ) (d₂ : ℝ) (u v : V) : ℝ :=
  opposite C φ d₂ u + base C φ v - base C φ u

def receiptAt (C : Complex V) (φ : Sym2 V → ℝ) (u v w : V) : ℝ :=
  trans C φ u w v + trans C φ v w u

lemma base_nonneg (C : Complex V) (φ : Sym2 V → ℝ) (u : V) :
    0 ≤ base C φ u := by
  exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (C.redDegree_nonneg φ u))

lemma opposite_pos (C : Complex V) (φ : Sym2 V → ℝ)
    {d₂ : ℝ} (hd₂ : 0 ≤ d₂) (u : V) : 0 < opposite C φ d₂ u := by
  have hn := C.order_nonneg
  have hdu := C.redDegree_lt_order φ u
  unfold opposite
  apply one_div_pos.mpr
  nlinarith

lemma base_antitone (C : Complex V) (φ : Sym2 V → ℝ)
    {u v : V} (hv : 0 < C.redDegree φ v)
    (hvu : C.redDegree φ v ≤ C.redDegree φ u) : base C φ u ≤ base C φ v := by
  exact one_div_le_one_div_of_le (by positivity : 0 < 2 * C.redDegree φ v)
    (by linarith)

lemma leftCoefficient_nonneg (C : Complex V) (φ : Sym2 V → ℝ)
    {d₂ : ℝ} (hd₂ : 0 ≤ d₂) {u v : V} (hv : 0 < C.redDegree φ v)
    (hvu : C.redDegree φ v ≤ C.redDegree φ u) :
    0 ≤ leftCoefficient C φ d₂ u v := by
  have ho := opposite_pos C φ hd₂ u
  have hb := base_antitone C φ hv hvu
  unfold leftCoefficient
  linarith

lemma opposite_le_base_neighbor (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hc : C.Covered φ)
    {u w : V} (huw : C.graph.Adj u w) (hr : φ s(u, w) < 0) :
    opposite C φ d₂ u ≤ base C φ w := by
  have hdw : 0 < C.redDegree φ w := by
    apply C.redDegree_pos φ huw.symm
    simpa only [Sym2.eq_swap] using hr
  have hb := C.redDegree_add_le φ hd hc huw hr
  exact one_div_le_one_div_of_le (by positivity : 0 < 2 * C.redDegree φ w)
    (by linarith)

lemma receiptAt_comm (C : Complex V) (φ : Sym2 V → ℝ) (u v w : V) :
    receiptAt C φ u v w = receiptAt C φ v u w := by
  simp only [receiptAt, add_comm]

lemma receiptAt_redLeft (C : Complex V) (φ : Sym2 V → ℝ) (hc : C.Covered φ)
    {u v w : V} (ht : C.Tri u v w) (hr : φ s(u, v) < 0)
    (hu : φ s(u, w) < 0) :
    receiptAt C φ u v w = (-φ s(u, v)) * (base C φ v + base C φ w) := by
  have hv : 0 ≤ φ s(v, w) := by have := hc u v w ht; linarith
  have ht₁ := (C.tri_swap_right u v w).mp ht
  have ht₂ := (C.tri_swap_right v u w).mp ((C.tri_swap_left u v w).mp ht)
  have hs₁ : φ s(v, u) = φ s(u, v) := congrArg φ Sym2.eq_swap
  have hs₂ : φ s(w, u) = φ s(u, w) := congrArg φ Sym2.eq_swap
  simp only [receiptAt, trans, ht₁, ht₂, ite_true,
    hs₁, hs₂, amount, hv, hr, hu, not_le.mpr hu, false_and, and_self,
    ite_false, zero_add, base]

lemma receiptAt_blueBoth (C : Complex V) (φ : Sym2 V → ℝ)
    {u v w : V} (ht : C.Tri u v w) (hr : φ s(u, v) < 0)
    (hu : 0 ≤ φ s(u, w)) (hv : 0 ≤ φ s(v, w)) :
    receiptAt C φ u v w = φ s(u, w) * base C φ u + φ s(v, w) * base C φ v := by
  have ht₁ := (C.tri_swap_right u v w).mp ht
  have ht₂ := (C.tri_swap_right v u w).mp ((C.tri_swap_left u v w).mp ht)
  have hs₁ : φ s(v, u) = φ s(u, v) := congrArg φ Sym2.eq_swap
  have hs₂ : φ s(w, u) = φ s(u, w) := congrArg φ Sym2.eq_swap
  have hs₃ : φ s(w, v) = φ s(v, w) := congrArg φ Sym2.eq_swap
  simp only [receiptAt, trans, ht₁, ht₂, ite_true, hs₁, hs₂, hs₃, amount,
    hu, hv, hr, and_self, not_lt.mpr hu, not_lt.mpr hv, ite_false, base]

lemma receiptAt_redLeft_lower (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hc : C.Covered φ)
    {u v w : V} (ht : C.Tri u v w) (hr : φ s(u, v) < 0)
    (hu : φ s(u, w) < 0) :
    (-φ s(u, v)) * (opposite C φ d₂ u + base C φ v) ≤ receiptAt C φ u v w := by
  rw [receiptAt_redLeft C φ hc ht hr hu]
  apply mul_le_mul_of_nonneg_left _ (neg_nonneg.mpr hr.le)
  have h := opposite_le_base_neighbor C φ hd hc (C.tri_adj ht).2.1 hu
  linarith

lemma receiptAt_blueBoth_lower (C : Complex V) (φ : Sym2 V → ℝ)
    (hc : C.Covered φ) {u v w : V} (ht : C.Tri u v w)
    (hr : φ s(u, v) < 0) (hu : 0 ≤ φ s(u, w)) (hv : 0 ≤ φ s(v, w))
    (hvu : C.redDegree φ v ≤ C.redDegree φ u) :
    (-φ s(u, v)) * base C φ u ≤ receiptAt C φ u v w := by
  rw [receiptAt_blueBoth C φ ht hr hu hv]
  have hvd : 0 < C.redDegree φ v := by
    apply C.redDegree_pos φ (C.tri_adj ht).1.symm
    simpa only [Sym2.eq_swap] using hr
  have hb := base_antitone C φ hvd hvu
  have hmul := mul_le_mul_of_nonneg_left hb hv
  have hcov := hc u v w ht
  have hc' := mul_le_mul_of_nonneg_right
    (by linarith : -φ s(u, v) ≤ φ s(u, w) + φ s(v, w)) (base_nonneg C φ u)
  nlinarith

/-- A pointwise lower bound expressed as three finite-set indicators.  This
form makes summation exact and avoids any subtraction of natural numbers. -/
lemma receiptAt_lower (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hc : C.Covered φ)
    {u v : V} (hr : φ s(u, v) < 0)
    (hvu : C.redDegree φ v ≤ C.redDegree φ u) (w : V) :
    (-φ s(u, v)) *
      ((if w ∈ C.link u v then base C φ u else 0) +
        (if w ∈ C.redLeft φ u v then leftCoefficient C φ d₂ u v else 0) +
        (if w ∈ C.redLeft φ v u then opposite C φ d₂ v else 0)) ≤
      receiptAt C φ u v w := by
  classical
  by_cases ht : C.Tri u v w
  · have ht' := (C.tri_swap_left u v w).mp ht
    by_cases hu : φ s(u, w) < 0
    · have hv : ¬φ s(v, w) < 0 := by have := hc u v w ht; linarith
      simp only [Complex.mem_link, Complex.mem_redLeft, ht, ht', hu, hv,
        and_self, and_false, ite_true, ite_false, add_zero]
      have h := receiptAt_redLeft_lower C φ hd hc ht hr hu
      unfold leftCoefficient
      nlinarith
    · by_cases hv : φ s(v, w) < 0
      · simp only [Complex.mem_link, Complex.mem_redLeft, ht, ht', hu, hv,
          and_self, and_false, ite_true, ite_false, add_zero]
        have hr' : φ s(v, u) < 0 := by simpa only [Sym2.eq_swap] using hr
        have h := receiptAt_redLeft_lower C φ hd hc ht' hr' hv
        rw [← receiptAt_comm C φ u v w] at h
        have hs : φ s(v, u) = φ s(u, v) := congrArg φ Sym2.eq_swap
        rw [hs] at h
        nlinarith
      · simp only [Complex.mem_link, Complex.mem_redLeft, ht, ht', hu, hv,
          and_false, ite_true, ite_false, add_zero]
        exact receiptAt_blueBoth_lower C φ hc ht hr (le_of_not_gt hu) (le_of_not_gt hv) hvu
  · have ht' : ¬C.Tri v u w := fun h => ht ((C.tri_swap_left u v w).mpr h)
    have ht₁ : ¬C.Tri u w v := fun h => ht ((C.tri_swap_right u v w).mpr h)
    have ht₂ : ¬C.Tri v w u := fun h => ht' ((C.tri_swap_right v u w).mpr h)
    simp [Complex.mem_link, Complex.mem_redLeft, ht, ht', receiptAt, trans, ht₁, ht₂]

lemma receipt_ge_counts (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hc : C.Covered φ)
    {u v : V} (hr : φ s(u, v) < 0)
    (hvu : C.redDegree φ v ≤ C.redDegree φ u) :
    (-φ s(u, v)) *
      (leftCoefficient C φ d₂ u v * (C.redLeft φ u v).card +
        opposite C φ d₂ v * (C.redLeft φ v u).card +
        base C φ u * (C.link u v).card) ≤ receipt C φ u v := by
  classical
  have h := sum_le_sum (fun w (_ : w ∈ (univ : Finset V)) =>
    receiptAt_lower C φ hd hc hr hvu w)
  have he : (∑ w : V, (-φ s(u, v)) *
      ((if w ∈ C.link u v then base C φ u else 0) +
        (if w ∈ C.redLeft φ u v then leftCoefficient C φ d₂ u v else 0) +
        (if w ∈ C.redLeft φ v u then opposite C φ d₂ v else 0))) =
      (-φ s(u, v)) *
      (leftCoefficient C φ d₂ u v * (C.redLeft φ u v).card +
        opposite C φ d₂ v * (C.redLeft φ v u).card +
        base C φ u * (C.link u v).card) := by
    simp only [← mul_sum, sum_add_distrib]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [he] at h
  exact h

lemma receipt_ge_raw (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hd₂ : 0 ≤ d₂) (hc : C.Covered φ)
    {u v : V} (huv : C.graph.Adj u v) (hr : φ s(u, v) < 0)
    (hvu : C.redDegree φ v ≤ C.redDegree φ u) :
    (-φ s(u, v)) *
      (leftCoefficient C φ d₂ u v *
          max (C.redDegree φ u - (d₁ + d₂) * C.order) 0 +
        opposite C φ d₂ v * max (C.redDegree φ v - (d₁ + d₂) * C.order) 0 +
        base C φ u * ((1 - 2 * d₁ - d₂) * C.order)) ≤ receipt C φ u v := by
  have hv : 0 < C.redDegree φ v := by
    apply C.redDegree_pos φ huv.symm
    simpa only [Sym2.eq_swap] using hr
  have hleft := mul_le_mul_of_nonneg_left (C.redLeft_card_lower φ hd huv)
    (leftCoefficient_nonneg C φ hd₂ hv hvu)
  have hright := mul_le_mul_of_nonneg_left (C.redLeft_card_lower φ hd huv.symm)
    (opposite_pos C φ hd₂ v).le
  have hlink := mul_le_mul_of_nonneg_left (C.link_card_lower hd huv) (base_nonneg C φ u)
  have hsum := add_le_add (add_le_add hleft hright) hlink
  exact (mul_le_mul_of_nonneg_left hsum (neg_nonneg.mpr hr.le)).trans
    (receipt_ge_counts C φ hd hc hr hvu)

/-- Scaling identity for the local bound.  It uses `n > 0` but introduces
no asymptotic approximation or rounding. -/
lemma scaled_bound_eq {n du dv d₁ d₂ : ℝ} (hn : 0 < n)
    (hdu : 0 < du) (hdv : 0 < dv)
    (hbu : 0 < (1 + d₂) * n - du) (hbv : 0 < (1 + d₂) * n - dv) :
    (1 / (2 * ((1 + d₂) * n - du)) + 1 / (2 * dv) - 1 / (2 * du)) *
        max (du - (d₁ + d₂) * n) 0 +
      (1 / (2 * ((1 + d₂) * n - dv))) * max (dv - (d₁ + d₂) * n) 0 +
      (1 / (2 * du)) * ((1 - 2 * d₁ - d₂) * n) =
        Analytic.lowerBound d₁ d₂ (du / n) (dv / n) := by
  have hmaxu : max (du - (d₁ + d₂) * n) 0 = n * max (du / n - d₁ - d₂) 0 := by
    rw [mul_max_of_nonneg _ _ hn.le, mul_zero]
    congr 1
    field_simp
    ring
  have hmaxv : max (dv - (d₁ + d₂) * n) 0 = n * max (dv / n - d₁ - d₂) 0 := by
    rw [mul_max_of_nonneg _ _ hn.le, mul_zero]
    congr 1
    field_simp
    ring
  rw [hmaxu, hmaxv]
  unfold Analytic.lowerBound
  have hnu : 1 + d₂ - du / n ≠ 0 := by
    apply ne_of_gt
    have hlt : du / n < 1 + d₂ := (div_lt_iff₀ hn).mpr (by nlinarith)
    linarith
  have hnv : 1 + d₂ - dv / n ≠ 0 := by
    apply ne_of_gt
    have hlt : dv / n < 1 + d₂ := (div_lt_iff₀ hn).mpr (by nlinarith)
    linarith
  field_simp [ne_of_gt hn, ne_of_gt hdu, ne_of_gt hdv, ne_of_gt hbu, ne_of_gt hbv, hnu, hnv]
  ring

/-- Proposition 3.3 in multiplication form, also valid for weightings with
zero edges.  The hypotheses are the actual graph and missing-face bounds. -/
theorem receipt_ge_lowerBound (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hd₂ : 0 ≤ d₂) (hc : C.Covered φ)
    {u v : V} (huv : C.graph.Adj u v) (hr : φ s(u, v) < 0)
    (hvu : C.redDegree φ v ≤ C.redDegree φ u) :
    (-φ s(u, v)) * Analytic.lowerBound d₁ d₂
      (C.redDegree φ u / C.order) (C.redDegree φ v / C.order) ≤ receipt C φ u v := by
  have hn := C.order_pos u
  have hu := C.redDegree_pos φ huv hr
  have hv : 0 < C.redDegree φ v := by
    apply C.redDegree_pos φ huv.symm
    simpa only [Sym2.eq_swap] using hr
  have hdu := C.redDegree_lt_order φ u
  have hdv := C.redDegree_lt_order φ v
  have hbu : 0 < (1 + d₂) * C.order - C.redDegree φ u := by nlinarith
  have hbv : 0 < (1 + d₂) * C.order - C.redDegree φ v := by nlinarith
  have hs := scaled_bound_eq hn hu hv hbu hbv (d₁ := d₁)
  have h := receipt_ge_raw C φ hd hd₂ hc huv hr hvu
  simpa only [leftCoefficient, opposite, base, hs] using h

end DLP.FirstOrder
