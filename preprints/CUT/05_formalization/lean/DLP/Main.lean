/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.Receipt
public import DLP.ComplexDual

@[expose] public section

/-!
# Robust fractional triangle decompositions of simplicial complexes

The endpoint combines the actual density hypotheses, the first-order discharging rule,
the exact analytic certificate, and Farkas.  The dual conclusion is not an assumed oracle.
At zero slack this contains the fractional conclusion of DLP Theorem 1.4.
-/

open Finset

noncomputable section

namespace DLP

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma receipt_comm (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) :
    FirstOrder.receipt C φ u v = FirstOrder.receipt C φ v u := by
  unfold FirstOrder.receipt
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- A reusable bridge from any certified analytic margin to the actual complex dual. -/
theorem complex_dual_of_analytic (C : Complex V) {d₁ d₂ κ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₂ : 0 ≤ d₂)
    (hanalytic : ∀ x y : ℝ, 0 < y → y ≤ x → x < 1 →
      1 + κ ≤ Analytic.lowerBound d₁ d₂ x y)
    (φ : Sym2 V → ℝ) (hφ : C.Covered φ) :
    κ * C.edgeSum (fun e => max (-φ e) 0) ≤ C.edgeSum φ := by
  classical
  have hordered : ∀ u v, C.graph.Adj u v → φ s(u, v) < 0 →
      C.redDegree φ v ≤ C.redDegree φ u →
      (1 + κ) * (-φ s(u, v)) ≤ FirstOrder.receipt C φ u v := by
    intro u v huv hr hvu
    have hn := C.order_pos u
    have hv : 0 < C.redDegree φ v := by
      apply C.redDegree_pos φ huv.symm
      simpa only [Sym2.eq_swap] using hr
    have hy : 0 < C.redDegree φ v / C.order := div_pos hv hn
    have hyx : C.redDegree φ v / C.order ≤ C.redDegree φ u / C.order :=
      div_le_div_of_nonneg_right hvu hn.le
    have hx : C.redDegree φ u / C.order < 1 :=
      (div_lt_one hn).2 (C.redDegree_lt_order φ u)
    have hbound := hanalytic _ _ hy hyx hx
    calc
      (1 + κ) * (-φ s(u, v)) =
          (-φ s(u, v)) * (1 + κ) := by ring
      _ ≤ (-φ s(u, v)) * Analytic.lowerBound d₁ d₂
          (C.redDegree φ u / C.order) (C.redDegree φ v / C.order) :=
        mul_le_mul_of_nonneg_left hbound (neg_nonneg.mpr hr.le)
      _ ≤ FirstOrder.receipt C φ u v :=
        FirstOrder.receipt_ge_lowerBound C φ hd hd₂ hφ huv hr hvu
  have hr : ∀ u v, C.graph.Adj u v → φ s(u, v) < 0 →
      (1 + κ) * (-φ s(u, v)) ≤ FirstOrder.receipt C φ u v := by
    intro u v huv hred
    rcases le_total (C.redDegree φ v) (C.redDegree φ u) with hle | hle
    · exact hordered u v huv hred hle
    · have hred' : φ s(v, u) < 0 := by simpa only [Sym2.eq_swap] using hred
      have hh := hordered v u huv.symm hred' hle
      simpa only [Sym2.eq_swap, receipt_comm C φ v u] using hh
  exact FirstOrder.quantitative_dual C φ hφ hr

/-- The original discharging margin, through the shared analytic bridge. -/
theorem quantitative_complex_dual (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 ≤ σ)
    (hregion : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1 - σ)
    (φ : Sym2 V → ℝ) (hφ : C.Covered φ) :
    ((21 / 100 : ℝ) * σ) * C.edgeSum (fun e => max (-φ e) 0) ≤ C.edgeSum φ := by
  exact complex_dual_of_analytic C hd hd₂
    (fun _ _ hy hyx hx => Analytic.lowerBound_ge_margin hd₁ hd₂ hσ hregion hy hyx hx) φ hφ

/-- Exact robust demands: every edge can request any mass in the stated box around one. -/
theorem exists_robust_fractional_weights (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 ≤ σ)
    (hregion : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1 - σ)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v → |b s(u, v) - 1| ≤ 21 * σ / (200 + 21 * σ)) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u, v) := by
  apply C.weights_of_negative_dual ((21 / 100 : ℝ) * σ)
    (by positivity) (fun φ hφ => quantitative_complex_dual C hd hd₁ hd₂ hσ hregion φ hφ) b
  intro u v huv
  rw [Robust.dlp_radius]
  exact hb u v huv

/-- The fractional decomposition theorem, with no asymptotic error term. -/
theorem exists_fractional_weights (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hregion : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = 1 := by
  exact exists_robust_fractional_weights C hd hd₁ hd₂ (σ := 0) (by norm_num)
    (by simpa using hregion) (fun _ => 1) (by simp)

end DLP
