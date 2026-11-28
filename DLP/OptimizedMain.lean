/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.OneSidedRobust
public import DLP.OptimizedAnalytic

@[expose] public section

noncomputable section
open Finset Classical

namespace DLP.Optimized

open OptimizedAnalytic
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Quantitative discharging on the larger certified triangular domain. -/
theorem quantitative_complex_dual (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 ≤ σ)
    (hregion : d₁ / alpha + d₂ / beta ≤ 1 - σ)
    (φ : Sym2 V → ℝ) (hφ : C.Covered φ) :
    (alpha * σ) * C.edgeSum (fun e => max (-φ e) 0) ≤ C.edgeSum φ := by
  exact DLP.complex_dual_of_analytic C hd hd₂
    (fun _ _ hy hyx hx =>
      OptimizedAnalytic.lowerBound_ge_margin hd₁ hd₂ hσ hregion hy hyx hx) φ hφ

/-- Every edge demand in the explicit box is realized on the permitted faces. -/
theorem exists_robust_fractional_weights (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 ≤ σ)
    (hregion : d₁ / alpha + d₂ / beta ≤ 1 - σ)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v →
      |b s(u,v) - 1| ≤ (alpha * σ) / (2 + alpha * σ)) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  apply C.weights_of_negative_dual (alpha * σ)
    (by dsimp [alpha]; positivity)
    (fun φ hφ => quantitative_complex_dual C hd hd₁ hd₂ hσ hregion φ hφ) b
  exact hb

/-- A finite fractional decomposition in the domain with intercepts
137/637 and 137/500. No oracle, size threshold or new axiom is assumed. -/
theorem exists_fractional_weights (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hregion : d₁ / alpha + d₂ / beta ≤ 1) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = 1 := by
  exact exists_robust_fractional_weights C hd hd₁ hd₂ (σ := 0) (by norm_num)
    (by simpa using hregion) (fun _ => 1) (by simp)

/-- The asymmetric demand interval uses the full negative-dual margin. -/
theorem exists_downward_fractional_weights (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 ≤ σ)
    (hregion : d₁ / alpha + d₂ / beta ≤ 1 - σ)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v →
      1 - (alpha * σ) / (1 + alpha * σ) ≤ b s(u,v) ∧ b s(u,v) ≤ 1) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  exact C.weights_of_downward_negative_dual (alpha * σ)
    (by dsimp [alpha]; positivity)
    (fun φ hφ => quantitative_complex_dual C hd hd₁ hd₂ hσ hregion φ hφ) b hb

end DLP.Optimized

