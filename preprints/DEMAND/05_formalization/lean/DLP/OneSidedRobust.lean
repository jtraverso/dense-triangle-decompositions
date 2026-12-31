/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.Main

@[expose] public section

/-!
# One-sided demand robustness

The residual demands in diffuse regularization only decrease.  Rescaling their
interval to a symmetric box improves the usable radius from `h/(2+h)` to
`h/(1+h)`.  This exact argument reuses the verified Farkas adapter.
-/

noncomputable section

namespace DLP.Robust

lemma normalize_downward_demand (h b : ℝ) (hh : 0 ≤ h)
    (hlo : 1 - h / (1 + h) ≤ b) (hhi : b ≤ 1) :
    |(2 * (1 + h) / (2 + h)) * b - 1| ≤ h / (2 + h) := by
  have h1 : 0 < 1 + h := by linarith
  have h2 : 0 < 2 + h := by linarith
  have hid₁ : 1 - h / (1 + h) = 1 / (1 + h) := by
    field_simp
    ring
  rw [hid₁] at hlo
  have hlo' : 1 ≤ b * (1 + h) := (div_le_iff₀ h1).mp hlo
  have hhi' := mul_le_mul_of_nonneg_right hhi h1.le
  have hid₂ : (2 * (1 + h) / (2 + h)) * b - 1 =
      (2 * (1 + h) * b - (2 + h)) / (2 + h) := by field_simp
  rw [hid₂, abs_div, abs_of_pos h2]
  apply (div_le_div_iff_of_pos_right h2).mpr
  apply abs_le.mpr
  constructor <;> nlinarith

/-- The negative dual margin also certifies a larger downward demand interval. -/
theorem cover_of_downward_negative_margin {E T : Type*} [Fintype E] [Fintype T]
    (inc : E → T → Prop) (h : ℝ) (hh : 0 ≤ h)
    (hdual : ∀ y : E → ℝ, Covered inc y → h * negativeMass y ≤ ∑ e, y e)
    (b : E → ℝ) (hb : ∀ e, 1 - h / (1 + h) ≤ b e ∧ b e ≤ 1) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ e, Incidence.load inc w e = b e := by
  let a : ℝ := 2 * (1 + h) / (2 + h)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨w, hw, hload⟩ := cover_of_negative_margin inc h hh hdual
    (fun e => a * b e) (fun e => normalize_downward_demand h (b e) hh (hb e).1 (hb e).2)
  refine ⟨fun t => w t / a, fun t => div_nonneg (hw t) ha.le, ?_⟩
  intro e
  rw [Incidence.load_div, hload]
  field_simp [ha.ne']

lemma dlp_downward_radius (σ : ℝ) :
    ((21 / 100 : ℝ) * σ) / (1 + (21 / 100 : ℝ) * σ) =
      21 * σ / (100 + 21 * σ) := by
  field_simp

end DLP.Robust

namespace DLP.Complex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complex adapter inherits one-sided robustness by an exact rescaling. -/
theorem weights_of_downward_negative_dual (C : DLP.Complex V) (h : ℝ) (hh : 0 ≤ h)
    (hdual : ∀ φ : Sym2 V → ℝ, C.Covered φ →
      h * C.edgeSum (fun e => max (-φ e) 0) ≤ C.edgeSum φ)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v → 1 - h / (1 + h) ≤ b s(u, v) ∧ b s(u, v) ≤ 1) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u, v) := by
  let a : ℝ := 2 * (1 + h) / (2 + h)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨w, hw, hs, hload⟩ := C.weights_of_negative_dual h hh hdual
    (fun e => a * b e) (by
      intro u v huv
      exact Robust.normalize_downward_demand h (b s(u, v)) hh (hb u v huv).1 (hb u v huv).2)
  refine ⟨fun t => w t / a, fun t => div_nonneg (hw t) ha.le, ?_, ?_⟩
  · intro t ht
    simp [hs t ht]
  · intro u v huv
    rw [← Finset.sum_div, hload u v huv]
    field_simp [ha.ne']

end DLP.Complex

namespace DLP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The stronger downward radius is `21σ/(100+21σ)`. -/
theorem exists_downward_fractional_weights (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 ≤ σ)
    (hregion : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1 - σ)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v →
      1 - 21 * σ / (100 + 21 * σ) ≤ b s(u, v) ∧ b s(u, v) ≤ 1) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u, v) := by
  apply C.weights_of_downward_negative_dual ((21 / 100 : ℝ) * σ)
    (by positivity) (fun φ hφ => quantitative_complex_dual C hd hd₁ hd₂ hσ hregion φ hφ) b
  intro u v huv
  rw [Robust.dlp_downward_radius]
  exact hb u v huv

end DLP

#print axioms DLP.Robust.cover_of_downward_negative_margin
#print axioms DLP.exists_downward_fractional_weights
