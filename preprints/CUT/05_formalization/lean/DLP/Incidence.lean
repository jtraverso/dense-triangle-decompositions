module
public import Mathlib
@[expose] public section

/-!
# Finite zero-one incidence operators

The relation `inc e t` represents a zero-one matrix.  `load inc w e` is its
product with the weight vector `w`.  This file contains only finite-sum algebra;
it makes no graph-density or decomposition assumption.
-/

noncomputable section

namespace DLP.Incidence

open Finset Classical

universe u v

variable {E : Type u} {T : Type v} [Fintype T]

/-- The edge load of a weight vector for a zero-one incidence relation. -/
noncomputable def load (inc : E → T → Prop) (w : T → ℝ) (e : E) : ℝ := by
  classical
  exact ∑ t, if inc e t then w t else 0

/-- The number of columns incident with a row. -/
noncomputable def degree (inc : E → T → Prop) (e : E) : ℕ := by
  classical
  exact (univ.filter (fun t => inc e t)).card

theorem load_eq_sum_filter (inc : E → T → Prop) (w : T → ℝ) (e : E) :
    load inc w e = ∑ t ∈ univ.filter (fun t => inc e t), w t := by
  classical
  simp only [load, Finset.sum_filter]

@[simp] theorem load_zero (inc : E → T → Prop) (e : E) :
    load inc (fun _ => 0) e = 0 := by
  classical
  simp [load]

theorem load_add (inc : E → T → Prop) (w z : T → ℝ) (e : E) :
    load inc (fun t => w t + z t) e = load inc w e + load inc z e := by
  classical
  unfold load
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : inc e t <;> simp [ht]

theorem load_div (inc : E → T → Prop) (w : T → ℝ) (a : ℝ) (e : E) :
    load inc (fun t => w t / a) e = load inc w e / a := by
  classical
  unfold load
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : inc e t <;> simp [ht]

theorem load_const (inc : E → T → Prop) (a : ℝ) (e : E) :
    load inc (fun _ => a) e = (degree inc e : ℝ) * a := by
  classical
  rw [load_eq_sum_filter]
  simp [degree]

theorem load_nonneg (inc : E → T → Prop) (w : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) (e : E) : 0 ≤ load inc w e := by
  classical
  unfold load
  exact Finset.sum_nonneg fun t _ => by
    by_cases ht : inc e t <;> simp [ht, hw t]

theorem single_le_load (inc : E → T → Prop) (w : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) {e : E} {t : T} (het : inc e t) :
    w t ≤ load inc w e := by
  classical
  rw [load_eq_sum_filter]
  exact Finset.single_le_sum (fun s _ => hw s) (by simp [het])

theorem load_mono (inc : E → T → Prop) {w z : T → ℝ}
    (h : ∀ t, w t ≤ z t) (e : E) : load inc w e ≤ load inc z e := by
  classical
  unfold load
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : inc e t <;> simp [ht, h t]

end DLP.Incidence
