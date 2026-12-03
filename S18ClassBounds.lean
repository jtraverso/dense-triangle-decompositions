/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
-/
module

public import S2GraphBridge

@[expose] public section

/-!
# Quantitative class bounds from the actual Lee data

The bounds use only the graph-derived completion means and missing-degree
row budgets. Summing the three columns other than a chosen class yields the
uniform bound `n ≤ cᵢ + 3M + 2D`. In particular the class upper bounds are
conclusions, not additional structural premises.
-/

noncomputable section
open scoped BigOperators
open DLP.Structural DLP.S2GraphBridge

namespace DLP.S18ClassBounds

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (colour : V → Fin 4)

theorem missingMean_le_budget (h : LeeData G colour) (i j : Fin 4) :
    missingMean G colour i j ≤ (h.D : ℝ) := by
  exact (Finset.single_le_sum
    (f := fun k => missingMean G colour i k)
    (fun k _ => missingMean_nonneg G colour i k) (Finset.mem_univ j)).trans
      (missingMean_row_budget G colour h i)

/-- Every class upper bound follows from the actual zero-to-class coupling. -/
theorem class_upper_real (h : LeeData G colour) (i : Fin 4) :
    classCount colour i ≤ (h.M : ℝ) + 2 * h.D := by
  have hcompletion : leeCompletion 0 i = i := by
    fin_cases i <;> norm_num [leeCompletion]
  have hp := completion_mean_bound G colour h 0 i
  rw [hcompletion] at hp
  have h0 := missingMean_le_budget G colour h 0 i
  have hi := missingMean_le_budget G colour h i i
  linarith

theorem class_upper (h : LeeData G colour) (i : Fin 4) :
    Fintype.card (ColourClass colour i) ≤ h.M + 2 * h.D := by
  have hb := class_upper_real G colour h i
  unfold classCount at hb
  exact_mod_cast hb

/-- A completion column carries at least twice its class excess over `M`.
The zero column uses the four diagonal inequalities; a positive column
uses its two complementary pairs. -/
theorem completion_column_bound (h : LeeData G colour) (i : Fin 4) :
    2 * (classCount colour i - (h.M : ℝ)) ≤ ∑ j, missingMean G colour j i := by
  have p00 := completion_mean_bound G colour h 0 0
  have p11 := completion_mean_bound G colour h 1 1
  have p22 := completion_mean_bound G colour h 2 2
  have p33 := completion_mean_bound G colour h 3 3
  have p01 := completion_mean_bound G colour h 0 1
  have p02 := completion_mean_bound G colour h 0 2
  have p03 := completion_mean_bound G colour h 0 3
  have p23 := completion_mean_bound G colour h 2 3
  have p13 := completion_mean_bound G colour h 1 3
  have p12 := completion_mean_bound G colour h 1 2
  norm_num [leeCompletion] at p00 p11 p22 p33 p01 p02 p03 p23 p13 p12
  fin_cases i <;> norm_num [Fin.sum_univ_succ] <;> linarith

/-- Omitting one nonnegative column leaves three completion lower bounds
inside the four actual missing-degree row budgets. This yields the same
coefficient `2D` for every class. -/
theorem all_class_lower_two_D_real (h : LeeData G colour) (i : Fin 4) :
    (Fintype.card V : ℝ) ≤ classCount colour i + 3 * h.M + 2 * h.D := by
  have htotal := sum_classCount colour
  have c0 := completion_column_bound G colour h 0
  have c1 := completion_column_bound G colour h 1
  have c2 := completion_column_bound G colour h 2
  have c3 := completion_column_bound G colour h 3
  have r0 := missingMean_row_budget G colour h 0
  have r1 := missingMean_row_budget G colour h 1
  have r2 := missingMean_row_budget G colour h 2
  have r3 := missingMean_row_budget G colour h 3
  have z0 := missingMean_nonneg G colour 0 i
  have z1 := missingMean_nonneg G colour 1 i
  have z2 := missingMean_nonneg G colour 2 i
  have z3 := missingMean_nonneg G colour 3 i
  norm_num [Fin.sum_univ_succ] at htotal c0 c1 c2 c3 r0 r1 r2 r3
  fin_cases i <;> norm_num at z0 z1 z2 z3 ⊢ <;> linarith

theorem all_class_lower_two_D (h : LeeData G colour) (i : Fin 4) :
    Fintype.card V ≤ Fintype.card (ColourClass colour i) + 3 * h.M + 2 * h.D := by
  have hb := all_class_lower_two_D_real G colour h i
  unfold classCount at hb
  exact_mod_cast hb

/-- The previously requested zero-class estimate follows from the uniform
stronger bound. -/
theorem zero_class_lower_real (h : LeeData G colour) :
    (Fintype.card V : ℝ) ≤ classCount colour 0 + 3 * h.M + 3 * h.D := by
  have hb := all_class_lower_two_D_real G colour h 0
  have hD : (0 : ℝ) ≤ h.D := Nat.cast_nonneg _
  linarith

theorem zero_class_lower (h : LeeData G colour) :
    Fintype.card V ≤ Fintype.card (ColourClass colour 0) + 3 * h.M + 3 * h.D := by
  have hb := zero_class_lower_real G colour h
  unfold classCount at hb
  exact_mod_cast hb

/-- The requested positive-class estimate is a corollary; no upper-class
premise is supplied by the caller. -/
theorem positive_class_lower_real (h : LeeData G colour) (i : Fin 4) (_hi : i ≠ 0) :
    3 * (Fintype.card V : ℝ) ≤ 3 * classCount colour i + 9 * h.M + 10 * h.D := by
  have hb := all_class_lower_two_D_real G colour h i
  have hD : (0 : ℝ) ≤ h.D := Nat.cast_nonneg _
  linarith

theorem positive_class_lower (h : LeeData G colour) (i : Fin 4) (hi : i ≠ 0) :
    3 * Fintype.card V ≤
      3 * Fintype.card (ColourClass colour i) + 9 * h.M + 10 * h.D := by
  have hb := positive_class_lower_real G colour h i hi
  unfold classCount at hb
  exact_mod_cast hb

end DLP.S18ClassBounds
