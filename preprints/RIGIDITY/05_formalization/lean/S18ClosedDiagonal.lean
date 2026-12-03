/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
-/
module

public import S18ClassBounds

@[expose] public section

/-!
# Finite corrections from the closed missing-degree budget

Every vertex counts itself among its non-neighbours. Averaging gives a unit
lower bound on every diagonal missing mean. Keeping this contribution in the
omitted column improves the lower class bound by one after integer rounding.
Using the same unit within each row improves every upper class bound by two.
-/

noncomputable section
open scoped BigOperators
open DLP.Structural DLP.S2GraphBridge DLP.S18ClassBounds

namespace DLP.S18ClosedDiagonal

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (colour : V → Fin 4)

/-- The vertex itself supplies a unit to its own-colour missing count. -/
theorem missingCount_self_lower (u : V) :
    1 ≤ missingCount G colour u (colour u) := by
  classical
  unfold missingCount
  have hs := Finset.single_le_sum
    (f := fun v : ColourClass colour (colour u) => if ¬G.Adj u v.val then (1 : ℝ) else 0)
    (fun v _ => by split_ifs <;> norm_num)
    (Finset.mem_univ (⟨u, rfl⟩ : ColourClass colour (colour u)))
  simpa using hs

/-- All classes in `LeeData` are nonempty, so the diagonal mean retains
the unit supplied by each vertex itself. -/
theorem missingMean_diagonal_lower (h : LeeData G colour) (i : Fin 4) :
    1 ≤ missingMean G colour i i := by
  have hpos : 0 < (Fintype.card (ColourClass colour i) : ℝ) :=
    classCount_pos G colour h i
  unfold missingMean finiteMean
  apply (le_div_iff₀ hpos).mpr
  calc
    1 * (Fintype.card (ColourClass colour i) : ℝ) =
        ∑ _u : ColourClass colour i, (1 : ℝ) := by simp
    _ ≤ ∑ u : ColourClass colour i, missingCount G colour u.val i := by
      apply Finset.sum_le_sum
      intro u _
      simpa only [u.property] using missingCount_self_lower G colour u.val

/-- A row's diagonal consumes at least one unit, leaving at most `D - 1`
for each off-diagonal entry. The additive form avoids truncated subtraction. -/
theorem missingMean_off_diagonal_le (h : LeeData G colour) (i j : Fin 4)
    (hij : i ≠ j) : missingMean G colour i j + 1 ≤ (h.D : ℝ) := by
  have hsum : missingMean G colour i i + missingMean G colour i j ≤
      ∑ k, missingMean G colour i k := by
    calc
      _ = ∑ k ∈ ({i, j} : Finset (Fin 4)), missingMean G colour i k := by
        simp [hij]
      _ ≤ ∑ k, missingMean G colour i k := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun k _ _ => missingMean_nonneg G colour i k)
  have hd := missingMean_diagonal_lower G colour h i
  have hr := missingMean_row_budget G colour h i
  linarith

/-- Three completion columns fit inside four row budgets, while the omitted
column retains at least one unit from its actual diagonal entry. -/
theorem all_class_lower_closed_real (h : LeeData G colour) (i : Fin 4) :
    2 * (Fintype.card V : ℝ) + 1 ≤
      2 * classCount colour i + 6 * h.M + 4 * h.D := by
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
  have hd := missingMean_diagonal_lower G colour h i
  norm_num [Fin.sum_univ_succ] at htotal c0 c1 c2 c3 r0 r1 r2 r3
  fin_cases i <;> norm_num at z0 z1 z2 z3 hd ⊢ <;> linarith

/-- Integer rounding upgrades the half-unit real gain to a full unit. -/
theorem all_class_lower_closed (h : LeeData G colour) (i : Fin 4) :
    Fintype.card V + 1 ≤
      Fintype.card (ColourClass colour i) + 3 * h.M + 2 * h.D := by
  have hb := all_class_lower_closed_real G colour h i
  unfold classCount at hb
  have hn : 2 * Fintype.card V + 1 ≤
      2 * Fintype.card (ColourClass colour i) + 6 * h.M + 4 * h.D := by
    exact_mod_cast hb
  omega

/-- Each class is the completion of a pair whose two colours differ from
the target, so both participating missing means save one unit. -/
theorem class_upper_closed_real (h : LeeData G colour) (i : Fin 4) :
    classCount colour i + 2 ≤ (h.M : ℝ) + 2 * h.D := by
  have hex : ∃ a b : Fin 4, leeCompletion a b = i ∧ a ≠ i ∧ b ≠ i := by
    fin_cases i
    · exact ⟨1, 1, by decide, by decide, by decide⟩
    · exact ⟨2, 3, by decide, by decide, by decide⟩
    · exact ⟨1, 3, by decide, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide, by decide⟩
  obtain ⟨a, b, hab, hai, hbi⟩ := hex
  have hp := completion_mean_bound G colour h a b
  rw [hab] at hp
  have ha := missingMean_off_diagonal_le G colour h a i hai
  have hb := missingMean_off_diagonal_le G colour h b i hbi
  linarith

theorem class_upper_closed (h : LeeData G colour) (i : Fin 4) :
    Fintype.card (ColourClass colour i) + 2 ≤ h.M + 2 * h.D := by
  have hb := class_upper_closed_real G colour h i
  unfold classCount at hb
  exact_mod_cast hb

end DLP.S18ClosedDiagonal
