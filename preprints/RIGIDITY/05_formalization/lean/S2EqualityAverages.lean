module

public import S2EqualityTarget

/-!
# S2 equality for the finite averaged missing-degree matrix

The hypotheses below are the nonnegative class-average entries, their exact
reciprocity, the row budgets, and the ten completion inequalities obtained
from the graph coupling argument.  The graph-to-coupling implication is a
separate obligation.  Uniform entries or balanced class sizes are not inputs.
-/

@[expose] public section

namespace DLP.Structural

open scoped BigOperators

/-- The unique Lee-bad completion colour for an endpoint colour pair. -/
def leeCompletion (i j : Fin 4) : Fin 4 :=
  if i = j then 0 else if i = 0 then j else if j = 0 then i
  else if i = 1 then if j = 2 then 3 else 2
  else if i = 2 then if j = 1 then 3 else 1
  else if j = 1 then 2 else 1

theorem leeCompletion_symm (i j : Fin 4) : leeCompletion i j = leeCompletion j i := by
  fin_cases i <;> fin_cases j <;> decide

/-- The completion table agrees with the canonical potential on every colour triple. -/
theorem leeWeight_completion (i j k : Fin 4) :
    ((leeWeight i j + leeWeight i k + leeWeight j k : ℤ) : ZMod 4) =
      if k = leeCompletion i j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [leeWeight, leeCompletion] <;> decide

/-- Actual normalized colour averages satisfy this finite system at equality. -/
structure EqualityAverages where
  a : Fin 4 → ℝ
  x : Fin 4 → Fin 4 → ℝ
  d : ℝ
  b : ℝ
  d_nonneg : 0 ≤ d
  mass_sum : ∑ i, a i = 1
  large : ∀ i, 2 * d < a i
  nonneg : ∀ i j, 0 ≤ x i j
  row_budget : ∀ i, ∑ j, x i j ≤ d
  reciprocity : ∀ i j, a i * x i j = a j * x j i
  completion_bound : ∀ i j,
    a (leeCompletion i j) - b ≤ x i (leeCompletion i j) + x j (leeCompletion i j)
  boundary : 2 * d + 4 * b = 1

theorem EqualityAverages.d_lt (h : EqualityAverages) : h.d < 1 / 8 := by
  have hm := h.mass_sum
  have h0 := h.large 0
  have h1 := h.large 1
  have h2 := h.large 2
  have h3 := h.large 3
  norm_num [Fin.sum_univ_succ] at hm
  linarith

theorem EqualityAverages.mass_pos (h : EqualityAverages) (i : Fin 4) : 0 < h.a i := by
  have hl := h.large i
  linarith [h.d_nonneg]

/-- Every row and completion inequality is tight when the global bound is tight. -/
theorem EqualityAverages.tight (h : EqualityAverages) :
    (∀ i, ∑ j, h.x i j = h.d) ∧
    (∀ i j, h.x i (leeCompletion i j) + h.x j (leeCompletion i j) =
      h.a (leeCompletion i j) - h.b) := by
  have hm := h.mass_sum
  have hb := h.boundary
  have r0 := h.row_budget 0
  have r1 := h.row_budget 1
  have r2 := h.row_budget 2
  have r3 := h.row_budget 3
  have p00 := h.completion_bound 0 0
  have p11 := h.completion_bound 1 1
  have p22 := h.completion_bound 2 2
  have p33 := h.completion_bound 3 3
  have p01 := h.completion_bound 0 1
  have p02 := h.completion_bound 0 2
  have p03 := h.completion_bound 0 3
  have p12 := h.completion_bound 1 2
  have p13 := h.completion_bound 1 3
  have p23 := h.completion_bound 2 3
  norm_num [Fin.sum_univ_succ, leeCompletion] at hm r0 r1 r2 r3 p00 p11 p22 p33 p01 p02 p03 p12 p13 p23
  constructor
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ] <;> linarith
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [leeCompletion] <;> linarith

theorem EqualityAverages.column_zero_twice (h : EqualityAverages) (i : Fin 4) :
    2 * h.x i 0 = h.a 0 - h.b := by
  have hp := h.tight.2 i i
  simpa [leeCompletion, two_mul] using hp

theorem EqualityAverages.zero_mass (h : EqualityAverages) : h.a 0 = 1 / 4 := by
  have hcol (i : Fin 4) : h.x i 0 = (h.a 0 - h.b) / 2 := by
    linarith [h.column_zero_twice i]
  have hs : (∑ i : Fin 4, h.a i * h.x i 0) = h.a 0 * h.d := by
    calc
      (∑ i : Fin 4, h.a i * h.x i 0) = ∑ i : Fin 4, h.a 0 * h.x 0 i := by
        apply Finset.sum_congr rfl
        intro i _
        exact h.reciprocity i 0
      _ = h.a 0 * (∑ i : Fin 4, h.x 0 i) := (Finset.mul_sum _ _ _).symm
      _ = h.a 0 * h.d := by rw [h.tight.1 0]
  have hs' : (∑ i : Fin 4, h.a i * h.x i 0) = (h.a 0 - h.b) / 2 := by
    simp_rw [hcol]
    rw [← Finset.sum_mul, h.mass_sum, one_mul]
  have hrel : (h.a 0 - h.b) / 2 = h.a 0 * h.d := hs'.symm.trans hs
  have hp : (1 - 2 * h.d) * (h.a 0 - 1 / 4) = 0 := by
    nlinarith [h.boundary]
  have hne : 1 - 2 * h.d ≠ 0 := by linarith [h.d_lt]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hne)

theorem EqualityAverages.column_zero (h : EqualityAverages) (i : Fin 4) :
    h.x i 0 = h.d / 4 := by
  have hc := h.column_zero_twice i
  rw [h.zero_mass] at hc
  linarith [h.boundary]

theorem EqualityAverages.row_zero (h : EqualityAverages) (i : Fin 4) :
    h.x 0 i = h.a i * h.d := by
  have hr := h.reciprocity 0 i
  rw [h.zero_mass, h.column_zero] at hr
  nlinarith

theorem EqualityAverages.diagonal (h : EqualityAverages) (i : Fin 4) :
    h.x i i = (1 - h.d) * h.a i - h.b := by
  have hc : h.x 0 i + h.x i i = h.a i - h.b := by
    have hp := h.tight.2 0 i
    fin_cases i <;> simpa [leeCompletion] using hp
  rw [h.row_zero] at hc
  nlinarith

theorem EqualityAverages.entry_le (h : EqualityAverages) (i j : Fin 4) :
    h.x i j ≤ h.d := by
  have hr := h.row_budget i
  have h0 := h.nonneg i 0
  have h1 := h.nonneg i 1
  have h2 := h.nonneg i 2
  have h3 := h.nonneg i 3
  norm_num [Fin.sum_univ_succ] at hr
  fin_cases j <;> norm_num <;> linarith

noncomputable def EqualityAverages.ratio (h : EqualityAverages) (i j : Fin 4) : ℝ := h.x i j / h.a j

theorem EqualityAverages.ratio_le_half (h : EqualityAverages) (i j : Fin 4) :
    h.ratio i j ≤ 1 / 2 := by
  apply (div_le_iff₀ (h.mass_pos j)).2
  linarith [h.entry_le i j, h.large j]

theorem EqualityAverages.ratio_mul_right (h : EqualityAverages) (i j : Fin 4) :
    h.ratio i j * h.a j = h.x i j := by
  exact div_mul_cancel₀ _ (ne_of_gt (h.mass_pos j))

theorem EqualityAverages.ratio_mul_left (h : EqualityAverages) (i j : Fin 4) :
    h.ratio i j * h.a i = h.x j i := by
  unfold ratio
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (ne_of_gt (h.mass_pos j))).2
  nlinarith [h.reciprocity i j]

theorem EqualityAverages.ratio_symm (h : EqualityAverages) (i j : Fin 4) :
    h.ratio i j = h.ratio j i := by
  apply (eq_div_iff (ne_of_gt (h.mass_pos i))).2
  exact h.ratio_mul_left i j

theorem EqualityAverages.ratio_displacement (h : EqualityAverages) (i j : Fin 4) :
    h.ratio i j * ((h.a i - 1 / 4) - (h.a j - 1 / 4)) = h.x j i - h.x i j := by
  rw [show (h.a i - 1 / 4) - (h.a j - 1 / 4) = h.a i - h.a j by ring,
    mul_sub, h.ratio_mul_left, h.ratio_mul_right]

theorem EqualityAverages.positive_equation_one (h : EqualityAverages) :
    (2 - h.d) * (h.a 1 - 1 / 4) =
      h.ratio 1 2 * ((h.a 1 - 1 / 4) - (h.a 2 - 1 / 4)) +
      h.ratio 1 3 * ((h.a 1 - 1 / 4) - (h.a 3 - 1 / 4)) := by
  rw [h.ratio_displacement, h.ratio_displacement]
  have hc := h.tight.2 2 3
  have hr := h.tight.1 1
  norm_num [leeCompletion, Fin.sum_univ_succ] at hc hr
  rw [h.column_zero, h.diagonal] at hr
  nlinarith [h.boundary]

theorem EqualityAverages.positive_equation_two (h : EqualityAverages) :
    (2 - h.d) * (h.a 2 - 1 / 4) =
      h.ratio 1 2 * ((h.a 2 - 1 / 4) - (h.a 1 - 1 / 4)) +
      h.ratio 2 3 * ((h.a 2 - 1 / 4) - (h.a 3 - 1 / 4)) := by
  rw [h.ratio_symm 1 2, h.ratio_displacement, h.ratio_displacement]
  have hc := h.tight.2 1 3
  have hr := h.tight.1 2
  norm_num [leeCompletion, Fin.sum_univ_succ] at hc hr
  rw [h.column_zero, h.diagonal] at hr
  nlinarith [h.boundary]

theorem EqualityAverages.positive_equation_three (h : EqualityAverages) :
    (2 - h.d) * (h.a 3 - 1 / 4) =
      h.ratio 1 3 * ((h.a 3 - 1 / 4) - (h.a 1 - 1 / 4)) +
      h.ratio 2 3 * ((h.a 3 - 1 / 4) - (h.a 2 - 1 / 4)) := by
  rw [h.ratio_symm 1 3, h.ratio_symm 2 3, h.ratio_displacement, h.ratio_displacement]
  have hc := h.tight.2 1 2
  have hr := h.tight.1 3
  norm_num [leeCompletion, Fin.sum_univ_succ] at hc hr
  rw [h.column_zero, h.diagonal] at hr
  nlinarith [h.boundary]

/-- All four class masses are forced to be one quarter by the averaged constraints. -/
theorem EqualityAverages.balanced (h : EqualityAverages) : ∀ i, h.a i = 1 / 4 := by
  have hz := three_colour_laplacian_rigidity h.d
    (h.a 1 - 1 / 4) (h.a 2 - 1 / 4) (h.a 3 - 1 / 4)
    (h.ratio 1 2) (h.ratio 1 3) (h.ratio 2 3)
    (by linarith [h.d_lt])
    (h.ratio_le_half 1 2) (h.ratio_le_half 1 3) (h.ratio_le_half 2 3)
    h.positive_equation_one h.positive_equation_two h.positive_equation_three
  intro i
  fin_cases i <;> norm_num
  · exact h.zero_mass
  all_goals linarith [hz.1, hz.2.1, hz.2.2]

/-- Every averaged missing-degree entry is forced to be d/4. -/
theorem EqualityAverages.uniform_entries (h : EqualityAverages) :
    ∀ i j, h.x i j = h.d / 4 := by
  have hs (i j : Fin 4) : h.x i j = h.x j i := by
    have hr := h.reciprocity i j
    rw [h.balanced i, h.balanced j] at hr
    linarith
  have hd (i : Fin 4) : h.x i i = h.d / 4 := by
    have he := h.diagonal i
    rw [h.balanced i] at he
    linarith [h.boundary]
  have hzero (i : Fin 4) : h.x 0 i = h.d / 4 := by
    rw [h.row_zero, h.balanced]
    ring
  have hr1 := h.tight.1 1
  have hr2 := h.tight.1 2
  have hr3 := h.tight.1 3
  norm_num [Fin.sum_univ_succ] at hr1 hr2 hr3
  rw [h.column_zero, hd] at hr1 hr2 hr3
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num
  all_goals first
    | exact h.column_zero _
    | exact hzero _
    | exact hd _
    | linarith [hs 1 2, hs 1 3, hs 2 3]

/-- The complete finite averaged equality conclusion, with no uniformity input. -/
theorem EqualityAverages.uniform (h : EqualityAverages) :
    (∀ i, h.a i = 1 / 4) ∧ (∀ i j, h.x i j = h.d / 4) :=
  ⟨h.balanced, h.uniform_entries⟩

end DLP.Structural
