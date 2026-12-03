import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DLP.PaperC

open Finset

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The two-difference part of a full-template pair block. -/
def template_centered (f : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  f x y - (∑ z : Y, f x z) / Fintype.card Y -
    (∑ z : X, f z y) / Fintype.card X +
      (∑ u : X, ∑ v : Y, f u v) / ((Fintype.card X : ℝ) * Fintype.card Y)

/-- The two-difference part has zero row marginals. -/
theorem template_centered_row_sum [Nonempty X] [Nonempty Y] (f : X → Y → ℝ) (x : X) :
    ∑ y : Y, template_centered f x y = 0 := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcross : (∑ y : Y, ∑ u : X, f u y) = ∑ u : X, ∑ y : Y, f u y := sum_comm
  have hdiv : (∑ y : Y, (∑ u : X, f u y) / Fintype.card X) =
      (∑ y : Y, ∑ u : X, f u y) / Fintype.card X := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [template_centered, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
  rw [hdiv, hcross]
  field_simp
  ring

theorem template_centered_transpose (f : X → Y → ℝ) (x : X) (y : Y) :
    template_centered (fun v u => f u v) y x = template_centered f x y := by
  have hcross : (∑ v : Y, ∑ u : X, f u v) = ∑ u : X, ∑ v : Y, f u v := sum_comm
  unfold template_centered
  rw [hcross, mul_comm (Fintype.card Y : ℝ)]
  ring

/-- The same block has zero column marginals. -/
theorem template_centered_column_sum [Nonempty X] [Nonempty Y] (f : X → Y → ℝ) (y : Y) :
    ∑ x : X, template_centered f x y = 0 := by
  simpa only [template_centered_transpose] using
    template_centered_row_sum (fun (v : Y) (u : X) => f u v) y

private theorem template_abs_sum_le {A : Type*} [Fintype A]
    (f : A → ℝ) {ρ : ℝ} (h : ∀ a, |f a| ≤ ρ) :
    |∑ a, f a| ≤ Fintype.card A * ρ := by
  calc
    |∑ a, f a| ≤ ∑ a, |f a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : A, ρ := sum_le_sum (fun a _ => h a)
    _ = _ := by simp

/-- Uniformly bounded entries give a bounded quotient sum, bounded link
deviations, and a bounded two-difference part. -/
theorem template_block_bounds [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) {ρ : ℝ} (h : ∀ x y, |f x y| ≤ ρ) :
    (|∑ x, ∑ y, f x y| ≤ Fintype.card X * Fintype.card Y * ρ) ∧
    (∀ x, |(∑ y, f x y) - (∑ u, ∑ y, f u y) / Fintype.card X| ≤
      2 * Fintype.card Y * ρ) ∧
    (∀ x y, |template_centered f x y| ≤ 4 * ρ) := by
  have hX : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hY : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hrow (x : X) : |∑ y, f x y| ≤ Fintype.card Y * ρ :=
    template_abs_sum_le (f x) (h x)
  have hcol (y : Y) : |∑ x, f x y| ≤ Fintype.card X * ρ :=
    template_abs_sum_le (fun x => f x y) (fun x => h x y)
  have htotal : |∑ x, ∑ y, f x y| ≤ Fintype.card X * Fintype.card Y * ρ := by
    simpa only [mul_assoc] using template_abs_sum_le (fun x => ∑ y, f x y) hrow
  have hmean : |(∑ x, ∑ y, f x y) /
      ((Fintype.card X : ℝ) * Fintype.card Y)| ≤ ρ := by
    rw [abs_div, abs_of_pos (mul_pos hX hY), div_le_iff₀ (mul_pos hX hY)]
    simpa only [mul_comm ρ] using htotal
  have hmeanRow : |(∑ x, ∑ y, f x y) / (Fintype.card X : ℝ)| ≤
      Fintype.card Y * ρ := by
    rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using htotal
  refine ⟨htotal, fun x => ?_, fun x y => ?_⟩
  · linarith [abs_sub (∑ y, f x y) ((∑ u, ∑ y, f u y) / Fintype.card X),
      hrow x, hmeanRow]
  · have hrowMean : |(∑ v, f x v) / (Fintype.card Y : ℝ)| ≤ ρ := by
      rw [abs_div, abs_of_pos hY, div_le_iff₀ hY]
      simpa only [mul_comm ρ] using hrow x
    have hcolMean : |(∑ u, f u y) / (Fintype.card X : ℝ)| ≤ ρ := by
      rw [abs_div, abs_of_pos hX, div_le_iff₀ hX]
      simpa only [mul_comm ρ] using hcol y
    have hdiff₁ := abs_sub (f x y) ((∑ v, f x v) / (Fintype.card Y : ℝ))
    have hdiff₂ := abs_sub (f x y - (∑ v, f x v) / (Fintype.card Y : ℝ))
      ((∑ u, f u y) / (Fintype.card X : ℝ))
    have hdiff₃ := abs_add_le
      (f x y - (∑ v, f x v) / (Fintype.card Y : ℝ) -
        (∑ u, f u y) / (Fintype.card X : ℝ))
      ((∑ u, ∑ v, f u v) / ((Fintype.card X : ℝ) * Fintype.card Y))
    unfold template_centered
    linarith [h x y]

/-- Lift the centered block through one completing cell. The induced loads
on the two other pair blocks vanish. -/
theorem template_centered_lift [Nonempty X] [Nonempty Y]
    {Z : Type*} [Fintype Z] [Nonempty Z] (f : X → Y → ℝ) :
    (∀ x y, (∑ _ : Z, template_centered f x y / Fintype.card Z) =
      template_centered f x y) ∧
    (∀ x, (∑ y, template_centered f x y / Fintype.card Z) = 0) ∧
    (∀ y, (∑ x, template_centered f x y / Fintype.card Z) = 0) := by
  have hZ : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
  · simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, template_centered_row_sum, zero_mul]
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, template_centered_column_sum, zero_mul]

/-- The constant, one-endpoint and centered terms reconstruct the block
entrywise. -/
theorem template_block_reconstruction [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (x : X) (y : Y) :
    (∑ u, ∑ v, f u v) / ((Fintype.card X : ℝ) * Fintype.card Y) +
    ((∑ v, f x v) - (∑ u, ∑ v, f u v) / Fintype.card X) / Fintype.card Y +
    ((∑ u, f u y) - (∑ u, ∑ v, f u v) / Fintype.card Y) / Fintype.card X +
    template_centered f x y = f x y := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold template_centered
  field_simp
  ring

/-- Distributing a link lift at each root vertex over the two other cells
preserves its link incidence and adds no load to the opposite pair when the
link weights sum to zero across the root cell. -/
theorem template_link_lift [Nonempty Y]
    {Z : Type*} [Fintype Z] [Nonempty Z] (w : X → ℝ)
    (hzero : ∑ x, w x = 0) :
    (∀ x, (∑ _ : Z, w x / ((Fintype.card Y : ℝ) * Fintype.card Z)) =
      w x / Fintype.card Y) ∧
    (∀ x, (∑ _ : Y, w x / ((Fintype.card Y : ℝ) * Fintype.card Z)) =
      w x / Fintype.card Z) ∧
    (∑ x, w x / ((Fintype.card Y : ℝ) * Fintype.card Z)) = 0 := by
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hZ : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun x => ?_, fun x => ?_, ?_⟩
  · simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · simp only [div_eq_mul_inv, ← Finset.sum_mul, hzero, zero_mul]

/-- Uniform distribution of quotient weight on a triple of cells gives
the normalized constant load on any pair. -/
theorem template_constant_lift [Nonempty X] [Nonempty Y]
    {Z : Type*} [Fintype Z] [Nonempty Z] (w : ℝ) :
    (∑ _ : Z, w / ((Fintype.card X : ℝ) * Fintype.card Y * Fintype.card Z)) =
      w / ((Fintype.card X : ℝ) * Fintype.card Y) := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hZ : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Dividing a numerator of order `n^k` by a product of `k + 1` cell
sizes, all at least `η n`, gives the required order `1/n`. -/
theorem template_normalized_weight_bound (k : ℕ) {n η size c ρ w : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hsize : (η * n) ^ (k + 1) ≤ size)
    (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hw : |w| ≤ c * ρ * n ^ k) :
    |w / size| ≤ c * ρ / η ^ (k + 1) / n := by
  have hηn : 0 < (η * n) ^ (k + 1) := by positivity
  rw [abs_div, abs_of_pos (hηn.trans_le hsize)]
  calc
    |w| / size ≤ (c * ρ * n ^ k) / size :=
      div_le_div_of_nonneg_right hw (hηn.trans_le hsize).le
    _ ≤ (c * ρ * n ^ k) / (η * n) ^ (k + 1) :=
      div_le_div_of_nonneg_left (by positivity) hηn hsize
    _ = c * ρ / η ^ (k + 1) / n := by
      rw [mul_pow, pow_succ n k]
      field_simp

#print axioms template_centered_row_sum
#print axioms template_centered_column_sum
#print axioms template_block_bounds
#print axioms template_centered_lift
#print axioms template_block_reconstruction
#print axioms template_link_lift
#print axioms template_constant_lift
#print axioms template_normalized_weight_bound

end

end DLP.PaperC
