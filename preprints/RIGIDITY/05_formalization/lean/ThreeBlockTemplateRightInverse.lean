import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi

namespace DLP.PaperC

open Finset

noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T]

/-- A finite real incidence matrix has a linear right inverse on its image,
extended to all demands and bounded in the maximum coordinate norm. -/
theorem template_bounded_right_inverse (A : (T → ℝ) →ₗ[ℝ] (E → ℝ)) :
    ∃ (Q : (E → ℝ) →ₗ[ℝ] (T → ℝ)) (C : ℝ), 0 ≤ C ∧
      (∀ b ∈ LinearMap.range A, A (Q b) = b) ∧
      (∀ b (ρ : ℝ), 0 ≤ ρ → (∀ e, |b e| ≤ ρ) → ∀ t, |Q b t| ≤ C * ρ) := by
  classical
  obtain ⟨q, hq⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨Q, hQ⟩ := q.exists_extend
  let C : ℝ := ∑ t : T, ∑ e : E, |Q (Pi.single e (1 : ℝ)) t|
  refine ⟨Q, C, sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)), ?_, ?_⟩
  · intro b hb
    let x : LinearMap.range A := ⟨b, hb⟩
    have hext : Q b = q x := LinearMap.congr_fun hQ x
    have hright : A.rangeRestrict (q x) = x := LinearMap.congr_fun hq x
    rw [hext]
    exact congrArg Subtype.val hright
  · intro b ρ hρ hb t
    have hcoords : (∑ e : E, b e • Pi.single e (1 : ℝ)) = b := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have hsum : Q b t = ∑ e : E, b e * Q (Pi.single e (1 : ℝ)) t := by
      conv_lhs => rw [← hcoords, map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hrow : (∑ e : E, |Q (Pi.single e (1 : ℝ)) t|) ≤ C := by
      classical
      have hnonneg (i : T) : 0 ≤ ∑ e : E, |Q (Pi.single e (1 : ℝ)) i| :=
        sum_nonneg (fun _ _ => abs_nonneg _)
      exact single_le_sum (fun i _ => hnonneg i) (mem_univ t)
    calc
      |Q b t| ≤ ∑ e : E, |b e * Q (Pi.single e (1 : ℝ)) t| :=
        by rw [hsum]; exact abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : E, |Q (Pi.single e (1 : ℝ)) t| * ρ := by
        apply sum_le_sum
        intro e _
        rw [abs_mul, mul_comm |b e|]
        exact mul_le_mul_of_nonneg_left (hb e) (abs_nonneg _)
      _ = (∑ e : E, |Q (Pi.single e (1 : ℝ)) t|) * ρ := (sum_mul _ _ _).symm
      _ ≤ C * ρ := mul_le_mul_of_nonneg_right hrow hρ

/-- One bound works for a finite family of incidence matrices, including
quotient and link matrices padded to fixed row and column index sets. -/
theorem template_uniform_right_inverse {J : Type*} [Fintype J]
    (A : J → (T → ℝ) →ₗ[ℝ] (E → ℝ)) :
    ∃ (Q : J → (E → ℝ) →ₗ[ℝ] (T → ℝ)) (C : ℝ), 0 ≤ C ∧
      (∀ j b, b ∈ LinearMap.range (A j) → A j (Q j b) = b) ∧
      (∀ j b (ρ : ℝ), 0 ≤ ρ → (∀ e, |b e| ≤ ρ) → ∀ t, |Q j b t| ≤ C * ρ) := by
  classical
  choose Q B hB hRight hBound using fun j => template_bounded_right_inverse (A j)
  refine ⟨Q, ∑ j, B j, sum_nonneg (fun j _ => hB j), hRight, ?_⟩
  intro j b ρ hρ hb t
  exact (hBound j b ρ hρ hb t).trans
    (mul_le_mul_of_nonneg_right
      (single_le_sum (fun i _ => hB i) (mem_univ j)) hρ)

/-- All zero-one incidence matrices on fixed index sets share a bound. This
is independent of the sizes of the cells lifted over these index sets. -/
theorem template_uniform_incidence_right_inverse :
    let A := fun M : E → T → Bool =>
      Matrix.mulVecLin (fun e t => if M e t then (1 : ℝ) else 0)
    ∃ (Q : (E → T → Bool) → (E → ℝ) →ₗ[ℝ] (T → ℝ)) (C : ℝ), 0 ≤ C ∧
      (∀ M b, b ∈ LinearMap.range (A M) → A M (Q M b) = b) ∧
      (∀ M b (ρ : ℝ), 0 ≤ ρ → (∀ e, |b e| ≤ ρ) →
        ∀ t, |Q M b t| ≤ C * ρ) := by
  classical
  exact template_uniform_right_inverse _

omit [Fintype E] [Fintype T] in
/-- The deviation of a link demand from its mean is in the same incidence
image. Its linear lifts have zero sum across the root cell. -/
theorem template_link_deviations {X : Type*} [Fintype X] [Nonempty X]
    (A : (T → ℝ) →ₗ[ℝ] (E → ℝ))
    (Q : (E → ℝ) →ₗ[ℝ] (T → ℝ))
    (hRight : ∀ b ∈ LinearMap.range A, A (Q b) = b)
    (b : X → E → ℝ) (hRange : ∀ x, b x ∈ LinearMap.range A) :
    let d := fun x => b x - (Fintype.card X : ℝ)⁻¹ • ∑ u, b u
    (∀ x, A (Q (d x)) = d x) ∧ (∑ x, Q (d x)) = 0 := by
  intro d
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ x, b x) ∈ LinearMap.range A :=
    Submodule.sum_mem _ (fun x _ => hRange x)
  refine ⟨fun x => hRight _ (Submodule.sub_mem _ (hRange x)
    (Submodule.smul_mem _ _ hsum)), ?_⟩
  rw [← map_sum, ← map_zero Q]
  congr 1
  simp only [d, sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

#print axioms template_bounded_right_inverse
#print axioms template_uniform_right_inverse
#print axioms template_uniform_incidence_right_inverse
#print axioms template_link_deviations

end

end DLP.PaperC
