module

public import WeightedCoupling

@[expose] public section

open Finset
open scoped BigOperators

namespace DLP.PaperC

variable {A B : Type*} [Fintype A] [Fintype B]

/-- A lower bound of two units on each allowed pair converts the weighted
deficit into an unweighted sum of defects on the allowed relation. -/
theorem pair_defect_le_weighted_deficit
    (R : A → B → Prop) [DecidableRel R]
    (m : A → B → ℚ) (x : A → ℚ) (y : B → ℚ) (k p q : ℚ)
    (hLower : ∀ a b, R a b → 2 ≤ m a b)
    (hOff : ∀ a b, ¬R a b → m a b = 0)
    (hRows : ∀ a, ∑ b, m a b = p)
    (hCols : ∀ b, ∑ a, m a b = q)
    (hDefect : ∀ a b, R a b → 0 ≤ x a + y b - k) :
    2 * (∑ a, ∑ b, if R a b then x a + y b - k else 0) ≤
      p * (∑ a, x a) + q * (∑ b, y b) - (Fintype.card A : ℚ) * p * k := by
  have hx : (∑ a, ∑ b, m a b * x a) = p * ∑ a, x a := by
    calc
      _ = ∑ a, (∑ b, m a b) * x a := by simp_rw [sum_mul]
      _ = p * ∑ a, x a := by simp_rw [hRows, mul_sum]
  have hy : (∑ a, ∑ b, m a b * y b) = q * ∑ b, y b := by
    rw [sum_comm]
    calc
      _ = ∑ b, (∑ a, m a b) * y b := by simp_rw [sum_mul]
      _ = q * ∑ b, y b := by simp_rw [hCols, mul_sum]
  have hk : (∑ a, ∑ b, m a b * k) = (Fintype.card A : ℚ) * p * k := by
    calc
      _ = ∑ a, (∑ b, m a b) * k := by simp_rw [sum_mul]
      _ = _ := by
        simp [hRows, nsmul_eq_mul, mul_assoc]
  have hp (a : A) (b : B) :
      2 * (if R a b then x a + y b - k else 0) ≤ m a b * (x a + y b - k) := by
    by_cases h : R a b
    · simpa [h] using mul_le_mul_of_nonneg_right (hLower a b h) (hDefect a b h)
    · simp [h, hOff a b h]
  calc
    _ = ∑ a, ∑ b, 2 * (if R a b then x a + y b - k else 0) := by simp [mul_sum]
    _ ≤ ∑ a, ∑ b, m a b * (x a + y b - k) := sum_le_sum fun a _ => sum_le_sum fun b _ => hp a b
    _ = _ := by
      simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
      rw [hx, hy, hk]

/-- Apply the deficit estimate to the uniform transport on a dense relation. -/
theorem dense_relation_pair_defect
    (R : A → B → Prop) [DecidableRel R] (D : ℕ)
    (hA : 4 * D ≤ Fintype.card A) (hB : 4 * D ≤ Fintype.card B)
    (hmissRow : ∀ a : A, (univ.filter fun b : B => ¬R a b).card ≤ D)
    (hmissColumn : ∀ b : B, (univ.filter fun a : A => ¬R a b).card ≤ D)
    (x : A → ℚ) (y : B → ℚ) (k : ℚ)
    (hDefect : ∀ a b, R a b → 0 ≤ x a + y b - k) :
    2 * (∑ a, ∑ b, if R a b then x a + y b - k else 0) ≤
      (3 * (Fintype.card B : ℚ)) * (∑ a, x a) +
        (3 * (Fintype.card A : ℚ)) * (∑ b, y b) -
        (Fintype.card A : ℚ) * (3 * (Fintype.card B : ℚ)) * k := by
  obtain ⟨m, hlo, hoff, hrow, hcol⟩ :=
    lower_bounded_uniform_transport R D hA hB hmissRow hmissColumn
  refine pair_defect_le_weighted_deficit R (fun a b => (m a b : ℚ)) x y k _ _ ?_ ?_ ?_ ?_ hDefect
  · intro a b h
    exact_mod_cast hlo a b h
  · intro a b h
    exact_mod_cast hoff a b h
  · intro a
    exact_mod_cast hrow a
  · intro b
    exact_mod_cast hcol b

#print axioms pair_defect_le_weighted_deficit
#print axioms dense_relation_pair_defect

end DLP.PaperC
