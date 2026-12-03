module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace DLP.Round14
open Finset

/-- Summing anchor counts counts each unordered triangle three times. -/
theorem sum_triangle_anchor_counts {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (hF : ∀ T ∈ F, T.card = 3) :
    (∑ v : V, (F.filter fun T => v ∈ T).card) = 3 * F.card := by
  calc
    _ = ∑ v : V, ∑ T ∈ F, if v ∈ T then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro v _
      rw [card_filter]
    _ = ∑ T ∈ F, ∑ v : V, if v ∈ T then (1 : ℕ) else 0 := sum_comm
    _ = ∑ T ∈ F, (3 : ℕ) := by
      apply sum_congr rfl
      intro T hT
      rw [← card_filter, filter_mem_eq_inter, univ_inter, hF T hT]
    _ = _ := by simp [Nat.mul_comm]

/-- A uniform lower bound on the count at each selected anchor gives a
lower bound on the total unordered supply. -/
theorem triangle_supply_of_anchors {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (hF : ∀ T ∈ F, T.card = 3)
    (A : Finset V) (m : ℕ) (hm : ∀ v ∈ A, m ≤ (F.filter fun T => v ∈ T).card) :
    A.card * m ≤ 3 * F.card := by
  rw [← sum_triangle_anchor_counts F hF]
  calc
    A.card * m = ∑ _v ∈ A, m := by simp
    _ ≤ ∑ v ∈ A, (F.filter fun T => v ∈ T).card := sum_le_sum hm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

/-- Numerical conclusion of the R14.5 count once the local anchored
partner bounds have been proved. The per-anchor bound uses unordered pairs. -/
theorem cubic_supply_of_anchor_budgets {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) (hF : ∀ T ∈ F, T.card = 3)
    (A : Finset V) (m : ℕ) (n : ℝ) (hn : 0 ≤ n)
    (hA : (27/50 : ℝ)*n ≤ A.card)
    (hm : (81/2500 : ℝ)*n^2 ≤ m)
    (hanchor : ∀ v ∈ A, m ≤ (F.filter fun T => v ∈ T).card) :
    n^3/200 ≤ (F.card : ℝ) := by
  have hcount : (A.card : ℝ)*m ≤ 3*F.card := by
    exact_mod_cast triangle_supply_of_anchors F hF A m hanchor
  have hprod := mul_le_mul hA hm
    (show 0 ≤ (81/2500 : ℝ)*n^2 by positivity) (show 0 ≤ (A.card : ℝ) by positivity)
  nlinarith only [hprod, hcount, pow_nonneg hn 3]

end DLP.Round14

#print axioms DLP.Round14.sum_triangle_anchor_counts
#print axioms DLP.Round14.triangle_supply_of_anchors
#print axioms DLP.Round14.cubic_supply_of_anchor_budgets
