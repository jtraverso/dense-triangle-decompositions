import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Test identifiers consist of a target together with at most k
root-label pairs. Targets may distinguish test families that use the
same root-label pairs. -/
theorem reserve_card_star_tests {Q C V L : Type*} [Fintype C] [Fintype V] [Fintype L]
    (tests : Finset Q) (encode : Q → C × Finset (V × L)) (k n : ℕ)
    (hInjective : Set.InjOn encode tests)
    (hSize : ∀ q ∈ tests, (encode q).2.card ≤ k)
    (hn : Fintype.card V ≤ n) (hn₀ : 1 ≤ n) (hLabels : 1 ≤ Fintype.card L) :
    tests.card ≤ (Fintype.card C * (k+1) * Fintype.card L^k) * n^k := by
  let w : Finset (V × L) := univ
  let levels := (range (k+1)).biUnion (fun j => w.powersetCard j)
  have hMap : Set.MapsTo encode tests ((univ : Finset C) ×ˢ levels : Finset _) := by
    intro q hq
    change encode q ∈ (univ : Finset C) ×ˢ levels
    refine mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨(encode q).2.card,?_⟩⟩
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (hSize q hq)),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have hLevels : levels.card ≤ (k+1) * (n * Fintype.card L)^k := calc
    _ ≤ ∑ j ∈ range (k+1), (w.powersetCard j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range (k+1), (n * Fintype.card L)^k := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard,show w.card = Fintype.card V * Fintype.card L by simp [w]]
      have he : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      have hb : 1 ≤ n * Fintype.card L := by
        simpa using Nat.mul_le_mul hn₀ hLabels
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hn) _).trans (Nat.pow_le_pow_right hb he))
    _ = _ := by simp
  calc
    _ ≤ ((univ : Finset C) ×ˢ levels).card := card_le_card_of_injOn encode hMap hInjective
    _ = Fintype.card C * levels.card := by simp
    _ ≤ Fintype.card C * ((k+1) * (n * Fintype.card L)^k) := Nat.mul_le_mul_left _ hLevels
    _ = _ := by simp only [mul_pow]; ac_rfl

#print axioms reserve_card_star_tests

end DLP.PaperC
