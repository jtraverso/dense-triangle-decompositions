import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Pick an initial witnessing column with unused entries in all
selected rows and enough remaining capacity for the whole exchange.
The total work bound counts entries with repetitions. -/
theorem reserve_repair_pick_column {R C : Type*} [Fintype R] [Fintype C]
    (changes : R → C → ℕ) (S : Finset R) (witnesses : Finset C)
    (k rowCap columnCap badCap : ℕ)
    (hS : S.card ≤ k) (hRows : ∀ r, ∑ c : C, changes r c ≤ rowCap)
    (hTotal : Fintype.card R * rowCap < (columnCap + 1 - k) * (badCap + 1))
    (hWitness : k * rowCap + badCap < witnesses.card) :
    ∃ c ∈ witnesses, (∀ r ∈ S, changes r c = 0) ∧
      (∑ r : R, changes r c) + S.card ≤ columnCap := by
  let load (c : C) := ∑ r : R, changes r c
  let exhausted := (univ : Finset C).filter (fun c => columnCap < load c + k)
  let touched (r : R) := (univ : Finset C).filter (fun c => changes r c ≠ 0)
  let U := S.biUnion touched
  have hLoad : (∑ c : C, load c) ≤ Fintype.card R * rowCap := by
    change (∑ c : C, ∑ r : R, changes r c) ≤ _
    rw [sum_comm]
    calc
      _ ≤ ∑ _ : R, rowCap := sum_le_sum (fun r _ => hRows r)
      _ = _ := by simp [Nat.mul_comm]
  have hLower : (columnCap + 1 - k) * exhausted.card ≤ ∑ c : C, load c := by
    calc
      _ = ∑ _ ∈ exhausted, (columnCap + 1 - k) := by simp [Nat.mul_comm]
      _ ≤ ∑ c ∈ exhausted, load c := by
        apply sum_le_sum
        intro c hc
        have h := (mem_filter.mp hc).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hExhausted : exhausted.card ≤ badCap := by
    by_contra! h
    have he := Nat.mul_le_mul_left (columnCap + 1 - k) (show badCap+1 ≤ exhausted.card by omega)
    exact (not_le_of_gt hTotal) (he.trans (hLower.trans hLoad))
  have hTouched (r : R) : (touched r).card ≤ rowCap := by
    calc
      _ = ∑ _ ∈ touched r, (1 : ℕ) := by simp
      _ ≤ ∑ c ∈ touched r, changes r c := by
        apply sum_le_sum
        intro c hc
        exact Nat.pos_of_ne_zero (mem_filter.mp hc).2
      _ ≤ ∑ c : C, changes r c := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := hRows r
  have hU : U.card ≤ k * rowCap := by
    calc
      _ ≤ ∑ r ∈ S, (touched r).card := card_biUnion_le
      _ ≤ ∑ _ ∈ S, rowCap := sum_le_sum (fun r _ => hTouched r)
      _ = S.card * rowCap := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right rowCap hS
  have hBad : (U ∪ exhausted).card < witnesses.card :=
    ((card_union_le U exhausted).trans (Nat.add_le_add hU hExhausted)).trans_lt hWitness
  obtain ⟨c,hc,hn⟩ := not_subset.mp (fun h => (not_le_of_gt hBad) (card_le_card h))
  refine ⟨c,hc,?_,?_⟩
  · intro r hr
    by_contra h
    exact hn (mem_union_left _ (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
  · have h : load c + k ≤ columnCap := by
      by_contra! hh
      exact hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
    exact (Nat.add_le_add_left hS (load c)).trans h

#print axioms reserve_repair_pick_column

end DLP.PaperC
