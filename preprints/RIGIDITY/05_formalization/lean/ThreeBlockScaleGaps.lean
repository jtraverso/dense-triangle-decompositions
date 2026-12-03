import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic

namespace DLP.PaperC

open Finset

/-- A finite collection of pairwise disjoint bins with more indices than
observations contains an empty bin. This applies to both size gaps and
count gaps. -/
theorem exists_empty_bin {α ι : Type*} (observations : Finset α)
    (indices : Finset ι) (inBin : ι → α → Prop)
    (hUnique : ∀ i ∈ indices, ∀ j ∈ indices, ∀ x ∈ observations,
      inBin i x → inBin j x → i = j)
    (hSize : observations.card < indices.card) :
    ∃ i ∈ indices, ∀ x ∈ observations, ¬ inBin i x := by
  classical
  by_contra h
  push Not at h
  let pick (i : ↥indices) : ↥observations :=
    ⟨Classical.choose (h i i.property), (Classical.choose_spec (h i i.property)).1⟩
  have hin (i : ↥indices) : inBin i (pick i) := (Classical.choose_spec (h i i.property)).2
  have hinj : Function.Injective pick := by
    intro i j he
    apply Subtype.ext
    exact hUnique i i.property j j.property (pick i) (pick i).property (hin i)
      (by rw [he]; exact hin j)
  have hc := Fintype.card_le_of_injective pick hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  exact (Nat.not_le_of_lt hSize) hc

/-- Strictly decreasing thresholds give pairwise disjoint successive
half-open intervals. -/
theorem gap_unique {α : Type*} [LinearOrder α] (a : ℕ → α)
    (ha : StrictAnti a) {i j : ℕ} {x : α}
    (hi : a (i+1) ≤ x ∧ x < a i) (hj : a (j+1) ≤ x ∧ x < a j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge (hi.1.trans' (ha.antitone (Nat.succ_le_of_lt h)))) hj.2)
  · exact h
  · exact False.elim ((not_lt_of_ge (hj.1.trans' (ha.antitone (Nat.succ_le_of_lt h)))) hi.2)

theorem exists_empty_scale_gap {α : Type*} [LinearOrder α] (observations : Finset α)
    (a : ℕ → α) (ha : StrictAnti a) :
    ∃ i < observations.card + 1, ∀ x ∈ observations, ¬ (a (i+1) ≤ x ∧ x < a i) := by
  obtain ⟨i, hi, h⟩ := exists_empty_bin observations (range (observations.card + 1))
    (fun i x => a (i+1) ≤ x ∧ x < a i)
    (fun _ _ _ _ _ _ hi hj => gap_unique a ha hi hj) (by simp)
  exact ⟨i, mem_range.mp hi, h⟩

#print axioms exists_empty_bin
#print axioms exists_empty_scale_gap

end DLP.PaperC
