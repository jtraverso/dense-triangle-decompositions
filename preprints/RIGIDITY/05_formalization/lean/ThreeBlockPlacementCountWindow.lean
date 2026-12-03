import ThreeBlockScaleNaming

namespace DLP.PaperC

open Finset

/-- A finite sequence of count thresholds lets the upper endpoint
absorb any placement bounds already fixed at the lower endpoint.
Only the number of distinct type counts matters in the gap search. -/
theorem placement_choose_absolute_count_window (q : ℕ) (needed : ℕ → ℕ) :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ StrictMono a ∧ (∀ i, needed (a i) < a (i+1)) ∧
      ∀ values : Finset ℕ, values.card ≤ q →
        ∃ i ≤ q, ∀ p ∈ values, p < a i ∨ a (i+1) ≤ p := by
  obtain ⟨r,hr,hOrder,hNeeded⟩ := scale_choose_naming_thresholds 1 (fun n => needed (n+1))
  let a (i : ℕ) := r i+1
  have hMono : StrictMono a := fun _ _ h => Nat.add_lt_add_right (hOrder h) 1
  refine ⟨a,by simp [a,hr],hMono,?_,?_⟩
  · intro i
    have h : needed (a i) < r (i+1) := by simpa only [a,Nat.one_mul] using hNeeded i
    exact h.trans_le (Nat.le_succ _)
  · intro values hSize
    obtain ⟨i,hi,hEmpty⟩ := exists_empty_bin values (range (q+1))
      (fun i p => a i ≤ p ∧ p < a (i+1))
      (fun i _ j _ p _ hi hj => by
        rcases lt_trichotomy i j with hij | he | hji
        · exact (not_lt_of_ge ((hMono.monotone (Nat.succ_le_of_lt hij)).trans hj.1) hi.2).elim
        · exact he
        · exact (not_lt_of_ge ((hMono.monotone (Nat.succ_le_of_lt hji)).trans hi.1) hj.2).elim)
      (by rw [card_range]; exact Nat.lt_succ_of_le hSize)
    refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),fun p hp => ?_⟩
    by_cases h : p < a i
    · exact Or.inl h
    · exact Or.inr (not_lt.mp (fun h' => hEmpty p hp ⟨not_lt.mp h,h'⟩))

#print axioms placement_choose_absolute_count_window

end DLP.PaperC
