import ThreeBlockReserveDensityGaps

namespace DLP.PaperC

open Finset

/-- One density gap works for every pair in the current group. The
number of candidate gaps depends only on the number of pairs and the
maximum number of labels at a pair. -/
theorem reserve_classify_group_rates {P : Type*} {L : P → Type*}
    (pairs : Finset P) (labels : ∀ p, Finset (L p)) (rate : ∀ p, L p → ℝ)
    (q : ℕ) (hSize : ∀ p ∈ pairs, (labels p).card ≤ q)
    (a : ℕ → ℝ) (ha : StrictAnti a) :
    ∃ i < pairs.card*q+1, ∀ p ∈ pairs, ∀ l ∈ labels p, rate p l < a (i+1) ∨ a i ≤ rate p l := by
  classical
  obtain ⟨i,hi,hGap⟩ := reserve_classify_pair_rates (pairs.sigma labels)
    (fun z => rate z.1 z.2) a ha
  have hCard : (pairs.sigma labels).card ≤ pairs.card*q := by
    rw [card_sigma]
    calc
      _ ≤ ∑ _p ∈ pairs, q := sum_le_sum hSize
      _ = _ := by simp
  exact ⟨i,hi.trans_le (Nat.add_le_add_right hCard 1),
    fun p hp l hl => hGap ⟨p,l⟩ (mem_sigma.mpr ⟨hp,hl⟩)⟩

#print axioms reserve_classify_group_rates

end DLP.PaperC
