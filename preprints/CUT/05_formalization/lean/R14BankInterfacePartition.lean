module

public import R14ParityBankChain
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace DLP.IntegralAudit
open Finset

noncomputable section
open Classical

/-- Give each internal interface in R14 §7 to the cell that pays for it.
The exact fibre of that assignment contains the interfaces requested
by the existing carry recurrence. -/
theorem bank_interface_partition (s : ℕ → Bool) (r : ℕ)
    (hodd : (r+1) % 2 = 1) (heven : (∑ i ∈ range (r+1), bit (s i)) % 2 = 0) :
    ∃ owner : ℕ → ℕ,
      (∀ j ∈ Ico 1 (r+1), owner j ∈ range (r+1)) ∧
      ∀ i ∈ range (r+1), (Ico 1 (r+1)).filter (fun j => owner j = i) =
        (if !(bankCarry s i) then {i} else ∅) ∪
          (if bankCarry s (i+1) then {i+1} else ∅) := by
  let x := bankCarry s
  have hx₀ : x 0 = true := rfl
  have hxₙ : x (r+1) = false := bankCarry_end s r hodd heven
  let owner (j : ℕ) := if x j then j-1 else j
  refine ⟨owner, ?_, ?_⟩
  · intro j hj
    obtain ⟨_,hj⟩ := mem_Ico.mp hj
    apply mem_range.mpr
    dsimp only [owner]
    split_ifs <;> omega
  · intro i hi
    have hi' := mem_range.mp hi
    ext j
    have hl : j ∈ (if !(x i) then ({i} : Finset ℕ) else ∅) ↔ j = i ∧ x i = false := by
      cases x i <;> simp
    have hr : j ∈ (if x (i+1) then ({i+1} : Finset ℕ) else ∅) ↔ j = i+1 ∧ x (i+1) = true := by
      cases x (i+1) <;> simp
    change j ∈ (Ico 1 (r+1)).filter (fun j => owner j = i) ↔
      j ∈ (if !(x i) then {i} else ∅) ∪ (if x (i+1) then {i+1} else ∅)
    rw [mem_filter,mem_union,hl,hr]
    constructor
    · rintro ⟨hj,hji⟩
      have hj₁ := (mem_Ico.mp hj).1
      cases hjx : x j with
      | false =>
        have hji' : j = i := by simpa [owner,hjx] using hji
        exact Or.inl ⟨hji',hji' ▸ hjx⟩
      | true =>
        have hj' : j-1=i := by simpa [owner,hjx] using hji
        have hji' : j=i+1 := by omega
        exact Or.inr ⟨hji',hji' ▸ hjx⟩
    · rintro (⟨hji,hx⟩ | ⟨hji,hx⟩)
      · subst j
        have hi₀ : i ≠ 0 := fun h => by simp [h,hx₀] at hx
        exact ⟨mem_Ico.mpr ⟨by omega,hi'⟩, by simp [owner,hx]⟩
      · subst j
        have hin : i+1 ≠ r+1 := fun h => by simp [h,hxₙ] at hx
        exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩, by simp [owner,hx]⟩

end
end DLP.IntegralAudit

#print axioms DLP.IntegralAudit.bank_interface_partition

