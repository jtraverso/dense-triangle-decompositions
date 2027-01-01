module

public import R14BankInstalledPairs
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace DLP.Round14
open Finset IntegralAudit

noncomputable section
open Classical

/-- Terminals present before choosing a selector, including the dummy
terminal exactly when R14 §7 calls for it. -/
def bankTerminalSlots (m h : ℕ) : Finset ℕ :=
  range m ∪ if (m-h)%2 = 1 then {m} else ∅

/-- The three slots in a cell, with the absent boundary roots removed. -/
def bankCellSlots (m h i : ℕ) : Finset (Fin 3) :=
  univ.filter (fun j => (j = 0 ∧ i ∈ bankTerminalSlots m h) ∨
    (j = 1 ∧ 0 < i) ∨ (j = 2 ∧ i+1 < bankLength m h))

/-- The pair gadgets are indexed by a cell and one pair of its roots. -/
def bankPairIndices (m h : ℕ) : Finset (ℕ × Finset (Fin 3)) :=
  (range (bankLength m h)).biUnion (fun i => ((bankCellSlots m h i).powersetCard 2).image (Prod.mk i))

theorem bank_requests_subset_terminal_slots (m h : ℕ) (Q : Finset ℕ) :
    bankRequests m h Q ⊆ bankTerminalSlots m h := by
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · exact mem_union_left _ (mem_sdiff.mp hi).1
  · exact mem_union_right _ hi

private theorem bank_cell_pair_count (m h i : ℕ) :
    (((bankCellSlots m h i).powersetCard 2).image (Prod.mk i)).card ≤ 3 := by
  refine card_image_le.trans ?_
  rw [card_powersetCard]
  have hc : (bankCellSlots m h i).card ≤ 3 := by
    exact (card_le_card (subset_univ _)).trans_eq (by simp)
  exact (Nat.choose_le_choose 2 hc).trans (by decide)

/-- The global bank installs at most three pair gadgets in each cell. -/
theorem bank_pair_count (m h : ℕ) :
    (bankPairIndices m h).card ≤ 3*bankLength m h := by
  unfold bankPairIndices
  simpa [Nat.mul_comm] using
    (card_biUnion_le_card_mul (range (bankLength m h)) _ 3
      (fun i _ => bank_cell_pair_count m h i))

/-- Bound the root roles through a vertex by the terminal and interface
loads. An interface can be used from the cell on either side. -/
theorem bank_pair_vertex_budget {V : Type*} (m h : ℕ)
    (terminal face : ℕ → Finset V) (w : V) :
    ((bankPairIndices m h).filter (fun a =>
      ∃ j ∈ a.2, w ∈ (![terminal a.1,face a.1,face (a.1+1)] : Fin 3 → Finset V) j)).card ≤
    3*((bankTerminalSlots m h).filter (fun i => w ∈ terminal i)).card +
      6*((Ico 1 (bankLength m h)).filter (fun i => w ∈ face i)).card := by
  let T := (bankTerminalSlots m h).filter (fun i => w ∈ terminal i)
  let I := (Ico 1 (bankLength m h)).filter (fun i => w ∈ face i)
  let cells := T ∪ I ∪ I.image (fun j => j-1)
  let row (i : ℕ) := ((bankCellSlots m h i).powersetCard 2).image (Prod.mk i)
  have hsub : ((bankPairIndices m h).filter (fun a =>
      ∃ j ∈ a.2, w ∈ (![terminal a.1,face a.1,face (a.1+1)] : Fin 3 → Finset V) j)) ⊆
      cells.biUnion row := by
    intro a ha
    obtain ⟨ha,j,hj,hw⟩ := mem_filter.mp ha
    obtain ⟨i,hi,hrow⟩ := mem_biUnion.mp ha
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hrow
    have hj' := (mem_powersetCard.mp hU).1 hj
    have hi' := mem_range.mp hi
    have hs : i ∈ cells := by
      simp only [bankCellSlots,mem_filter,mem_univ,true_and] at hj'
      rcases hj' with ⟨e,hT⟩ | ⟨e,hI⟩ | ⟨e,hI⟩
      · subst j
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hT,hw⟩))
      · subst j
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hI,hi'⟩,hw⟩))
      · subst j
        have hright : i+1 ∈ I := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hI⟩,hw⟩
        exact mem_union_right _ (mem_image.mpr ⟨i+1,hright,by omega⟩)
    exact mem_biUnion.mpr ⟨i,hs,mem_image_of_mem _ hU⟩
  have hcount : cells.card ≤ T.card + I.card + I.card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  have hrows := card_biUnion_le_card_mul cells row 3 (fun i _ => bank_cell_pair_count m h i)
  have h := (card_le_card hsub).trans (hrows.trans (Nat.mul_le_mul_right 3 hcount))
  change _ ≤ 3*T.card + 6*I.card
  omega

end
end DLP.Round14

#print axioms DLP.Round14.bank_requests_subset_terminal_slots
#print axioms DLP.Round14.bank_pair_count
#print axioms DLP.Round14.bank_pair_vertex_budget
