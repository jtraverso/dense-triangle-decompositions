import ThreeBlockPlacementSwitch

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Count different pairs in the table that do not occur in the
existing packing. This potential detects both repeated and used pairs. -/
noncomputable def placementCleanPairs {Row Pair : Type*} (rows : Finset Row)
    (f : Row → Pair) (used : Finset Pair) : Finset Pair :=
  (rows.image f) \ used

/-- Replacing two rows' entries by distinct fresh pairs cannot lower
the number of clean pairs. If the first old pair was used or repeated,
the number of clean pairs increases strictly. -/
theorem placement_pair_repair {Row Pair : Type*} (rows : Finset Row)
    (f g : Row → Pair) (used : Finset Pair)
    {r s : Row} (hr : r ∈ rows) (hs : s ∈ rows) (hrs : r ≠ s)
    (hSame : ∀ w ∈ rows, w ≠ r → w ≠ s → g w = f w)
    (hNewR : g r ∉ rows.image f) (hNewS : g s ∉ rows.image f)
    (hUsedR : g r ∉ used) (hUsedS : g s ∉ used) (hDistinct : g r ≠ g s) :
    (placementCleanPairs rows f used).card ≤ (placementCleanPairs rows g used).card ∧
    ((f r ∈ used ∨ ∃ w ∈ rows, w ≠ r ∧ f w = f r) →
      (placementCleanPairs rows f used).card < (placementCleanPairs rows g used).card) := by
  let core := (rows.erase r).erase s
  let kept := placementCleanPairs core f used
  have hCore (w : Row) : w ∈ core ↔ w ∈ rows ∧ w ≠ r ∧ w ≠ s := by
    simp only [core,mem_erase]
    tauto
  have hOldSplit : placementCleanPairs rows f used ⊆ insert (f r) (insert (f s) kept) := by
    intro z hz
    obtain ⟨hImage,hUsed⟩ := mem_sdiff.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hImage
    by_cases hwr : w = r
    · subst w
      exact mem_insert_self _ _
    by_cases hws : w = s
    · subst w
      exact mem_insert_of_mem (mem_insert_self _ _)
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_sdiff.mpr ⟨mem_image.mpr ⟨w,(hCore w).2 ⟨hw,hwr,hws⟩,rfl⟩,hUsed⟩))
  have hNewSplit : insert (g r) (insert (g s) kept) ⊆ placementCleanPairs rows g used := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_sdiff.mpr ⟨mem_image.mpr ⟨r,hr,rfl⟩,hUsedR⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_sdiff.mpr ⟨mem_image.mpr ⟨s,hs,rfl⟩,hUsedS⟩
    obtain ⟨hImage,hUsed⟩ := mem_sdiff.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hImage
    obtain ⟨hw,hwr,hws⟩ := (hCore w).1 hw
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨w,hw,hSame w hw hwr hws⟩,hUsed⟩
  have hKept : kept ⊆ rows.image f := by
    intro z hz
    obtain ⟨w,hw,hEq⟩ := mem_image.mp (mem_sdiff.mp hz).1
    exact mem_image.mpr ⟨w,((hCore w).1 hw).1,hEq⟩
  have hNewLower : kept.card + 2 ≤ (placementCleanPairs rows g used).card := by
    have hgS : g s ∉ kept := fun h => hNewS (hKept h)
    have hgR : g r ∉ insert (g s) kept := by
      simp only [mem_insert,not_or]
      exact ⟨hDistinct,fun h => hNewR (hKept h)⟩
    have h := card_le_card hNewSplit
    rw [card_insert_of_notMem hgR,card_insert_of_notMem hgS] at h
    omega
  constructor
  · have h := card_le_card hOldSplit
    have h₁ := card_insert_le (f r) (insert (f s) kept)
    have h₂ := card_insert_le (f s) kept
    omega
  · intro hBad
    have hSmall : placementCleanPairs rows f used ⊆ insert (f s) kept := by
      intro z hz
      rcases mem_insert.mp (hOldSplit hz) with rfl | hz'
      · rcases hBad with hUsed | ⟨w,hw,hwr,heq⟩
        · exact ((mem_sdiff.mp hz).2 hUsed).elim
        by_cases hws : w = s
        · subst w
          exact mem_insert.mpr (Or.inl heq.symm)
        · exact mem_insert_of_mem (mem_sdiff.mpr
            ⟨mem_image.mpr ⟨w,(hCore w).2 ⟨hw,hwr,hws⟩,heq⟩,(mem_sdiff.mp hz).2⟩)
      · exact hz'
    have h := card_le_card hSmall
    have h₁ := card_insert_le (f s) kept
    omega

#print axioms placement_pair_repair

end DLP.PaperC
