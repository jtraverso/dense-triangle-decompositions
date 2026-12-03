import ThreeBlockPlacementColumnCounts
import ThreeBlockPlacementColumn
import ThreeBlockReserveColumnCorrection
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Put the prescribed multiplicities on the actual available rows of
a column. The order used to represent them is immaterial to shuffling. -/
theorem reserve_column_word {R L : Type*} [Fintype L]
    (A : Finset R) (d : L → ℕ) (hTotal : ∑ l, d l = A.card) :
    ∃ word : (↥A) → L, ∀ l, (univ.filter (fun r => word r = l)).card = d l := by
  obtain ⟨w,hW⟩ := placement_column_of_degrees d A.card hTotal
  let e : (↥A) ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  refine ⟨w ∘ e,fun l => ?_⟩
  rw [← hW l]
  refine card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩
  · intro r _ s _ he
    exact e.injective he
  · intro t ht
    exact ⟨e.symm t,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp ht).2⟩,e.apply_symm_apply t⟩

/-- Permute only available entries. All samples constructed from
these column words have exact column counts. -/
def reserveShuffledAssignment {R C L : Type*}
    (live : C → Finset R) (word : ∀ c, (↥(live c)) → L)
    (sample : ∀ c, Equiv.Perm (↥(live c))) (r : R) (c : C) : Option L :=
  if h : r ∈ live c then some (word c (sample c ⟨r,h⟩)) else none

theorem reserve_shuffled_assignment_support {R C L : Type*}
    (live : C → Finset R) (word : ∀ c, (↥(live c)) → L)
    (sample : ∀ c, Equiv.Perm (↥(live c))) (r : R) (c : C) :
    (reserveShuffledAssignment live word sample r c).isSome ↔ r ∈ live c := by
  by_cases h : r ∈ live c <;> simp [reserveShuffledAssignment,h]

theorem reserve_shuffled_assignment_col_count {R C L : Type*} [Fintype R]
    (live : C → Finset R) (word : ∀ c, (↥(live c)) → L)
    (sample : ∀ c, Equiv.Perm (↥(live c))) (c : C) (l : L) :
    reserveColumnCount (reserveShuffledAssignment live word sample) c l =
      ((univ.filter (fun r => word c r = l)).card : ℤ) := by
  unfold reserveColumnCount reserveLabelScore
  rw [sum_boole]
  have h := reserve_column_permuted_count (word c) (sample c) l
  rw [← h]
  congr 1
  refine card_bij (fun r hr => ⟨r,?_⟩) ?_ ?_ ?_
  · have hr' := (mem_filter.mp hr).2
    by_contra hn
    simp [reserveShuffledAssignment,hn] at hr'
  · intro r hr
    have hLive : r ∈ live c := by
      by_contra hn
      have hr' := (mem_filter.mp hr).2
      simp [reserveShuffledAssignment,hn] at hr'
    exact mem_filter.mpr ⟨mem_univ _,by
      have hr' := (mem_filter.mp hr).2
      simpa [reserveShuffledAssignment,hLive] using hr'⟩
  · intro r _ s _ he
    exact congrArg Subtype.val he
  · intro r hr
    refine ⟨r.1,mem_filter.mpr ⟨mem_univ _,?_⟩,Subtype.ext rfl⟩
    simpa [reserveShuffledAssignment,r.2] using (mem_filter.mp hr).2

#print axioms reserve_column_word
#print axioms reserve_shuffled_assignment_col_count

end

end DLP.PaperC
