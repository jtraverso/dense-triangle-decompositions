import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable def reserveLabelScore {L : Type*} (v : Option L) (l : L) : ℤ :=
  if v = some l then 1 else 0

noncomputable def reserveRowCount {R C L : Type*} [Fintype C] (A : R → C → Option L) (r : R) (l : L) : ℤ :=
  ∑ c : C, reserveLabelScore (A r c) l

noncomputable def reserveColumnCount {R C L : Type*} [Fintype R] (A : R → C → Option L) (c : C) (l : L) : ℤ :=
  ∑ r : R, reserveLabelScore (A r c) l

noncomputable def reserveSplice {R C L : Type*} (A : R → C → Option L) (S : Finset R)
    (col : C) (new : R → L) (r : R) (c : C) : Option L :=
  if r ∈ S ∧ c = col then some (new r) else A r c

/-- A row has one label for each available entry. -/
theorem reserve_row_count_sum {R C L : Type*} [Fintype C] [Fintype L]
    (A : R → C → Option L) (r : R) :
    (∑ l : L, reserveRowCount A r l) = ∑ c : C, if (A r c).isSome then (1 : ℤ) else 0 := by
  unfold reserveRowCount
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  cases he : A r c with
  | none => simp [reserveLabelScore]
  | some j =>
    simp only [reserveLabelScore,Option.some.injEq,Option.isSome_some,ite_true]
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · simp

/-- A replacement of some labels by some labels preserves the set of
available physical positions. -/
theorem reserve_splice_support {R C L : Type*} (A : R → C → Option L)
    (S : Finset R) (col : C) (old new : R → L) (hOld : ∀ r ∈ S, A r col = some (old r))
    (r : R) (c : C) : (reserveSplice A S col new r c).isSome = (A r c).isSome := by
  by_cases h : r ∈ S ∧ c = col
  · obtain ⟨hr,rfl⟩ := h
    simp [reserveSplice,hr,hOld]
  · simp [reserveSplice,h]

theorem reserve_splice_row_delta {R C L : Type*} [Fintype C]
    (A : R → C → Option L) (S : Finset R) (col : C) (old new : R → L)
    (hOld : ∀ r ∈ S, A r col = some (old r)) (r : R) (l : L) :
    reserveRowCount (reserveSplice A S col new) r l - reserveRowCount A r l =
      if r ∈ S then reserveLabelScore (some (new r)) l - reserveLabelScore (some (old r)) l else 0 := by
  unfold reserveRowCount
  rw [← sum_sub_distrib,sum_eq_single col]
  · by_cases hr : r ∈ S <;> simp [reserveSplice,hr,hOld]
  · intro c _ hc
    simp [reserveSplice,hc]
  · simp

/-- A replacement in a column preserves all of its label counts when
the old and new multisets of labels on the selected rows are equal. -/
theorem reserve_splice_column_count {R C L : Type*} [Fintype R]
    (A : R → C → Option L) (S : Finset R) (col : C) (old new : R → L)
    (hOld : ∀ r ∈ S, A r col = some (old r))
    (hCount : ∀ l, (S.filter (fun r => old r = l)).card = (S.filter (fun r => new r = l)).card)
    (c : C) (l : L) : reserveColumnCount (reserveSplice A S col new) c l = reserveColumnCount A c l := by
  by_cases hc : c = col
  · subst c
    have hFiltered (kind : R → L) :
        (∑ r ∈ S, reserveLabelScore (some (kind r)) l) = ((S.filter (fun r => kind r = l)).card : ℤ) := by
      calc
        _ = ∑ _ ∈ S.filter (fun r => kind r = l), (1 : ℤ) := by
          rw [sum_filter]
          apply sum_congr rfl
          intro r _
          by_cases h : kind r = l <;> simp [reserveLabelScore,h]
        _ = _ := by simp
    apply sub_eq_zero.mp
    unfold reserveColumnCount
    rw [← sum_sub_distrib]
    have he :
        (∑ r : R, (reserveLabelScore (reserveSplice A S col new r col) l -
          reserveLabelScore (A r col) l)) =
          ∑ r ∈ S, (reserveLabelScore (some (new r)) l - reserveLabelScore (some (old r)) l) := by
      have hS : (univ : Finset R).filter (fun r => r ∈ S) = S := by ext r; simp
      rw [← hS,sum_filter]
      apply sum_congr rfl
      intro r _
      by_cases hr : r ∈ S <;> simp [reserveSplice,hr,hOld]
    rw [he,sum_sub_distrib,hFiltered,hFiltered,hCount,sub_self]
  · unfold reserveColumnCount
    apply sum_congr rfl
    intro r _
    simp [reserveSplice,hc]

#print axioms reserve_row_count_sum
#print axioms reserve_splice_support
#print axioms reserve_splice_row_delta
#print axioms reserve_splice_column_count

end DLP.PaperC
