import ThreeBlockReserveColumnCorrection

namespace DLP.PaperC

open Finset
open scoped Classical

theorem reserve_hamming_triangle {A B : Type*} [Fintype A] [DecidableEq B] (f g h : A → B) :
    (univ.filter (fun a => f a ≠ h a)).card ≤
      (univ.filter (fun a => f a ≠ g a)).card + (univ.filter (fun a => g a ≠ h a)).card := by
  have hSub : (univ : Finset A).filter (fun a => f a ≠ h a) ⊆
      (univ.filter (fun a => f a ≠ g a)) ∪ (univ.filter (fun a => g a ≠ h a)) := by
    intro a ha
    obtain ⟨_,hn⟩ := mem_filter.mp ha
    by_cases hf : f a = g a
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun hg => hn (hf.trans hg)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hf⟩)
  exact (card_le_card hSub).trans (card_union_le _ _)

/-- A modification changes any one row label count by at most the
number of modified entries in that row. -/
theorem reserve_row_count_change {R C L : Type*} [Fintype C]
    (A B : R → C → Option L) (r : R) (l : L) :
    reserveRowCount B r l ≤ reserveRowCount A r l +
      ((univ.filter (fun c => A r c ≠ B r c)).card : ℤ) := by
  have hCount : ((univ.filter (fun c => A r c ≠ B r c)).card : ℤ) =
      ∑ c : C, if A r c ≠ B r c then (1 : ℤ) else 0 := by
    calc
      _ = ∑ _ ∈ (univ : Finset C).filter (fun c => A r c ≠ B r c), (1 : ℤ) := by simp
      _ = _ := by rw [sum_filter]
  unfold reserveRowCount
  rw [hCount,← sum_add_distrib]
  apply sum_le_sum
  intro c _
  by_cases h : A r c = B r c
  · simp [h]
  · rw [ite_eq_left h]
    unfold reserveLabelScore
    split_ifs <;> omega

/-- A witnessing column survives a modification if none of its queried
entries changes. The cardinality bound uses just the selected rows. -/
theorem reserve_witness_count_change {R C L : Type*} [Fintype C]
    (A B : R → C → Option L) (rows : Finset R) (kind : R → L) (cap : ℕ)
    (hCap : ∀ r ∈ rows, (univ.filter (fun c => A r c ≠ B r c)).card ≤ cap) :
    ((univ : Finset C).filter (fun c => ∀ r ∈ rows, A r c = some (kind r))).card ≤
      ((univ : Finset C).filter (fun c => ∀ r ∈ rows, B r c = some (kind r))).card + rows.card*cap := by
  let before := (univ : Finset C).filter (fun c => ∀ r ∈ rows, A r c = some (kind r))
  let after := (univ : Finset C).filter (fun c => ∀ r ∈ rows, B r c = some (kind r))
  let loss (r : R) := (univ : Finset C).filter (fun c => A r c ≠ B r c)
  let U := rows.biUnion loss
  have hSub : before ⊆ after ∪ U := by
    intro c hc
    have hb := (mem_filter.mp hc).2
    by_cases hu : c ∈ U
    · exact mem_union_right _ hu
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro r hr
      have h : A r c = B r c := by
        by_contra he
        exact hu (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
      exact h.symm.trans (hb r hr)
  have hU : U.card ≤ rows.card*cap := calc
    _ ≤ ∑ r ∈ rows, (loss r).card := card_biUnion_le
    _ ≤ ∑ _ ∈ rows, cap := sum_le_sum hCap
    _ = _ := by simp [Nat.mul_comm]
  exact (card_le_card hSub).trans ((card_union_le after U).trans (Nat.add_le_add_left hU _))

#print axioms reserve_row_count_change
#print axioms reserve_witness_count_change

end DLP.PaperC
