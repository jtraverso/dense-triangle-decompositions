import ThreeBlockReservePairCorrection

namespace DLP.PaperC

open Finset
open scoped Classical

private theorem reserve_count_column_fiber {R C L : Type*} [Fintype R]
    (A : R → C → Option L) (c : C) (l : L) :
    reserveColumnCount A c l = ((univ.filter (fun r => A r c = some l)).card : ℤ) := by
  unfold reserveColumnCount
  calc
    _ = ∑ _ ∈ (univ : Finset R).filter (fun r => A r c = some l), (1 : ℤ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      by_cases h : A r c = some l <;> simp [reserveLabelScore,h]
    _ = _ := by simp

/-- Adjust an approximate initial assignment to exact column counts.
Abundance gives enough rows with each surplus label to avoid those
whose change capacity has been spent. Neither side of the pair
exceeds its own change cap. -/
theorem reserve_prepare_columns {R C L : Type*} [Fintype R] [Fintype C] [Fintype L]
    (initial : R → C → Option L) (target : C → L → ℤ)
    (rowCap colCap lower : ℕ)
    (hCol : ∀ c, ∑ l, target c l = ∑ l, reserveColumnCount initial c l)
    (hLower : ∀ c l, (lower : ℤ) ≤ target c l)
    (hInit : ∀ c, reserveRowExcess (fun c r => initial r c) target c ≤ colCap)
    (hBudget : Fintype.card C * colCap < (lower + 1) * rowCap) :
    ∃ A : R → C → Option L,
      (∀ r c, (A r c).isSome = (initial r c).isSome) ∧
      (∀ c l, reserveColumnCount A c l = target c l) ∧
      (∀ r, (univ.filter (fun c => A r c ≠ initial r c)).card ≤ rowCap) ∧
      (∀ c, (univ.filter (fun r => A r c ≠ initial r c)).card ≤ colCap) := by
  let loss (A : R → C → Option L) (c : C) := reserveRowExcess (fun c r => A r c) target c
  let feasible (A : R → C → Option L) (work : R → C → ℕ) :=
    (∀ r c, (A r c).isSome = (initial r c).isSome) ∧
    (∀ r c, work r c = 0 → A r c = initial r c) ∧
    (∀ r, (∑ c, work r c) ≤ rowCap) ∧
    (∀ c, (∑ r, work r c) + loss A c = loss initial c)
  let energy (A : R → C → Option L) := ∑ c : C, loss A c
  have hExists : ∃ n : ℕ, ∃ A work, feasible A work ∧ energy A = n := by
    refine ⟨energy initial,initial,fun _ _ => 0,?_,rfl⟩
    exact ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => by simp,fun _ => by simp⟩
  obtain ⟨A,work,⟨hSupport,hUntouched,hRows,hAccount⟩,hMin⟩ := Nat.find_spec hExists
  let d (c : C) (l : L) := reserveColumnCount A c l - target c l
  have hZero (c : C) : ∑ l, d c l = 0 := by
    simp only [d,sum_sub_distrib,hCol]
    have h : (∑ l : L, reserveColumnCount A c l) = ∑ l : L, reserveColumnCount initial c l := by
      change (∑ l : L, reserveRowCount (fun c r => A r c) c l) =
        ∑ l : L, reserveRowCount (fun c r => initial r c) c l
      simp only [reserve_row_count_sum,hSupport]
    rw [h,sub_self]
  have hColWork (c : C) : ∑ r : R, work r c ≤ colCap := by
    have h := hAccount c
    have hB := hInit c
    change loss initial c ≤ colCap at hB
    omega
  have hDone : ¬ ∃ c l, d c l < 0 := by
    rintro ⟨col,new,hNew⟩
    obtain ⟨old,hOld⟩ := reserve_positive_of_negative (d col) (hZero col) new hNew
    let candidates := (univ : Finset R).filter (fun r => A r col = some old)
    have hMany : lower + 1 ≤ candidates.card := by
      have h := reserve_count_column_fiber A col old
      have hL := hLower col old
      change 0 < reserveColumnCount A col old - target col old at hOld
      change reserveColumnCount A col old = (candidates.card : ℤ) at h
      omega
    obtain ⟨r,hr,hRoom⟩ : ∃ r ∈ candidates, (∑ c : C, work r c) < rowCap := by
      by_contra! hNone
      have hWork : (∑ r : R, ∑ c : C, work r c) ≤ Fintype.card C * colCap := by
        rw [sum_comm]
        simpa [Nat.mul_comm] using sum_le_sum (fun c (_ : c ∈ (univ : Finset C)) => hColWork c)
      have hLots : (lower+1)*rowCap ≤ ∑ r : R, ∑ c : C, work r c := calc
        _ ≤ candidates.card*rowCap := Nat.mul_le_mul_right rowCap hMany
        _ = ∑ _ ∈ candidates, rowCap := by simp [Nat.mul_comm]
        _ ≤ ∑ r ∈ candidates, ∑ c : C, work r c := sum_le_sum hNone
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
      exact (not_le_of_gt hBudget) (hLots.trans hWork)
    let A' := reserveSplice A ({r} : Finset R) col (fun _ => new)
    let work' (r' : R) (c' : C) := work r' c' + if r' = r ∧ c' = col then 1 else 0
    have hrOld : A r col = some old := (mem_filter.mp hr).2
    have hTrans : (fun c r => A' r c) =
        reserveSplice (fun c r => A r c) ({col} : Finset C) r (fun _ => new) := by
      funext c r'
      simp [A',reserveSplice,and_comm]
    have hLoss (c : C) : loss A' c + (if c = col then 1 else 0) = loss A c := by
      change reserveRowExcess (fun c r => A' r c) target c + _ =
        reserveRowExcess (fun c r => A r c) target c
      rw [hTrans]
      simpa using reserve_excess_splice (fun c r => A r c) target ({col} : Finset C) r
        (fun _ => old) (fun _ => new) (fun c hc => (mem_singleton.mp hc).symm ▸ hrOld)
        (fun c hc => (mem_singleton.mp hc).symm ▸ hOld)
        (fun c hc => (mem_singleton.mp hc).symm ▸ hNew) c
    have hState : feasible A' work' := by
      refine ⟨fun s c => (reserve_splice_support A ({r} : Finset R) col (fun _ => old)
        (fun _ => new) (fun s hs => (mem_singleton.mp hs).symm ▸ hrOld) s c).trans (hSupport s c),?_,?_,?_⟩
      · intro s c h
        by_cases he : s = r ∧ c = col
        · simp [work',he] at h
        · have h0 : work s c = 0 := by simpa [work',he] using h
          simpa [A',reserveSplice,he] using hUntouched s c h0
      · intro s
        by_cases hs : s = r
        · subst s
          simp only [work',true_and,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
          omega
        · simpa [work',hs] using hRows s
      · intro c
        have ha := hAccount c
        have hE := hLoss c
        by_cases hc : c = col
        · subst c
          simp only [work',and_true,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at *
          omega
        · simp only [work',hc,and_false,ite_false,add_zero] at *
          omega
    have hBetter : energy A' < energy A := by
      unfold energy
      refine sum_lt_sum (fun c _ => ?_) ⟨col,mem_univ _,?_⟩
      · have h := hLoss c
        omega
      · have h := hLoss col
        simp at h
        omega
    have hf := Nat.find_min' hExists ⟨A',work',hState,rfl⟩
    rw [← hMin] at hf
    exact (not_lt_of_ge hf) hBetter
  refine ⟨A,hSupport,?_,?_,?_⟩
  · intro c l
    apply sub_eq_zero.mp
    change d c l = 0
    have hn (j : L) : 0 ≤ d c j := le_of_not_gt (fun h => hDone ⟨c,j,h⟩)
    apply le_antisymm _ (hn l)
    simpa only [hZero] using (single_le_sum (fun j _ => hn j) (mem_univ l))
  · intro r
    have hs : (univ.filter (fun c => A r c ≠ initial r c)) ⊆ (univ.filter (fun c => work r c ≠ 0)) := by
      intro c hc
      exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hc).2 (hUntouched r c h)⟩
    exact (card_le_card hs).trans ((reserve_changes_card (work r)).trans (hRows r))
  · intro c
    have hs : (univ.filter (fun r => A r c ≠ initial r c)) ⊆ (univ.filter (fun r => work r c ≠ 0)) := by
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hr).2 (hUntouched r c h)⟩
    exact (card_le_card hs).trans ((reserve_changes_card (fun r => work r c)).trans (hColWork c))

#print axioms reserve_prepare_columns

end DLP.PaperC
