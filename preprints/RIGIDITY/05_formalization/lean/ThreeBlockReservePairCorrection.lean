import ThreeBlockReserveDiscrepancy
import ThreeBlockReserveColumnCorrection
import ThreeBlockReserveRepairSelection

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable def reserveRowExcess {R C L : Type*} [Fintype C] [Fintype L]
    (A : R → C → Option L) (target : R → L → ℤ) (r : R) : ℕ :=
  ∑ j : L, (reserveRowCount A r j - target r j).toNat

theorem reserve_excess_splice {R C L : Type*} [Fintype C] [Fintype L]
    (A : R → C → Option L) (target : R → L → ℤ) (S : Finset R)
    (col : C) (old new : R → L) (hOld : ∀ r ∈ S, A r col = some (old r))
    (hSurplus : ∀ r ∈ S, 0 < reserveRowCount A r (old r) - target r (old r))
    (hDeficit : ∀ r ∈ S, reserveRowCount A r (new r) - target r (new r) < 0) (r : R) :
    reserveRowExcess (reserveSplice A S col new) target r + (if r ∈ S then 1 else 0) =
      reserveRowExcess A target r := by
  by_cases hr : r ∈ S
  · have hne : old r ≠ new r := by
      intro h
      have hp := hSurplus r hr
      rw [h] at hp
      exact (not_lt_of_gt hp) (hDeficit r hr)
    let d (l : L) := reserveRowCount A r l - target r l
    let e (l : L) := reserveRowCount (reserveSplice A S col new) r l - target r l
    change (∑ l : L, (e l).toNat) + (if r ∈ S then 1 else 0) = ∑ l : L, (d l).toNat
    rw [ite_eq_left hr, ← show (∑ l : L, if l = old r then 1 else 0) = 1 by simp,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    have he := reserve_splice_row_delta A S col old new hOld r l
    rw [ite_eq_left hr] at he
    by_cases h₁ : l = old r
    · subst l
      simp only [reserveLabelScore,Option.some.injEq,hne.symm,ite_false,ite_true] at he
      have hp : 0 < d (old r) := hSurplus r hr
      have hd : e (old r) = d (old r) - 1 := by dsimp [d,e]; omega
      simp only [ite_true]
      omega
    · by_cases h₂ : l = new r
      · subst l
        simp only [reserveLabelScore,Option.some.injEq,hne,ite_false,ite_true] at he
        have hp : d (new r) < 0 := hDeficit r hr
        have hd : e (new r) = d (new r) + 1 := by dsimp [d,e]; omega
        rw [ite_eq_right h₁]
        omega
      · have he' : reserveRowCount (reserveSplice A S col new) r l = reserveRowCount A r l := by
          apply sub_eq_zero.mp
          simpa [reserveLabelScore,show old r ≠ l from fun h => h₁ h.symm,
            show new r ≠ l from fun h => h₂ h.symm] using he
        simp [d,e,he',h₁]
  · have hSame (l : L) :
        reserveRowCount (reserveSplice A S col new) r l = reserveRowCount A r l :=
      sub_eq_zero.mp (by simpa only [ite_eq_right hr] using reserve_splice_row_delta A S col old new hOld r l)
    simp only [reserveRowExcess,ite_eq_right hr,add_zero,hSame]

theorem reserve_changes_card {A : Type*} [Fintype A] (used : A → ℕ) :
    (univ.filter (fun a => used a ≠ 0)).card ≤ ∑ a, used a := by
  calc
    _ = ∑ _ ∈ (univ : Finset A).filter (fun a => used a ≠ 0), (1 : ℕ) := by simp
    _ ≤ ∑ a ∈ (univ : Finset A).filter (fun a => used a ≠ 0), used a :=
      sum_le_sum (fun a ha => Nat.pos_of_ne_zero (mem_filter.mp ha).2)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

noncomputable def reserveWitnessColumns {R C L : Type*} [Fintype C]
    (A : R → C → Option L) (S : Finset R) (kind : R → L) : Finset C :=
  univ.filter (fun c => ∀ r ∈ S, A r c = some (kind r))

/-- Correct the row degrees of a supplied abundant assignment with
witnessing columns. The initial support and column degrees are
preserved. Each row and column has a separate cap on changes. -/
theorem reserve_repair_pair {R C L : Type*} [Fintype R] [Fintype C] [Fintype L]
    (initial : R → C → Option L) (target : R → L → ℤ)
    (rowCap columnCap badCap witnessFloor : ℕ)
    (hRow : ∀ r, ∑ l, target r l = ∑ l, reserveRowCount initial r l)
    (hLabel : ∀ l, ∑ r, target r l = ∑ r, reserveRowCount initial r l)
    (hInit : ∀ r, reserveRowExcess initial target r ≤ rowCap)
    (hWitness : ∀ (S : Finset R) (kind : R → L), S.Nonempty → S.card ≤ Fintype.card L →
      witnessFloor ≤ (reserveWitnessColumns initial S kind).card)
    (hBad : Fintype.card R * rowCap < (columnCap + 1 - Fintype.card L) * (badCap + 1))
    (hSlack : Fintype.card L * rowCap + badCap < witnessFloor) :
    ∃ A : R → C → Option L,
      (∀ r c, (A r c).isSome = (initial r c).isSome) ∧
      (∀ c l, reserveColumnCount A c l = reserveColumnCount initial c l) ∧
      (∀ r l, reserveRowCount A r l = target r l) ∧
      (∀ r, (univ.filter (fun c => A r c ≠ initial r c)).card ≤ rowCap) ∧
      (∀ c, (univ.filter (fun r => A r c ≠ initial r c)).card ≤ columnCap) := by
  let feasible (A : R → C → Option L) (work : R → C → ℕ) :=
    (∀ r c, (A r c).isSome = (initial r c).isSome) ∧
    (∀ c l, reserveColumnCount A c l = reserveColumnCount initial c l) ∧
    (∀ r c, work r c = 0 → A r c = initial r c) ∧
    (∀ r, (∑ c, work r c) + reserveRowExcess A target r = reserveRowExcess initial target r) ∧
    (∀ c, (∑ r, work r c) ≤ columnCap)
  let energy (A : R → C → Option L) := ∑ r : R, reserveRowExcess A target r
  have hExists : ∃ n : ℕ, ∃ A work, feasible A work ∧ energy A = n := by
    refine ⟨energy initial,initial,fun _ _ => 0,?_,rfl⟩
    exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ => by simp,fun _ => by simp⟩
  obtain ⟨A,work,⟨hSupport,hColumn,hUntouched,hAccount,hCap⟩,hMin⟩ := Nat.find_spec hExists
  let d (r : R) (l : L) := reserveRowCount A r l - target r l
  have hDrow (r : R) : ∑ l, d r l = 0 := by
    simp only [d,sum_sub_distrib,hRow,reserve_row_count_sum,hSupport,sub_self]
  have hDcolor (l : L) : ∑ r, d r l = 0 := by
    simp only [d,sum_sub_distrib,hLabel]
    have he : (∑ r : R, reserveRowCount A r l) = ∑ r : R, reserveRowCount initial r l := by
      calc
        _ = ∑ c : C, reserveColumnCount A c l := sum_comm
        _ = ∑ c : C, reserveColumnCount initial c l := sum_congr rfl (fun c _ => hColumn c l)
        _ = _ := sum_comm
    rw [he,sub_self]
  have hWork (r : R) : ∑ c : C, work r c ≤ rowCap := by
    have h := hAccount r
    have hB := hInit r
    omega
  have hDone : ¬ ∃ r l, d r l < 0 := by
    intro hActive
    obtain ⟨S,old,new,hS,hSize,hSigns,hCounts⟩ := reserve_discrepancy_cycle d hDrow hDcolor hActive
    obtain ⟨col,hCol,hUnused,hColCap⟩ := reserve_repair_pick_column work S
      (reserveWitnessColumns initial S old) (Fintype.card L) rowCap columnCap badCap
      hSize hWork hBad (hSlack.trans_le (hWitness S old hS hSize))
    have hInitColumn : ∀ r ∈ S, initial r col = some (old r) := by
      simpa only [reserveWitnessColumns,mem_filter,mem_univ,true_and] using hCol
    have hOld (r : R) (hr : r ∈ S) : A r col = some (old r) :=
      (hUntouched r col (hUnused r hr)).trans (hInitColumn r hr)
    let A' := reserveSplice A S col new
    let work' (r : R) (c : C) := work r c + if r ∈ S ∧ c = col then 1 else 0
    have hSpread (r : R) :
        (∑ c : C, work' r c) = (∑ c : C, work r c) + if r ∈ S then 1 else 0 := by
      simp only [work',sum_add_distrib]
      congr 1
      rw [sum_eq_single col]
      · simp
      · intro c _ h
        simp [h]
      · simp
    have hSpreadCol (c : C) :
        (∑ r : R, work' r c) = (∑ r : R, work r c) + if c = col then S.card else 0 := by
      simp only [work',sum_add_distrib]
      congr 1
      by_cases hc : c = col
      · subst c
        simp only [and_true,ite_true]
        calc
          _ = ∑ _ ∈ (univ : Finset R).filter (fun r => r ∈ S), (1 : ℕ) := by rw [sum_filter]
          _ = _ := by
            rw [show (univ : Finset R).filter (fun r => r ∈ S) = S from by ext r; simp]
            simp
      · simp [hc]
    have hEx (r : R) :
        reserveRowExcess A' target r + (if r ∈ S then 1 else 0) = reserveRowExcess A target r :=
      reserve_excess_splice A target S col old new hOld
        (fun r hr => (hSigns r hr).1) (fun r hr => (hSigns r hr).2) r
    have hState : feasible A' work' := by
      refine ⟨fun r c => (reserve_splice_support A S col old new hOld r c).trans (hSupport r c),
        fun c l => (reserve_splice_column_count A S col old new hOld hCounts c l).trans (hColumn c l),
        ?_,?_,?_⟩
      · intro r c h
        by_cases he : r ∈ S ∧ c = col
        · simp [work',he] at h
        · have h0 : work r c = 0 := by simpa [work',he] using h
          simpa [A',reserveSplice,he] using hUntouched r c h0
      · intro r
        rw [hSpread]
        have h := hAccount r
        have he := hEx r
        omega
      · intro c
        rw [hSpreadCol]
        by_cases he : c = col
        · subst c
          simpa using hColCap
        · simpa [he] using hCap c
    obtain ⟨r,hr⟩ := hS
    have hLt : energy A' < energy A := by
      unfold energy
      refine sum_lt_sum (fun s _ => ?_) ⟨r,mem_univ _,?_⟩
      · have h := hEx s
        omega
      · have h := hEx r
        rw [ite_eq_left hr] at h
        omega
    have hFind := Nat.find_min' hExists ⟨A',work',hState,rfl⟩
    rw [← hMin] at hFind
    exact (not_lt_of_ge hFind) hLt
  have hDnn (r : R) (l : L) : 0 ≤ d r l :=
    le_of_not_gt (fun h => hDone ⟨r,l,h⟩)
  refine ⟨A,hSupport,hColumn,?_,?_,?_⟩
  · intro r l
    apply sub_eq_zero.mp
    change d r l = 0
    apply le_antisymm _ (hDnn r l)
    simpa only [hDrow] using (single_le_sum (fun j _ => hDnn r j) (mem_univ l))
  · intro r
    have hSub : (univ.filter (fun c => A r c ≠ initial r c)) ⊆
        univ.filter (fun c => work r c ≠ 0) := by
      intro c hc
      exact mem_filter.mpr ⟨mem_univ _,fun hd => (mem_filter.mp hc).2 (hUntouched r c hd)⟩
    exact (card_le_card hSub).trans ((reserve_changes_card (work r)).trans (hWork r))
  · intro c
    have hSub : (univ.filter (fun r => A r c ≠ initial r c)) ⊆
        univ.filter (fun r => work r c ≠ 0) := by
      intro r hr
      exact mem_filter.mpr ⟨mem_univ _,fun hd => (mem_filter.mp hr).2 (hUntouched r c hd)⟩
    exact (card_le_card hSub).trans ((reserve_changes_card (fun r => work r c)).trans (hCap c))

#print axioms reserve_repair_pair

end DLP.PaperC
