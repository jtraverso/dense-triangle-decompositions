import ThreeBlockPlacementRectangularSparse
import Mathlib.Data.List.Sort

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

def reserveSortedLabels {A : Type*} (labels : Finset A) (mass : A → ℕ) : List A :=
  labels.toList.mergeSort (fun a b => decide (mass a ≤ mass b))

theorem reserve_sorted_labels_order {A : Type*} (labels : Finset A) (mass : A → ℕ) :
    (reserveSortedLabels labels mass).Pairwise (fun a b => mass a ≤ mass b) := by
  simpa only [reserveSortedLabels,decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun a b => decide (mass a ≤ mass b))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by simpa only [Bool.or_eq_true,decide_eq_true_eq] using le_total (mass a) (mass b))
      labels.toList)

theorem reserve_sorted_labels_mem {A : Type*} (labels : Finset A) (mass : A → ℕ) (a : A) :
    a ∈ reserveSortedLabels labels mass ↔ a ∈ labels := by
  simp [reserveSortedLabels]

theorem reserve_sorted_labels_length {A : Type*} (labels : Finset A) (mass : A → ℕ) :
    (reserveSortedLabels labels mass).length = labels.card := by
  simp [reserveSortedLabels]

theorem reserve_sorted_labels_sum {A : Type*} (labels : Finset A) (mass weight : A → ℕ) :
    ((reserveSortedLabels labels mass).map weight).sum = ∑ l ∈ labels, weight l := by
  change ((labels.toList.mergeSort _).map weight).sum = _
  rw [((List.mergeSort_perm labels.toList (fun a b => decide (mass a ≤ mass b))).map weight).sum_eq,
    Finset.sum_map_toList]

variable {X Y L : Type*} [Fintype X] [Fintype Y]

theorem reserve_pair_exists_dense_label (D : ReservePairLedger X Y L) (q : ℕ)
    (hm : 0 < Fintype.card X) (hN : 0 < Fintype.card Y) (hQ : D.labels.card ≤ q)
    (hRows : ∀ r, (Fintype.card Y : ℝ)-(univ.filter (D.live r)).card ≤ (Fintype.card Y : ℝ)/2) :
    ∃ l : D.labels, 1/(2*(q : ℝ)) ≤ D.base l := by
  have hm' : (0 : ℝ) < Fintype.card X := by exact_mod_cast hm
  have hN' : (0 : ℝ) < Fintype.card Y := by exact_mod_cast hN
  have hq : 0 < q := (card_pos.mpr D.nonempty).trans_le hQ
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hDenom := mul_pos hm' hN'
  have hDensity : (1/2 : ℝ) ≤ ∑ l, D.base l := by
    simp only [ReservePairLedger.base]
    rw [← Finset.sum_div,← Nat.cast_sum,← D.available_eq_mass]
    apply (le_div_iff₀ hDenom).2
    have h := sum_le_sum (s := (univ : Finset X)) (fun r _ => hRows r)
    rw [sum_sub_distrib,sum_const,sum_const] at h
    simp only [card_univ,nsmul_eq_mul] at h
    rw [← Nat.cast_sum] at h
    linarith only [h]
  by_contra! hSmall
  obtain ⟨l,hl⟩ := D.nonempty
  have hSum : (∑ l, D.base l) < (∑ _ : D.labels, 1/(2*(q : ℝ))) := by
    apply sum_lt_sum
    · exact fun l _ => (hSmall l).le
    · exact ⟨⟨l,hl⟩, mem_univ _,hSmall ⟨l,hl⟩⟩
  have hBound : (∑ _ : D.labels, 1/(2*(q : ℝ))) ≤ (1/2 : ℝ) := by
    have hQ' : (Fintype.card D.labels : ℝ) ≤ q := by
      exact_mod_cast (Fintype.card_coe D.labels).trans_le hQ
    simp only [sum_const,card_univ,nsmul_eq_mul]
    calc
      _ ≤ (q : ℝ)*(1/(2*(q : ℝ))) := mul_le_mul_of_nonneg_right hQ' (by positivity)
      _ = _ := by field_simp [hq'.ne']
  exact (not_lt_of_ge hDensity) (hSum.trans_le hBound)

/-- Form the two label families without changing any degrees or the
set of already occupied pairs. The sparse sequence retains the
increasing mass order of its label indices. -/
def reserveSparseInputOfPartition (D : ReservePairLedger X Y L) (abundant : Finset D.labels)
    (hAbundant : abundant.Nonempty) (old : Finset (X × Y))
    (hLive : ∀ r c, D.live r c ↔ (r,c) ∉ old)
    (dx dy : ℕ) (hX : ∀ r, (placementPartners old Prod.snd Prod.fst r).card ≤ dx)
    (hY : ∀ c, (placementPartners old Prod.fst Prod.snd c).card ≤ dy)
    (demand : D.labels → ReserveSparseDemand X Y)
    (hLeft : ∀ l r, (demand l).left r = D.left r l)
    (hRight : ∀ l c, (demand l).right c = D.right c l)
    (hMargins : ReserveSparseMargins dx dy ((reserveSortedLabels (univ \ abundant) D.mass).map demand)) :
    ReserveSparsePairInput X Y D.labels := by
  let sparse := reserveSortedLabels (univ \ abundant) D.mass
  have hSplit (weight : D.labels → ℕ) :
      (∑ l : abundant, weight l.1) + (sparse.map weight).sum = ∑ l, weight l := by
    rw [Finset.sum_coe_sort, reserve_sorted_labels_sum, Nat.add_comm]
    exact Finset.sum_sdiff (subset_univ abundant)
  refine
    { labels := abundant
      nonempty := hAbundant
      old := old
      sparse := sparse.map demand
      dx := dx
      dy := dy
      mass := fun l => D.mass l.1
      left := fun r l => D.left r l.1
      right := fun c l => D.right c l.1
      leftOld := hX
      rightOld := hY
      margins := hMargins
      leftCapacity := ?_
      rightCapacity := ?_
      leftMass := fun l => D.leftMass l.1
      rightMass := fun l => D.rightMass l.1 }
  · intro r
    have hCap : (univ.filter (D.live r)).card +
        (placementPartners old Prod.snd Prod.fst r).card = Fintype.card Y := by
      convert reserve_sparse_live_row old r using 3
      ext c
      simp only [mem_filter,mem_univ,true_and,hLive]
    calc
      _ = ((∑ l : abundant, D.left r l.1) + (sparse.map (D.left r)).sum) +
          (placementPartners old Prod.snd Prod.fst r).card := by
        simp only [List.map_map,Function.comp_def,hLeft,Nat.add_right_comm]
      _ = _ := by rw [hSplit,D.leftSum]; exact hCap
  · intro c
    have hCap : (univ.filter (fun r => D.live r c)).card +
        (placementPartners old Prod.fst Prod.snd c).card = Fintype.card X := by
      convert reserve_sparse_live_col old c using 3
      ext r
      simp only [mem_filter,mem_univ,true_and,hLive]
    calc
      _ = ((∑ l : abundant, D.right c l.1) + (sparse.map (D.right c)).sum) +
          (placementPartners old Prod.fst Prod.snd c).card := by
        simp only [List.map_map,Function.comp_def,hRight,Nat.add_right_comm]
      _ = _ := by rw [hSplit,D.rightSum]; exact hCap

#print axioms reserve_sorted_labels_order
#print axioms reserve_pair_exists_dense_label
#print axioms reserveSparseInputOfPartition

end

end DLP.PaperC
