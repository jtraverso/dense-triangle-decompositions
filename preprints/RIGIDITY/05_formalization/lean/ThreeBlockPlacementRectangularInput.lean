import ThreeBlockPlacementRectangularSplit
import ThreeBlockPlacementRectangularBudget
import ThreeBlockReserveDensityGaps
import Mathlib.Data.List.Forall2

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Prepare the sparse switch and the unrepaired abundant records on
one cell pair. The resulting input can be used for individual pair
labeling or for simultaneous common-neighbor tests on an entire group. -/
theorem reserve_prepare_rectangle_at_cut {X Y L : Type*} [Fintype X] [Fintype Y] [Fintype L]
    (q : ℕ) {γ W δ : ℝ} (hW : 0 ≤ W)
    (hX : 0 < Fintype.card X) (hOrder : Fintype.card X ≤ Fintype.card Y) :
      ∀ (D : ReservePairLedger X Y L) (old : Finset (X × Y)) (hx hy : ℕ)
        (R B U C₀ Q α τ : ℝ),
        (∀ r c, D.live r c ↔ (r,c) ∉ old) →
        Fintype.card D.labels ≤ q →
        (∀ r, (placementPartners old Prod.snd Prod.fst r).card ≤ hx) →
        (∀ c, (placementPartners old Prod.fst Prod.snd c).card ≤ hy) →
        (hx : ℝ)/Fintype.card Y ≤ α → (hy : ℝ)/Fintype.card X ≤ α →
        (hx : ℝ)+hy ≤ U+Q*Fintype.card X → U ≤ C₀*R →
        0 ≤ U → 0 ≤ C₀ → 0 ≤ Q → 1 ≤ B → B*(W+1) ≤ R → 0 ≤ τ →
        (∀ l, D.base l < γ → R*Fintype.card X ≤ (D.mass l : ℝ)) →
        (∀ l, D.base l < τ ∨ γ ≤ D.base l) →
        (∃ l, γ ≤ D.base l) →
        (∀ r l, |(D.left r l : ℝ)-D.base l*Fintype.card Y| ≤ W) →
        (∀ c l, |(D.right c l : ℝ)-D.base l*Fintype.card X| ≤ W) →
        α+q*τ+q*W/Fintype.card X ≤ δ →
        2*α+(2*(q : ℝ)+2)*τ+Q/B+
          (W*C₀+(2*(q : ℝ)+2)*(2*W+W^2)+2+2*W)/Fintype.card X < 1 →
        ∃ T : ReserveSparsePairInput X Y D.labels,
          T.old = old ∧
          (∀ l, l ∈ T.labels ↔ γ ≤ D.base l) ∧
          List.Forall₂ (fun l (d : ReserveSparseDemand X Y) => d.total = D.mass l ∧
            (∀ r, d.left r = D.left r l) ∧ (∀ c, d.right c = D.right c l))
            (reserveSortedLabels (univ.filter (fun l => D.base l < γ)) D.mass) T.sparse ∧
          (∀ l : T.labels, T.mass l = D.mass l.1) ∧
          (∀ r (l : T.labels), T.left r l = D.left r l.1) ∧
          (∀ c (l : T.labels), T.right c l = D.right c l.1) ∧
          (∀ r, ((placementPartners T.old Prod.snd Prod.fst r).card : ℝ) +
            (T.sparse.map (fun d => d.left r)).sum ≤ δ*Fintype.card Y) ∧
          (∀ c, ((placementPartners T.old Prod.fst Prod.snd c).card : ℝ) +
            (T.sparse.map (fun d => d.right c)).sum ≤ δ*Fintype.card X) := by
  intro D old hx hy R B U C₀ Q α τ
    hLive hQ hHX hHY hRelX hRelY hSum hU hU₀ hC₀ hQ₀ hB hR hτ hMass hGap hDense
    hWidthX hWidthY hRepair hMargin
  let m : ℝ := Fintype.card X
  let N : ℝ := Fintype.card Y
  have hm : 0 < m := Nat.cast_pos.mpr hX
  have hmN : m ≤ N := Nat.cast_le.mpr hOrder
  have hN : 0 < N := hm.trans_le hmN
  let keep := univ.filter (fun l : D.labels => γ ≤ D.base l)
  let sparse := (univ : Finset D.labels) \ keep
  let indices := reserveSortedLabels sparse D.mass
  have hKeep : ∀ l, l ∈ keep ↔ γ ≤ D.base l := by simp [keep]
  have hDrop (l : D.labels) : l ∈ sparse ↔ D.base l < γ := by
    simp only [sparse,mem_sdiff,mem_univ,true_and,hKeep,not_le]
  have hKeep₀ : keep.Nonempty := by
    obtain ⟨l,hl⟩ := hDense
    exact ⟨l,(hKeep l).mpr hl⟩
  have hSparse (l : D.labels) (hl : l ∈ sparse) : D.base l < τ :=
    (hGap l).resolve_right (fun h => (mem_sdiff.mp hl).2 ((hKeep l).mpr h))
  have hBelow (l : D.labels) (hl : l ∈ sparse) : (D.mass l : ℝ) ≤ τ*(m*N) :=
    ((div_lt_iff₀ (mul_pos hm hN)).1 (hSparse l hl)).le
  have hBoundsX (r : X) (l : D.labels) :
      (D.left r l : ℝ) ≤ (D.mass l : ℝ)/m+W := by
    have he : D.base l*N = (D.mass l : ℝ)/m := by
      unfold ReservePairLedger.base
      change (D.mass l : ℝ)/(m*N)*N = _
      field_simp [hm.ne',hN.ne'] <;> ring
    linarith only [(abs_le.mp (hWidthX r l)).2,he]
  have hBoundsY (c : Y) (l : D.labels) :
      (D.right c l : ℝ) ≤ (D.mass l : ℝ)/N+W := by
    have he : D.base l*m = (D.mass l : ℝ)/N := by
      unfold ReservePairLedger.base
      change (D.mass l : ℝ)/(m*N)*m = _
      field_simp [hm.ne',hN.ne'] <;> ring
    linarith only [(abs_le.mp (hWidthY c l)).2,he]
  let demand (l : D.labels) : ReserveSparseDemand X Y :=
    ⟨fun r => D.left r l,fun c => D.right c l,D.mass l,
      ⌊(D.mass l : ℝ)/m+W⌋₊,⌊(D.mass l : ℝ)/N+W⌋₊,D.leftMass l,D.rightMass l,
      fun r => Nat.le_floor (hBoundsX r l),fun c => Nat.le_floor (hBoundsY c l)⟩
  have hLength : indices.length ≤ q := by
    rw [reserve_sorted_labels_length]
    exact (card_le_univ sparse).trans hQ
  have hSorted : (indices.map demand).Pairwise (fun a b => a.total ≤ b.total) := by
    rw [List.pairwise_map]
    exact reserve_sorted_labels_order sparse D.mass
  have hMargins : ReserveSparseMargins hx hy (indices.map demand) := by
    apply reserve_sparse_margins_from_rectangle _ _ _ q hm hN hW hSorted (by simpa using hLength)
    · intro d hd
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hd
      exact ⟨Nat.floor_le (by positivity),Nat.floor_le (by positivity)⟩
    · intro d hd
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hd
      have hR' := (show 0 < B*(W+1) by have : 0 < B := zero_lt_one.trans_le hB; positivity).trans_le hR
      exact_mod_cast (mul_pos hR' hm).trans_le (hMass l ((hDrop l).mp ((reserve_sorted_labels_mem _ _ _).mp hl)))
    · intro d hd
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hd
      have hBelow' : D.base l ≤ τ := (hSparse l ((reserve_sorted_labels_mem _ _ _).mp hl)).le
      exact (reserve_sparse_rectangle_budget hm le_rfl hmN hW (Nat.cast_nonneg q)
        hC₀ hQ₀ hU₀ hB hR (hMass l ((hDrop l).mp ((reserve_sorted_labels_mem _ _ _).mp hl))) hBelow' hRelX hRelY hSum hU).trans_lt hMargin
  let T := reserveSparseInputOfPartition D keep hKeep₀ old hLive hx hy hHX hHY demand
    (fun _ _ => rfl) (fun _ _ => rfl) hMargins
  have hLoss (size other : ℝ) (hSize : 0 < size) (hOther : 0 ≤ other)
      (hProd : m*N = size*other) (weight : D.labels → ℕ)
      (hWeight : ∀ l, (weight l : ℝ) ≤ (D.mass l : ℝ)/size+W) :
      ((indices.map weight).sum : ℝ) ≤ (q : ℝ)*(τ*other+W) := by
    rw [reserve_sorted_labels_sum,Nat.cast_sum]
    have h := reserve_sparse_loss_from_density (m := size) (N := other) (W := W) (δ := τ)
      sparse (fun l => (D.mass l : ℝ)) (fun l => (weight l : ℝ)) hSize
      (fun l hl => by rw [mul_assoc,← hProd]; exact hBelow l hl) (fun l _ => hWeight l)
    have hq' : (sparse.card : ℝ) ≤ q := by
      exact_mod_cast (card_le_univ sparse).trans hQ
    exact h.trans (mul_le_mul_of_nonneg_right hq' (add_nonneg (mul_nonneg hτ hOther) hW))
  have hRows (r : X) : ((placementPartners old Prod.snd Prod.fst r).card : ℝ) +
      (T.sparse.map (fun d => d.left r)).sum ≤ δ*N := by
    have h := hLoss m N hm hN.le rfl (D.left r) (fun l => hBoundsX r l)
    have hx' := (div_le_iff₀ hN).1 hRelX
    have hW' := div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg q) hW) hm hmN
    have hRepair' : α+q*τ+q*W/N ≤ δ := by linarith only [hW',hRepair]
    have hFinal := mul_le_mul_of_nonneg_right hRepair' hN.le
    have hSeq : (T.sparse.map (fun d => d.left r)).sum = (indices.map (D.left r)).sum := by
      change ((indices.map demand).map (fun d => d.left r)).sum = _
      rw [List.map_map]
      rfl
    rw [hSeq]
    nlinarith only [h,hx',(Nat.cast_le.mpr (hHX r) : ((placementPartners old Prod.snd Prod.fst r).card : ℝ) ≤ hx),
      hFinal,div_mul_cancel₀ ((q : ℝ)*W) hN.ne']
  have hCols (c : Y) : ((placementPartners old Prod.fst Prod.snd c).card : ℝ) +
      (T.sparse.map (fun d => d.right c)).sum ≤ δ*m := by
    have h := hLoss N m hN hm.le (mul_comm _ _) (D.right c) (fun l => hBoundsY c l)
    have hy' := (div_le_iff₀ hm).1 hRelY
    have hFinal := mul_le_mul_of_nonneg_right hRepair hm.le
    have hSeq : (T.sparse.map (fun d => d.right c)).sum = (indices.map (D.right c)).sum := by
      change ((indices.map demand).map (fun d => d.right c)).sum = _
      rw [List.map_map]
      rfl
    rw [hSeq]
    nlinarith only [h,hy',(Nat.cast_le.mpr (hHY c) : ((placementPartners old Prod.fst Prod.snd c).card : ℝ) ≤ hy),
      hFinal,div_mul_cancel₀ ((q : ℝ)*W) hm.ne']
  have hIndices : sparse = univ.filter (fun l => D.base l < γ) := by
    ext l
    simp only [hDrop,mem_filter,mem_univ,true_and]
  have hPart : List.Forall₂ (fun l (d : ReserveSparseDemand X Y) => d.total = D.mass l ∧
      (∀ r, d.left r = D.left r l) ∧ (∀ c, d.right c = D.right c l))
      indices T.sparse := by
    change List.Forall₂ _ indices (indices.map demand)
    exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun _ _ => ⟨rfl,fun _ => rfl,fun _ => rfl⟩))
  rw [show indices = reserveSortedLabels _ D.mass from congrArg (fun S => reserveSortedLabels S D.mass) hIndices] at hPart
  exact ⟨T,rfl,hKeep,hPart,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,hRows,hCols⟩

/-- Reattach the original labels to the pieces of a placed sparse list. -/
theorem reserve_join_sparse_records {X Y L : Type*} [Fintype X] [Fintype Y]
    (D : ReservePairLedger X Y L) {labels : List D.labels} {demands : List (ReserveSparseDemand X Y)}
    {placed : List (Finset (X × Y))}
    (h₁ : List.Forall₂ (fun l (d : ReserveSparseDemand X Y) => d.total = D.mass l ∧
      (∀ r, d.left r = D.left r l) ∧ (∀ c, d.right c = D.right c l)) labels demands)
    (h₂ : List.Forall₂ ReserveSparseRealizes demands placed) :
    List.Forall₂ (fun l P => P.card = D.mass l ∧
      (∀ r, (placementPartners P Prod.snd Prod.fst r).card = D.left r l) ∧
      (∀ c, (placementPartners P Prod.fst Prod.snd c).card = D.right c l)) labels placed := by
  induction h₁ generalizing placed with
  | nil => cases h₂; exact .nil
  | @cons l d ls ds hd hRest ih =>
      cases h₂ with
      | cons hNow hTail =>
          exact .cons ⟨hNow.1.trans hd.1,fun r => (hNow.2.1 r).trans (hd.2.1 r),
            fun c => (hNow.2.2 c).trans (hd.2.2 c)⟩ (ih hTail)

#print axioms reserve_prepare_rectangle_at_cut
#print axioms reserve_join_sparse_records

end

end DLP.PaperC
