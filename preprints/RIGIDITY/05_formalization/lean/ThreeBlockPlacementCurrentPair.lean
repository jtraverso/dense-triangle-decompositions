import ThreeBlockPlacementGroupPartitions
import ThreeBlockPlacementCurrentHoles
import ThreeBlockReservePrepareGroupPair
import ThreeBlockPlacementRectangularUniform

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

universe uV uC uJ uI

set_option maxHeartbeats 1000000 in
/-- Prepare the current-pair input directly from the post-placement
ledger and the two directed hole bounds. The common density cut is
chosen at the group level. -/
theorem placement_prepare_current_pairs_from_records (q : ℕ)
    {η γ δ α W F₀ B Bₛ τLabel : ℝ}
    (hq : 0 < q) (hW : 0 ≤ W) (hF₀ : 0 ≤ F₀) (hB : 1 ≤ B) (hα : 0 < α)
    (hαHalf : α ≤ 1/2) (hγ : γ ≤ 1/(2*(q : ℝ))) (hBₛ : 1 ≤ Bₛ) (hτLabel : 0 ≤ τLabel) :
    ∃ ε₀ > 0, ∃ τ₀ > 0, ∃ m₀ > 0,
      ∀ {V : Type uV} {C : Type uC} {J : Type uJ} {I : Type uI}
        [Fintype V] [LinearOrder C] [Fintype J] {cell : V → C},
        Fintype.card J ≤ q → ∀ n : ℕ,
      ∀ (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
        (demand : J → PlacementDemand cell) (bulk : J → Prop)
        (x y : C) (hne : x ≠ y) (E ε τ m : ℝ)
        (hTypes : (placementPairTypes demand x y).Nonempty)
        (hLoad : ∀ u z, placementDirectedDegree cell (edges H \ used) u z =
          ∑ i, (demand i).directedLoad u z),
        let D := placement_sampling_pair_ledger demand bulk (edges H \ used) x y hne hTypes hLoad
        let X := ReserveFibre cell x
        let Y := ReserveFibre cell y
        let K := (q : ℝ)*W
        let R := B*(E+F₀+W+1)
        let L := E+F₀+q*(R+τ*m+W)
        (∀ i, (demand i).Allows H F) →
        (∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z)) →
        0 ≤ E → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ τ → τ ≤ τ₀ → m₀ ≤ m →
        m ≤ (Fintype.card X : ℝ) → Fintype.card X ≤ Fintype.card Y →
        η*n ≤ (Fintype.card X : ℝ) → η*n ≤ (Fintype.card Y : ℝ) →
        Fintype.card Y ≤ n →
        E ≤ ε*m → Bₛ*(K+1) ≤ R → K ≤ δ*n →
        (∀ u : X, (placementDirectedDegree cell used u.1 y : ℝ) ≤ L) →
        (∀ v : Y, (placementDirectedDegree cell used v.1 x : ℝ) ≤ L) →
        (∀ i ∈ placementPairTypes demand x y, ¬ bulk i → R*Fintype.card X ≤ (demand i).count) →
        (∀ l : D.labels, l.1 = none → γ ≤ D.base l) →
        (∀ l : D.labels, D.base l < τLabel ∨ γ ≤ D.base l) →
        (∀ i ∈ placementPairTypes demand x y, ∀ u : X,
          |((demand i).degree u.1 : ℝ)-(demand i).count/Fintype.card X| ≤ W) →
        (∀ i ∈ placementPairTypes demand x y, ∀ v : Y,
          |((demand i).degree v.1 : ℝ)-(demand i).count/Fintype.card Y| ≤ W) →
        α+q*τLabel+q*K/Fintype.card X ≤ δ →
        2*α+(2*(q : ℝ)+2)*τLabel+(2*q)/Bₛ+
          (K*(2+4*q)+(2*(q : ℝ)+2)*(2*K+K^2)+2+2*K)/Fintype.card X < 1 →
        ∃ P : ReservePreparedPair D (placementFibreHoles used x y) γ, P.input.Bounds n η γ δ := by
  obtain ⟨ε₀,hε₀,τ₀,hτ₀,m₀,hm₀,hCaps⟩ :=
    placement_current_pair_hole_caps hW hF₀ (Nat.cast_nonneg q) hB hα
  refine ⟨ε₀,hε₀,τ₀,hτ₀,m₀,hm₀,?_⟩
  intro V C J I _ _ _ cell hJN n H F used demand bulk x y hne E ε τ m hTypes hLoad D X Y K R L hAllows hNonempty
    hE hε hε' hτ hτ' hm hx hXY hSizeX hSizeY hYLe hEarly hR hWidth hLeft hRight
    hHigh hBulk hGap hWidthX hWidthY hErr hSwitch
  let old := placementFibreHoles (cell := cell) used x y
  have hxPos : (0 : ℝ) < Fintype.card X := (hm₀.trans_le hm).trans_le hx
  have hyPos : (0 : ℝ) < Fintype.card Y := hxPos.trans_le (Nat.cast_le.mpr hXY)
  have hxNat : 0 < Fintype.card X := Nat.cast_pos.mp hxPos
  have hyNat : 0 < Fintype.card Y := Nat.cast_pos.mp hyPos
  have hLeftOld (u : X) : ((placementPartners old Prod.snd Prod.fst u).card : ℝ) ≤ L := by
    rw [(placement_fibre_holes_degrees (cell := cell) (x := x) (y := y) used).1 u]
    exact hLeft u
  have hRightOld (v : Y) : ((placementPartners old Prod.fst Prod.snd v).card : ℝ) ≤ L := by
    rw [(placement_fibre_holes_degrees (cell := cell) (x := x) (y := y) used).2 v]
    exact hRight v
  obtain ⟨dx,dy,hLX,hRY,hRelX,hRelY,hSum,hU⟩ := hCaps _ _ E ε τ m (Fintype.card X) (Fintype.card Y)
    hE hε hε' hτ hτ' hm hx (hx.trans (Nat.cast_le.mpr hXY)) hEarly hLeftOld hRightOld
  let U := 2*(E+F₀+q*(R+W))
  have hU₀ : 0 ≤ U := by dsimp [U,R]; positivity
  have hLive (r : X) (c : Y) : D.live r c ↔ (r,c) ∉ old :=
    placement_pair_ledger_live_iff_not_used H F demand (placementReserveKind bulk) used
      x y hne hTypes hAllows hNonempty hLoad r c
  have hLabels : D.labels.card ≤ Fintype.card J := by
    change (@Finset.image J (Option J) (Classical.decEq _) (placementReserveKind bulk)
      (placementPairTypes demand x y)).card ≤ _
    rw [placement_reserve_image_classical]
    exact card_image_le.trans (card_le_univ _)
  have hRows (u : X) :
      (Fintype.card Y : ℝ)-(univ.filter (D.live u)).card ≤ (Fintype.card Y : ℝ)/2 := by
    have he : (univ.filter (D.live u)).card = (univ.filter (fun v : Y => (u,v) ∉ old)).card := by
      congr 1
      ext v
      simp only [mem_filter,mem_univ,true_and]
      exact hLive u v
    have hEq : ((univ.filter (D.live u)).card : ℝ) +
        (placementPartners old Prod.snd Prod.fst u).card = Fintype.card Y := by
      exact_mod_cast (show (univ.filter (D.live u)).card +
        (placementPartners old Prod.snd Prod.fst u).card = Fintype.card Y by
          rw [he]
          convert reserve_sparse_live_row old u using 3
          ext v
          simp only [mem_filter,mem_univ,true_and])
    have hHole := (Nat.cast_le.mpr (hLX u) : ((placementPartners old Prod.snd Prod.fst u).card : ℝ) ≤ dx)
    have hRel := (div_le_iff₀ hyPos).mp (hRelX.trans hαHalf)
    linarith only [hEq,hHole,hRel]
  obtain ⟨i,hi⟩ := reserve_pair_exists_dense_label D q hxNat hyNat (hLabels.trans hJN) hRows
  have hMass (l : D.labels) (hl : D.base l < γ) :
      R*Fintype.card X ≤ (D.mass l : ℝ) := by
    have heq := congrArg (fun s : Finset (Option J) => l.1 ∈ s)
      (placement_reserve_image_classical (placementPairTypes demand x y) bulk)
    have hm := heq.mp l.2
    obtain ⟨j,hj,he⟩ := mem_image.mp hm
    have hn : ¬ bulk j := fun hb => (not_le_of_gt hl) (hBulk l (he.symm.trans (ite_eq_left hb)))
    have hk : l.1 = some j := he.symm.trans (ite_eq_right hn)
    have hEq : D.mass l = (demand j).count := by
      change (∑ i ∈ placementPairClass demand (placementReserveKind bulk) x y l.1, (demand i).count) = _
      rw [hk,placement_reserve_cross_class demand bulk x y j hj hn,sum_singleton]
    rw [hEq]
    exact hHigh j hj hn
  have hDeviationX (u : X) (l : D.labels) :
      |(D.left u l : ℝ)-D.base l*Fintype.card Y| ≤ K := by
    have he : D.base l*Fintype.card Y = (D.mass l : ℝ)/Fintype.card X := by
      change (D.mass l : ℝ)/((Fintype.card X : ℝ)*Fintype.card Y)*Fintype.card Y = _
      field_simp [hxPos.ne',hyPos.ne']
    rw [he]
    exact (placement_sum_record_width (placementPairClass demand (placementReserveKind bulk) x y l.1)
      (fun i => (demand i).degree u.1) (fun i => (demand i).count) (Fintype.card X) hW
      (fun i hi => hWidthX i (placement_pair_class_subset demand _ x y l.1 hi) u)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJN) hW)
  have hDeviationY (v : Y) (l : D.labels) :
      |(D.right v l : ℝ)-D.base l*Fintype.card X| ≤ K := by
    have he : D.base l*Fintype.card X = (D.mass l : ℝ)/Fintype.card Y := by
      change (D.mass l : ℝ)/((Fintype.card X : ℝ)*Fintype.card Y)*Fintype.card X = _
      field_simp [hxPos.ne',hyPos.ne']
    rw [he]
    exact (placement_sum_record_width (placementPairClass demand (placementReserveKind bulk) x y l.1)
      (fun i => (demand i).degree v.1) (fun i => (demand i).count) (Fintype.card Y) hW
      (fun i hi => hWidthY i (placement_pair_class_subset demand _ x y l.1 hi) v)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJN) hW)
  obtain ⟨T,read,hBounds,hOld,hVal,hAb,hSparse,hM,hL,hRt⟩ :=
    reserve_prepare_group_pair_at_cut q n (mul_nonneg (Nat.cast_nonneg q) hW) hxNat hXY
      hSizeX hSizeY hYLe hWidth D old dx dy R Bₛ U (2+4*q) (2*q) α τLabel
      hLive ((Fintype.card_coe _).trans_le (hLabels.trans hJN)) hLX hRY hRelX hRelY hSum hU hU₀
      (by positivity) (by positivity) hBₛ hR hτLabel hMass hGap ⟨i,hγ.trans hi⟩
      hDeviationX hDeviationY hErr hSwitch
  exact ⟨⟨T,read,hOld,hVal,hAb,hSparse,hM,hL,hRt⟩,hBounds⟩

#print axioms placement_prepare_current_pairs_from_records

end

end DLP.PaperC
