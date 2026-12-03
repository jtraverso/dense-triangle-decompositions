import ThreeBlockPlacementCurrentLater
import ThreeBlockPlacementPairHost
import ThreeBlockPlacementPairPartition

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C J I : Type*} [Fintype V] [Fintype J] {cell : V → C}

theorem placement_pair_ledger_card (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hLoad : ∀ u c, placementDirectedDegree cell available u c =
      ∑ i, (demand i).directedLoad u c) :
    let D := placement_pair_ledger demand (placementReserveKind bulk) available x y hne hTypes hLoad
    Fintype.card D.labels ≤ Fintype.card J := by
  intro D
  rw [Fintype.card_coe]
  change (@Finset.image J (Option J) (Classical.decEq _) (placementReserveKind bulk)
    (placementPairTypes demand x y)).card ≤ _
  rw [placement_reserve_image_classical]
  exact card_image_le.trans (card_le_univ _)

/-- On a current–later pair each label represents one type. Its
mass and both degree sequences are the original type records, so
there is no factor for aggregating their widths. -/
theorem placement_cross_ledger_records (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hLoad : ∀ u c, placementDirectedDegree cell available u c =
      ∑ i, (demand i).directedLoad u c)
    (hCross : ∀ i ∈ placementPairTypes demand x y, ¬ bulk i) :
    let D := placement_pair_ledger demand (placementReserveKind bulk) available x y hne hTypes hLoad
    ∀ l : D.labels, ∃ i ∈ placementPairTypes demand x y,
      l.1 = some i ∧ D.mass l = (demand i).count ∧
        (∀ u, D.left u l = (demand i).degree u.1) ∧
        (∀ v, D.right v l = (demand i).degree v.1) := by
  intro D l
  have heq := congrArg (fun s : Finset (Option J) => l.1 ∈ s)
    (placement_reserve_image_classical (placementPairTypes demand x y) bulk)
  have hm := heq.mp l.2
  obtain ⟨i,hi,he⟩ := mem_image.mp hm
  have hEq : l.1 = some i := he.symm.trans (ite_eq_right (hCross i hi))
  have hc := placement_reserve_cross_class demand bulk x y i hi (hCross i hi)
  refine ⟨i,hi,hEq,?_,?_,?_⟩
  · change (∑ j ∈ placementPairClass demand (placementReserveKind bulk) x y l.1, (demand j).count) = _
    rw [hEq,hc,sum_singleton]
  · intro u
    change (∑ j ∈ placementPairClass demand (placementReserveKind bulk) x y l.1, (demand j).degree u.1) = _
    rw [hEq,hc,sum_singleton]
  · intro v
    change (∑ j ∈ placementPairClass demand (placementReserveKind bulk) x y l.1, (demand j).degree v.1) = _
    rw [hEq,hc,sum_singleton]

set_option maxHeartbeats 1000000 in
/-- Realize the cross-scale pair directly from the post-placement
physical degrees, including the case in which the pair is exhausted. -/
theorem placement_realize_cross_pair_from_records (q : ℕ) {W F₀ K : ℝ}
    (hq : 0 < q) (hW : 0 ≤ W) (hF₀ : 0 ≤ F₀) (hK : 0 ≤ K) :
    ∃ B₀ ≥ 1, ∀ B ≥ B₀, ∃ ε₀ > 0, ∃ m₀ : ℕ,
      ∀ {V C I J : Type} [Fintype V] [Fintype J] {cell : V → C},
      ∀ (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
        (demand : J → PlacementDemand cell) (bulk : J → Prop) (x y : C) (hne : x ≠ y) (E ε M : ℝ),
        m₀ ≤ Fintype.card (ReserveFibre cell x) →
        0 < Fintype.card (ReserveFibre cell x) →
        Fintype.card (ReserveFibre cell x) ≤ Fintype.card (ReserveFibre cell y) →
        Fintype.card J ≤ q →
        (∀ i, (demand i).Allows H F) →
        (∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z)) →
        (∀ u c, placementDirectedDegree cell (edges H \ used) u c = ∑ i, (demand i).directedLoad u c) →
        (∀ i ∈ placementPairTypes demand x y, ¬ bulk i) →
        0 ≤ E → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ M →
        E ≤ ε*Fintype.card (ReserveFibre cell x) → M ≤ ε*Fintype.card (ReserveFibre cell y) →
        M ≤ K*Fintype.card (ReserveFibre cell x) →
        let R := B*(E+F₀+W+1)
        let H₀ := E+F₀+q*(R+W)
        (∀ u : ReserveFibre cell x, (placementDirectedDegree cell used u.1 y : ℝ) ≤ H₀+M+q*W) →
        (∀ v : ReserveFibre cell y, (placementDirectedDegree cell used v.1 x : ℝ) ≤
          H₀+(Fintype.card (ReserveFibre cell x) : ℝ)*M/Fintype.card (ReserveFibre cell y)+q*W) →
        (∀ i ∈ placementPairTypes demand x y, R*Fintype.card (ReserveFibre cell x) ≤ (demand i).count) →
        (∀ i ∈ placementPairTypes demand x y, ∀ u : ReserveFibre cell x,
          |((demand i).degree u.1 : ℝ)-(demand i).count/Fintype.card (ReserveFibre cell x)| ≤ W) →
        (∀ i ∈ placementPairTypes demand x y, ∀ v : ReserveFibre cell y,
          |((demand i).degree v.1 : ℝ)-(demand i).count/Fintype.card (ReserveFibre cell y)| ≤ W) →
        Nonempty (PlacementPairPartition demand (placementReserveKind bulk) (edges H \ used) x y) := by
  obtain ⟨B₀,hB₀,hActual⟩ := placement_realize_current_later_pair q hq hW hF₀ hK
  refine ⟨B₀,hB₀,?_⟩
  intro B hB
  obtain ⟨ε₀,hε₀,m₀,hActual⟩ := hActual B hB
  refine ⟨ε₀,hε₀,m₀,?_⟩
  intro V C I J _ _ cell H F used demand bulk x y hne E ε M hSize hX hXY hqJ hAllows hNonempty hLoad hCross
    hE hε hε' hM hEarly hLater hGroup R H₀ hLeft hRight hMass hWidthX hWidthY
  by_cases hTypes : (placementPairTypes demand x y).Nonempty
  · let D := placement_pair_ledger demand (placementReserveKind bulk) (edges H \ used)
      x y hne hTypes hLoad
    let old := placementFibreHoles (cell := cell) used x y
    have hLive := placement_pair_ledger_live_iff_not_used H F demand (placementReserveKind bulk)
      used x y hne hTypes hAllows hNonempty hLoad
    have hqD := (placement_pair_ledger_card demand bulk (edges H \ used) x y hne hTypes hLoad).trans hqJ
    have hRows := (placement_fibre_holes_degrees (cell := cell) (x := x) (y := y) used).1
    have hCols := (placement_fibre_holes_degrees (cell := cell) (x := x) (y := y) used).2
    have hOrig := placement_cross_ledger_records demand bulk (edges H \ used) x y hne hTypes hLoad hCross
    have hBaseX (l : D.labels) :
        D.base l*Fintype.card (ReserveFibre cell y) = (D.mass l : ℝ)/Fintype.card (ReserveFibre cell x) := by
      have hx : (0 : ℝ) < Fintype.card (ReserveFibre cell x) := Nat.cast_pos.mpr hX
      have hy : (0 : ℝ) < Fintype.card (ReserveFibre cell y) := Nat.cast_pos.mpr (hX.trans_le hXY)
      unfold ReservePairLedger.base
      field_simp [hx.ne',hy.ne']
    have hBaseY (l : D.labels) :
        D.base l*Fintype.card (ReserveFibre cell x) = (D.mass l : ℝ)/Fintype.card (ReserveFibre cell y) := by
      have hx : (0 : ℝ) < Fintype.card (ReserveFibre cell x) := Nat.cast_pos.mpr hX
      have hy : (0 : ℝ) < Fintype.card (ReserveFibre cell y) := Nat.cast_pos.mpr (hX.trans_le hXY)
      unfold ReservePairLedger.base
      field_simp [hx.ne',hy.ne']
    obtain ⟨p,hSep,hCover,hRecs⟩ := hActual hSize hX hXY D old E ε M hE hε hε' hM hLive hqD
      hEarly hLater hGroup (fun u => by rw [hRows u]; exact hLeft u)
      (fun v => by rw [hCols v]; exact hRight v)
      (fun l => by
        obtain ⟨i,hi,_,hm,_,_⟩ := hOrig l
        rw [hm]
        exact hMass i hi)
      (fun u l => by
        obtain ⟨i,hi,_,hm,hl,_⟩ := hOrig l
        rw [hBaseX,hm,hl]
        exact hWidthX i hi u)
      (fun v l => by
        obtain ⟨i,hi,_,hm,_,hr⟩ := hOrig l
        rw [hBaseY,hm,hr]
        exact hWidthY i hi v)
    obtain ⟨P,_⟩ := placement_partition_from_labels demand (placementReserveKind bulk)
      (edges H \ used) x y hne hTypes hLoad p hSep (fun e => (hLive e.1 e.2).trans (hCover e)) hRecs
    exact ⟨P⟩
  · exact ⟨placement_empty_pair_partition demand (placementReserveKind bulk)
      (edges H \ used) x y hne (not_nonempty_iff_eq_empty.mp hTypes) hLoad⟩

#print axioms placement_pair_ledger_card
#print axioms placement_cross_ledger_records
#print axioms placement_realize_cross_pair_from_records

end

end DLP.PaperC
