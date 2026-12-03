import ThreeBlockPlacementPairRecords

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V C J L : Type*} [Fintype V] [Fintype J] {cell : V → C}

/-- The reserved label collects the internal bulk records. Every
crossing type retains its own label, indexed by its place in the
original record list. -/
def placementReserveKind (bulk : J → Prop) (i : J) : Option J :=
  if bulk i then none else some i

theorem placement_reserve_image_classical (s : Finset J) (bulk : J → Prop) :
    @Finset.image J (Option J) (Classical.decEq _) (placementReserveKind bulk) s =
      s.image (placementReserveKind bulk) := by
  ext l
  simp only [mem_image]

theorem placement_pair_class_subset (demand : J → PlacementDemand cell) (kind : J → L)
    (x y : C) (l : L) : placementPairClass demand kind x y l ⊆ placementPairTypes demand x y :=
  filter_subset _ _

theorem placement_reserve_cross_class (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (x y : C) (i : J)
    (hi : i ∈ placementPairTypes demand x y) (hBulk : ¬ bulk i) :
    placementPairClass demand (placementReserveKind bulk) x y (some i) = {i} := by
  ext j
  simp only [placementPairClass,mem_filter,mem_singleton]
  by_cases hj : bulk j
  · simp only [placementReserveKind,ite_eq_left hj,reduceCtorEq,and_false]
    exact ⟨False.elim,fun h => hBulk (h ▸ hj)⟩
  · simp only [placementReserveKind,ite_eq_right hj,Option.some.injEq]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hi,h⟩⟩

theorem placement_reserve_bulk_class (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (x y : C) :
    placementPairClass demand (placementReserveKind bulk) x y none =
      (placementPairTypes demand x y).filter bulk := by
  ext i
  by_cases hi : bulk i <;> simp [placementPairClass,placementReserveKind,hi]

theorem placement_reserve_cross_label (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (x y : C) (i : J) :
    some i ∈ (placementPairTypes demand x y).image (placementReserveKind bulk) ↔
      i ∈ placementPairTypes demand x y ∧ ¬ bulk i := by
  constructor
  · intro hi
    obtain ⟨j,hj,he⟩ := mem_image.mp hi
    by_cases hb : bulk j
    · simp [placementReserveKind,hb] at he
    · have h : j = i := by simpa [placementReserveKind,hb] using he
      subst i
      exact ⟨hj,hb⟩
  · rintro ⟨hi,hb⟩
    exact mem_image.mpr ⟨i,hi,ite_eq_right hb⟩

theorem placement_reserve_bulk_label (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (x y : C) :
    none ∈ (placementPairTypes demand x y).image (placementReserveKind bulk) ↔
      ∃ i ∈ placementPairTypes demand x y, bulk i := by
  constructor
  · intro hi
    obtain ⟨i,hi,he⟩ := mem_image.mp hi
    refine ⟨i,hi,?_⟩
    by_contra h
    simp [placementReserveKind,h] at he
  · rintro ⟨i,hi,hb⟩
    exact mem_image.mpr ⟨i,hi,ite_eq_left hb⟩

theorem placement_sum_record_width (S : Finset J) (record mass : J → ℕ) (n : ℝ)
    {W : ℝ} (hW : 0 ≤ W) (h : ∀ i ∈ S, |(record i : ℝ)-(mass i : ℝ)/n| ≤ W) :
    |((∑ i ∈ S, record i : ℕ) : ℝ)-((∑ i ∈ S, mass i : ℕ) : ℝ)/n| ≤
      (Fintype.card J : ℝ)*W := by
  simp only [Nat.cast_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |(record i : ℝ)-(mass i : ℝ)/n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, W := sum_le_sum h
    _ = (S.card : ℝ)*W := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S)) hW

/-- Aggregating a class of type records adds their deviations.
Both sides of the pair use the same class mass. -/
theorem placement_pair_ledger_width (demand : J → PlacementDemand cell) (kind : J → L)
    (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hLoad : ∀ u c, placementDirectedDegree cell available u c = ∑ i, (demand i).directedLoad u c)
    (hX : 0 < Fintype.card (ReserveFibre cell x)) (hY : 0 < Fintype.card (ReserveFibre cell y))
    {W : ℝ} (hW : 0 ≤ W)
    (hWidthX : ∀ i ∈ placementPairTypes demand x y, ∀ u : ReserveFibre cell x,
      |((demand i).degree u.1 : ℝ)-((demand i).count : ℝ)/Fintype.card (ReserveFibre cell x)| ≤ W)
    (hWidthY : ∀ i ∈ placementPairTypes demand x y, ∀ v : ReserveFibre cell y,
      |((demand i).degree v.1 : ℝ)-((demand i).count : ℝ)/Fintype.card (ReserveFibre cell y)| ≤ W) :
    let D := placement_pair_ledger demand kind available x y hne hTypes hLoad
    (∀ u l, |(D.left u l : ℝ)-D.base l*Fintype.card (ReserveFibre cell y)| ≤ (Fintype.card J : ℝ)*W) ∧
    ∀ v l, |(D.right v l : ℝ)-D.base l*Fintype.card (ReserveFibre cell x)| ≤ (Fintype.card J : ℝ)*W := by
  intro D
  let m := (Fintype.card (ReserveFibre cell x) : ℝ)
  let n := (Fintype.card (ReserveFibre cell y) : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr hX
  have hn : 0 < n := Nat.cast_pos.mpr hY
  have hBaseX (l : D.labels) : D.base l*n = (D.mass l : ℝ)/m := by
    change (D.mass l : ℝ)/(m*n)*n = _
    field_simp [hm.ne',hn.ne']
  have hBaseY (l : D.labels) : D.base l*m = (D.mass l : ℝ)/n := by
    change (D.mass l : ℝ)/(m*n)*m = _
    field_simp [hm.ne',hn.ne']
  constructor
  · intro u l
    change |(D.left u l : ℝ)-D.base l*n| ≤ _
    rw [hBaseX]
    exact placement_sum_record_width (placementPairClass demand kind x y l.1)
      (fun i => (demand i).degree u.1) (fun i => (demand i).count) m hW
      (fun i hi => hWidthX i (mem_filter.mp hi).1 u)
  · intro v l
    change |(D.right v l : ℝ)-D.base l*m| ≤ _
    rw [hBaseY]
    exact placement_sum_record_width (placementPairClass demand kind x y l.1)
      (fun i => (demand i).degree v.1) (fun i => (demand i).count) n hW
      (fun i hi => hWidthY i (mem_filter.mp hi).1 v)

/-- One bulk contributor at the group cutoff already supplies
the required lower density for the whole reserve class. -/
theorem placement_bulk_label_density (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hLoad : ∀ u c, placementDirectedDegree cell available u c = ∑ i, (demand i).directedLoad u c)
    {m Λ θ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (hθ : 0 ≤ θ)
    (hX : 0 < Fintype.card (ReserveFibre cell x)) (hY : 0 < Fintype.card (ReserveFibre cell y))
    (hSizeX : (Fintype.card (ReserveFibre cell x) : ℝ) ≤ Λ*m)
    (hSizeY : (Fintype.card (ReserveFibre cell y) : ℝ) ≤ Λ*m)
    (hBulk : ∀ i ∈ placementPairTypes demand x y, bulk i → θ*m^2 ≤ (demand i).count) :
    let D := placement_pair_ledger demand (placementReserveKind bulk) available x y hne hTypes hLoad
    ∀ l : D.labels, l.1 = none → θ/Λ^2 ≤ D.base l := by
  intro D l hl
  have hn : none ∈ D.labels := by rw [← hl]; exact l.2
  dsimp only [D, placement_pair_ledger] at hn
  have hImage : @Finset.image J (Option J) (Classical.decEq _) (placementReserveKind bulk)
      (placementPairTypes demand x y) =
      (placementPairTypes demand x y).image (placementReserveKind bulk) := by
    ext l'
    simp only [mem_image]
  rw [hImage] at hn
  obtain ⟨i,hi,hB⟩ := (placement_reserve_bulk_label demand bulk x y).mp hn
  have hMem : i ∈ placementPairClass demand (placementReserveKind bulk) x y l.1 := by
    rw [hl,placement_reserve_bulk_class]
    exact mem_filter.mpr ⟨hi,hB⟩
  have hMass : θ*m^2 ≤ (D.mass l : ℝ) :=
    (hBulk i hi hB).trans (Nat.cast_le.mpr (single_le_sum (fun j _ => Nat.zero_le (demand j).count) hMem))
  let p := (Fintype.card (ReserveFibre cell x) : ℝ)*Fintype.card (ReserveFibre cell y)
  have hp : 0 < p := mul_pos (Nat.cast_pos.mpr hX) (Nat.cast_pos.mpr hY)
  have hh : p ≤ (Λ*m)^2 := by
    rw [pow_two]
    exact mul_le_mul hSizeX hSizeY (Nat.cast_nonneg _) (mul_nonneg hΛ.le hm.le)
  change θ/Λ^2 ≤ (D.mass l : ℝ)/p
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ (θ/Λ^2)*(Λ*m)^2 := mul_le_mul_of_nonneg_left hh (div_nonneg hθ (sq_nonneg Λ))
    _ = θ*m^2 := by field_simp [hΛ.ne']
    _ ≤ _ := hMass

#print axioms placement_reserve_cross_class
#print axioms placement_pair_ledger_width
#print axioms placement_bulk_label_density

end

end DLP.PaperC
