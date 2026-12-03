/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
-/
module

public import S10MixedCover
public import S10ParityBounds

@[expose] public section

/-!
# S10: the normalized majority and its actual twin classes

The normalization hypothesis concerns actual edges meeting the minority.
The majority sign rule is proved from actual bad-neighbour bounds. Missing
pairs are never assigned a codegree condition.
-/

noncomputable section

namespace DLP.S10MajorityStructure

open Finset DLP.S10MixedCore DLP.S10MixedCover DLP.S10ParityBounds
open DLP.S10FractionalCover DLP.S10Twins DLP.S10GraphRows

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (f : V → V → Bool) (p : V → Bool)

/-- Signs on present edges meeting the minority have been switched positive. -/
def MinorityNormalized : Prop :=
  ∀ u v, G.Adj u v → (p u = true ∨ p v = true) → f u v = false

/-- A negative majority triangle must have all three edge signs negative.
Any positive edge supplies a cover of its actual common neighbourhood. -/
theorem majority_triangle_positive_of_positive_edge
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hpu : p u = false) (hpv : p v = false) (hpw : p w = false)
    (hpositive : f u v = false ∨ f u w = false ∨ f v w = false) :
    signTriangle (f u v) (f u w) (f v w) = false := by
  cases hnegative : signTriangle (f u v) (f u w) (f v w) with
  | false => rfl
  | true =>
      apply False.elim
      apply no_commonThree_bad_cover G f p h (by omega) u v w huv huw hvw
      intro x hux hvx hwx
      have hcolumn : p x = true → f u x = false ∧ f v x = false ∧ f w x = false := by
        intro hpx
        exact ⟨hNormal u x hux (Or.inr hpx), hNormal v x hvx (Or.inr hpx),
          hNormal w x hwx (Or.inr hpx)⟩
      simpa only [badBit, hpu, hpv, hpw] using
        singleton_path_three_rows (f u v) (f u w) (f v w) (f u x) (f v x) (f w x)
          (p x) hnegative hpositive hcolumn

/-- A positive actual majority edge has equal sign rows on every common
neighbour, in either parity class. -/
theorem positive_majority_edge_rowProduct_zero
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (huv : G.Adj u v) (hpu : p u = false) (hpv : p v = false)
    (hpositive : f u v = false) (x : V) (hx : x ∈ commonNeighbors G u v) :
    rowProduct f u v x = false := by
  obtain ⟨hux, hvx⟩ := (mem_commonNeighbors G u v x).mp hx
  cases hpx : p x with
  | true =>
      have hu := hNormal u x hux (Or.inr hpx)
      have hv := hNormal v x hvx (Or.inr hpx)
      simp [rowProduct, hu, hv]
  | false =>
      have ht := majority_triangle_positive_of_positive_edge G f p h hregion hNormal
        u v x huv hux hvx hpu hpv hpx (Or.inl hpositive)
      simpa only [signTriangle, hpositive, Bool.false_xor, rowProduct] using ht

theorem positive_majority_edge_twin
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (huv : G.Adj u v) (hpu : p u = false) (hpv : p v = false)
    (hpositive : f u v = false) : Twin G f p u v :=
  ⟨hpu.trans hpv.symm, false,
    positive_majority_edge_rowProduct_zero G f p h hregion hNormal u v huv hpu hpv hpositive⟩

/-- An actual twin edge in the majority is positive: a common minority
neighbour reads its oriented twin constant as zero. -/
theorem twin_majority_edge_positive
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (huv : G.Adj u v) (htwin : Twin G f p u v) : f u v = false := by
  obtain ⟨x, hpx, hux, hvx⟩ := minority_common_neighbor G f p h hlarge u v
  have ho := actual_twin_orientation G f p h hregion hminority u v huv htwin
    x ((mem_commonNeighbors G u v x).mpr ⟨hux, hvx⟩)
  have hu := hNormal u x hux (Or.inr hpx)
  have hv := hNormal v x hvx (Or.inr hpx)
  simpa only [rowProduct, hu, hv, Bool.xor_self] using ho.symm

/-- The normalized sign rule on actual majority edges is exactly the twin
equivalence relation. -/
theorem majority_edge_positive_iff_twin
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (huv : G.Adj u v) (hpu : p u = false) (hpv : p v = false) :
    f u v = false ↔ Twin G f p u v :=
  ⟨positive_majority_edge_twin G f p h hregion hNormal u v huv hpu hpv,
    twin_majority_edge_positive G f p h hregion hminority hlarge hNormal u v huv⟩

/-- The full finite twin class of a representative. When its parity is zero,
all its vertices belong to the majority. -/
def twinClass (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => Twin G f p u x

omit [DecidableEq V] in
@[simp] theorem mem_twinClass (u x : V) :
    x ∈ twinClass G f p u ↔ Twin G f p u x := by
  classical
  simp [twinClass]

omit [DecidableEq V] in
theorem self_mem_twinClass (u : V) : u ∈ twinClass G f p u := by
  simp [twin_refl G f p u]

omit [DecidableEq V] in
theorem twinClass_parity (u x : V) (hx : x ∈ twinClass G f p u) : p x = p u :=
  ((mem_twinClass G f p u x).mp hx).1.symm

/-- Every normalized majority twin class is covered by a bad link through
one of its vertices and an actual minority neighbour. -/
theorem majority_twinClass_card_le
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p) (u : V) (hpu : p u = false) :
    (twinClass G f p u).card ≤ h.M + 2 * h.D := by
  obtain ⟨a, hpa, hua, _⟩ := minority_common_neighbor G f p h hlarge u u
  apply set_card_le_bad_two_missing G f p h (twinClass G f p u) u a hua
  intro x hx hux hax
  have hpx : p x = false := (twinClass_parity G f p u x hx).trans hpu
  have huxbit := twin_majority_edge_positive G f p h hregion hminority hlarge hNormal
    u x hux ((mem_twinClass G f p u x).mp hx)
  have huabit := hNormal u a hua (Or.inr hpa)
  have haxbit := hNormal a x hax (Or.inl hpa)
  simp [badBit, triangleBit, signTriangle, hpu, hpa, hpx, huabit, huxbit, haxbit]

/-- A differing row product on two majority centres can occur only in one
of their twin classes. This uses the sign rule only on actual incidences. -/
theorem negative_rowPart_subset_classes
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (hpu : p u = false) (hpv : p v = false) :
    rowPart G f u v true ⊆ twinClass G f p u ∪ twinClass G f p v := by
  intro x hx
  obtain ⟨⟨hux, hvx⟩, hrow⟩ := (mem_rowPart G f u v x true).mp hx
  have hpx : p x = false := by
    cases hp : p x with
    | false => rfl
    | true =>
        have hu := hNormal u x hux (Or.inr hp)
        have hv := hNormal v x hvx (Or.inr hp)
        simp [rowProduct, hu, hv] at hrow
  have hsign : f u x = false ∨ f v x = false := by
    have hid : ∀ a b : Bool, Bool.xor a b = true → a = false ∨ b = false := by decide
    exact hid _ _ hrow
  rcases hsign with hu | hv
  · apply Finset.mem_union.mpr
    exact Or.inl ((mem_twinClass G f p u x).mpr
      (positive_majority_edge_twin G f p h hregion hNormal u x hux hpu hpx hu))
  · apply Finset.mem_union.mpr
    exact Or.inr ((mem_twinClass G f p v x).mpr
      (positive_majority_edge_twin G f p h hregion hNormal v x hvx hpv hpx hv))

/-- Two distinct majority classes have combined mass at least the common
neighbourhood minus the bounded equal-sign part. Written without subtraction
to keep the exact finite cardinal statement valid at every endpoint. -/
theorem distinct_majority_class_pair_lower
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (hpu : p u = false) (hpv : p v = false) (hnt : ¬Twin G f p u v) :
    Fintype.card V ≤ (twinClass G f p u).card + (twinClass G f p v).card +
      2 * h.M + 3 * h.D := by
  have hpart := nonTwin_rowPart_card_le G f p h u v hnt false
  have hcover := Finset.card_le_card
    (negative_rowPart_subset_classes G f p h hregion hNormal u v hpu hpv)
  have hunion := Finset.card_union_le (twinClass G f p u) (twinClass G f p v)
  have hsum := rowPart_card_sum G f u v
  have hcommon := commonNeighbors_card_lower G h u v
  omega

omit [DecidableEq V] in
/-- Representatives related by twins determine exactly the same finite class. -/
theorem twinClass_eq_of_twin
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    {u v : V} (ht : Twin G f p u v) :
    twinClass G f p u = twinClass G f p v := by
  ext x
  simp only [mem_twinClass]
  exact ⟨fun hx => twin_trans G f p h hregion (twin_symm G f p ht) hx,
    fun hx => twin_trans G f p h hregion ht hx⟩

/-- Any actual edge between distinct majority classes is negative. -/
theorem majority_edge_negative_of_not_twin
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (huv : G.Adj u v) (hpu : p u = false) (hpv : p v = false)
    (hnt : ¬Twin G f p u v) : f u v = true := by
  cases hs : f u v with
  | true => rfl
  | false =>
      exact False.elim (hnt (positive_majority_edge_twin G f p h hregion hNormal u v huv hpu hpv hs))

/-- Although the representatives need not be adjacent, two distinct majority
classes always contain a present edge between them. -/
theorem exists_edge_between_distinct_majority_classes
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (hpu : p u = false) (hpv : p v = false) (hnt : ¬Twin G f p u v) :
    ∃ x ∈ twinClass G f p u, ∃ y ∈ twinClass G f p v, G.Adj x y := by
  have hlower := distinct_majority_class_pair_lower G f p h hregion hNormal u v hpu hpv hnt
  by_cases hlarge : h.D < (twinClass G f p u).card
  · have hlt : (DLP.S11Density.closedMissing G v).card < (twinClass G f p u).card :=
      lt_of_le_of_lt (h.missing v) hlarge
    obtain ⟨x, hx, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hvx : G.Adj v x := by simpa using hnot
    exact ⟨x, hx, v, self_mem_twinClass G f p v, hvx.symm⟩
  · have hlarge' : h.D < (twinClass G f p v).card := by omega
    have hlt : (DLP.S11Density.closedMissing G u).card < (twinClass G f p v).card :=
      lt_of_le_of_lt (h.missing u) hlarge'
    obtain ⟨y, hy, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have huy : G.Adj u y := by simpa using hnot
    exact ⟨u, self_mem_twinClass G f p u, y, hy, huy⟩

/-- A negative actual pair sees every common majority vertex outside its
two twin classes as a bad completion. -/
theorem majority_outside_pair_card_le_of_edge
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (huv : G.Adj u v) (hpu : p u = false) (hpv : p v = false)
    (hnt : ¬Twin G f p u v) :
    (parityClass p false \ (twinClass G f p u ∪ twinClass G f p v)).card ≤ h.M + 2 * h.D := by
  have huvbit := majority_edge_negative_of_not_twin G f p h hregion hNormal u v huv hpu hpv hnt
  apply set_card_le_bad_two_missing G f p h _ u v huv
  intro x hx hux hvx
  obtain ⟨hpx, hnot⟩ := Finset.mem_sdiff.mp hx
  have hp0 := (mem_parityClass p false x).mp hpx
  have hnxu : ¬Twin G f p u x := by
    intro ht
    exact hnot (Finset.mem_union_left _ ((mem_twinClass G f p u x).mpr ht))
  have hnxv : ¬Twin G f p v x := by
    intro ht
    exact hnot (Finset.mem_union_right _ ((mem_twinClass G f p v x).mpr ht))
  have huxbit := majority_edge_negative_of_not_twin G f p h hregion hNormal u x hux hpu hp0 hnxu
  have hvxbit := majority_edge_negative_of_not_twin G f p h hregion hNormal v x hvx hpv hp0 hnxv
  simp [badBit, triangleBit, signTriangle, hpu, hpv, hp0, huvbit, huxbit, hvxbit]

/-- Every pair of distinct majority classes has an outside-complement budget
`M + 2D`, even when the selected representatives themselves are not adjacent.
This is the finite cardinal input for the three-class weight theorem. -/
theorem majority_outside_pair_card_le
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (hpu : p u = false) (hpv : p v = false) (hnt : ¬Twin G f p u v) :
    (parityClass p false \ (twinClass G f p u ∪ twinClass G f p v)).card ≤ h.M + 2 * h.D := by
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    exists_edge_between_distinct_majority_classes G f p h hregion hNormal u v hpu hpv hnt
  have htux := (mem_twinClass G f p u x).mp hx
  have htvy := (mem_twinClass G f p v y).mp hy
  have hpx : p x = false := htux.1.symm.trans hpu
  have hpy : p y = false := htvy.1.symm.trans hpv
  have hnxy : ¬Twin G f p x y := by
    intro htxy
    exact hnt (twin_trans G f p h hregion htux
      (twin_trans G f p h hregion htxy (twin_symm G f p htvy)))
  rw [twinClass_eq_of_twin G f p h hregion htux, twinClass_eq_of_twin G f p h hregion htvy]
  exact majority_outside_pair_card_le_of_edge G f p h hregion hNormal x y hxy hpx hpy hnxy

end DLP.S10MajorityStructure
