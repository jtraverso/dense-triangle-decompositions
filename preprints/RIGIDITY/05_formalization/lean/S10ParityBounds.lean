module

public import S10MixedCore

@[expose] public section

/-!
# Nonconstant parity from actual bad-triangle counts

The four-face identity is used only on actual graph tetrahedra. A constant
parity and a bad triangle would cover its common neighbourhood by three bad
links, contradicting the S10 finite region.
-/

namespace DLP.S10ParityBounds

open DLP.S10MixedCore DLP.S10FractionalCover DLP.S11Density

theorem constant_parity_three_faces : ∀ a b c d e f q : Bool,
    triangleBit a b d q q q = true →
      triangleBit a c e q q q = true ∨
      triangleBit b c f q q q = true ∨
      triangleBit d e f q q q = true := by decide

theorem one_minority_three_faces : ∀ a b c d e f : Bool,
    triangleBit a b d true false false = false →
      triangleBit a c e true false false = true ∨
      triangleBit b c f true false false = true ∨
      triangleBit d e f false false false = true := by decide

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (f : V → V → Bool) (p : V → Bool)

def HasBadTriangle : Prop :=
  ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧ badBit f p u v w = true

theorem commonThree_subset_three_bad_of_constant
    (u v w : V) (hconst : ∀ x, p x = p u)
    (hbad : badBit f p u v w = true) :
    commonThree G u v w ⊆
      (badNeighbors G f p u v ∪ badNeighbors G f p u w) ∪ badNeighbors G f p v w := by
  classical
  intro x hx
  obtain ⟨hu, hv, hw⟩ := (mem_commonThree G u v w x).mp hx
  have hb : triangleBit (f u v) (f u w) (f v w) (p u) (p u) (p u) = true := by
    simpa only [badBit, hconst v, hconst w] using hbad
  have hc := constant_parity_three_faces
    (f u v) (f u w) (f u x) (f v w) (f v x) (f w x) (p u) hb
  have hc' : badBit f p u v x = true ∨ badBit f p u w x = true ∨
      badBit f p v w x = true := by
    simpa only [badBit, hconst v, hconst w, hconst x] using hc
  rcases hc' with h | h | h
  · simp [hu, hv, h]
  · simp [hu, hw, h]
  · simp [hv, hw, h]

theorem constant_parity_obstruction_bound (h : MixedData G f p)
    (hnontrivial : HasBadTriangle G f p)
    (hconst : ∀ u v, p u = p v) :
    Fintype.card V ≤ 3 * h.D + 3 * h.M := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, hb⟩ := hnontrivial
  have hs := commonThree_subset_three_bad_of_constant G f p u v w
    (fun x => hconst x u) hb
  have hc := Finset.card_le_card hs
  have h₁ := Finset.card_union_le (badNeighbors G f p u v) (badNeighbors G f p u w)
  have h₂ := Finset.card_union_le
    (badNeighbors G f p u v ∪ badNeighbors G f p u w) (badNeighbors G f p v w)
  have hab := h.bad u v huv
  have hac := h.bad u w huw
  have hbc := h.bad v w hvw
  have hlower := commonThree_card_lower G h u v w
  omega

theorem exists_opposite_parity (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hnontrivial : HasBadTriangle G f p) :
    ∃ u v : V, p u ≠ p v := by
  classical
  by_contra hn
  have hc : ∀ u v, p u = p v := by simpa using hn
  have hh := constant_parity_obstruction_bound G f p h hnontrivial hc
  omega

theorem both_parities (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hnontrivial : HasBadTriangle G f p) :
    (∃ u, p u = true) ∧ (∃ v, p v = false) := by
  obtain ⟨u, v, huv⟩ := exists_opposite_parity G f p h hregion hnontrivial
  cases hu : p u <;> cases hv : p v
  · exact False.elim (huv (hu.trans hv.symm))
  · exact ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
  · exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  · exact False.elim (huv (hu.trans hv.symm))

def parityClass (s : Bool) : Finset V := Finset.univ.filter (fun x => p x = s)

omit [DecidableEq V] in
@[simp] theorem mem_parityClass (s : Bool) (x : V) :
    x ∈ parityClass p s ↔ p x = s := by simp [parityClass]

omit [DecidableEq V] in
theorem parity_card_partition :
    (parityClass p true).card + (parityClass p false).card = Fintype.card V := by
  simpa [parityClass] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (fun x => p x = true))

omit [DecidableEq V] in
theorem majority_class_large (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card) :
    h.M + 2 * h.D < (parityClass p false).card := by
  have hp := parity_card_partition p
  omega

/-- Any set covered on common neighbours by one actual bad link has the
original bad-degree budget plus two missing-degree budgets. -/
theorem set_card_le_bad_two_missing (h : MixedData G f p)
    (X : Finset V) (u v : V) (huv : G.Adj u v)
    (hbad : ∀ x ∈ X, G.Adj u x → G.Adj v x → badBit f p u v x = true) :
    X.card ≤ h.M + 2 * h.D := by
  have hsub : X ⊆ (badNeighbors G f p u v ∪ closedMissing G u) ∪ closedMissing G v := by
    intro x hx
    by_cases hu : G.Adj u x
    · by_cases hv : G.Adj v x
      · have hb := hbad x hx hu hv
        simp [hu, hv, hb]
      · simp [hv]
    · simp [hu]
  have hc := Finset.card_le_card hsub
  have h₁ := Finset.card_union_le (badNeighbors G f p u v) (closedMissing G u)
  have h₂ := Finset.card_union_le
    (badNeighbors G f p u v ∪ closedMissing G u) (closedMissing G v)
  have hb := h.bad u v huv
  have hu := h.missing u
  have hv := h.missing v
  omega

theorem equal_parity_bit_formula : ∀ a b c q r : Bool,
    triangleBit a b c q q r = Bool.xor (Bool.xor a (Bool.xor b c)) r := by decide

omit [Fintype V] [DecidableEq V] in
theorem badBit_of_equal_parity (u v x : V) (hp : p u = p v) :
    badBit f p u v x = Bool.xor (Bool.xor (f u v) (rowProduct f u v x)) (p x) := by
  unfold badBit rowProduct
  rw [← hp]
  exact equal_parity_bit_formula _ _ _ _ _

/-- A real twin edge is oriented toward the smaller parity class: its
constant row product is exactly its own sign. -/
theorem actual_twin_orientation (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (u v : V) (huv : G.Adj u v) (htwin : Twin G f p u v) :
    ∀ x ∈ commonNeighbors G u v, rowProduct f u v x = f u v := by
  obtain ⟨hp, s, hs⟩ := htwin
  have hsign : s = f u v := by
    by_contra hn
    have hb := set_card_le_bad_two_missing G f p h (parityClass p false) u v huv
      (by
        intro x hx hux hvx
        have hpx := (mem_parityClass p false x).mp hx
        have hprod := hs x ((mem_commonNeighbors G u v x).mpr ⟨hux, hvx⟩)
        rw [badBit_of_equal_parity f p u v x hp, hprod, hpx]
        cases ha : f u v <;> cases hb : s <;> simp_all)
    have hl := majority_class_large G f p h hregion hminority
    omega
  intro x hx
  exact (hs x hx).trans hsign

theorem minority_card_upper_of_twin_edge (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (u v : V) (huv : G.Adj u v) (htwin : Twin G f p u v) :
    (parityClass p true).card ≤ h.M + 2 * h.D := by
  have ho := actual_twin_orientation G f p h hregion hminority u v huv htwin
  apply set_card_le_bad_two_missing G f p h (parityClass p true) u v huv
  intro x hx hux hvx
  have hp := (mem_parityClass p true x).mp hx
  have hr := ho x ((mem_commonNeighbors G u v x).mpr ⟨hux, hvx⟩)
  rw [badBit_of_equal_parity f p u v x htwin.1, hr, hp]
  simp

/-- A large parity-zero class contains a good triangle through any fixed
vertex. Both choices avoid actual missing or bad incidences. -/
theorem exists_good_minority_triangle (h : MixedData G f p)
    (hlarge : h.M + 2 * h.D < (parityClass p false).card)
    (u : V) :
    ∃ v w : V, p v = false ∧ p w = false ∧
      G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧ badBit f p u v w = false := by
  have hm := h.missing u
  have hlt : (closedMissing G u).card < (parityClass p false).card := by omega
  obtain ⟨v, hv, huv'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hpv := (mem_parityClass p false v).mp hv
  have huv : G.Adj u v := by simpa using huv'
  let avoid := (closedMissing G u ∪ closedMissing G v) ∪ badNeighbors G f p u v
  have hc : avoid.card ≤ 2 * h.D + h.M := by
    have h₁ := Finset.card_union_le (closedMissing G u) (closedMissing G v)
    have h₂ := Finset.card_union_le
      (closedMissing G u ∪ closedMissing G v) (badNeighbors G f p u v)
    have hv := h.missing v
    have hb := h.bad u v huv
    dsimp [avoid]
    omega
  have hlt' : avoid.card < (parityClass p false).card := by omega
  obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
  have hpw := (mem_parityClass p false w).mp hw
  have huw : G.Adj u w := by
    by_contra hn
    apply hw'
    simp [avoid, hn]
  have hvw : G.Adj v w := by
    by_contra hn
    apply hw'
    simp [avoid, hn]
  have hgood : badBit f p u v w = false := by
    cases hb : badBit f p u v w
    · rfl
    · apply False.elim
      apply hw'
      simp [avoid, huw, hvw, hb]
  exact ⟨v, w, hpv, hpw, huv, huw, hvw, hgood⟩

theorem majority_card_upper (h : MixedData G f p)
    (hlarge : h.M + 2 * h.D < (parityClass p false).card)
    (hone : ∃ u : V, p u = true) :
    (parityClass p false).card ≤ 3 * h.D + 3 * h.M := by
  obtain ⟨u, hpu⟩ := hone
  obtain ⟨v, w, hpv, hpw, huv, huw, hvw, hgood⟩ :=
    exists_good_minority_triangle G f p h hlarge u
  let X := parityClass p false ∩ commonThree G u v w
  have hXsub : X ⊆
      (badNeighbors G f p u v ∪ badNeighbors G f p u w) ∪ badNeighbors G f p v w := by
    intro x hx
    obtain ⟨hpx, hux, hvx, hwx⟩ : p x = false ∧ G.Adj u x ∧ G.Adj v x ∧ G.Adj w x := by
      simpa [X] using hx
    have hg : triangleBit (f u v) (f u w) (f v w) true false false = false := by
      simpa only [badBit, hpu, hpv, hpw] using hgood
    have hh := one_minority_three_faces
      (f u v) (f u w) (f u x) (f v w) (f v x) (f w x) hg
    have hh' : badBit f p u v x = true ∨ badBit f p u w x = true ∨
        badBit f p v w x = true := by
      simpa only [badBit, hpu, hpv, hpw, hpx] using hh
    rcases hh' with hb | hb | hb
    · simp [hux, hvx, hb]
    · simp [hux, hwx, hb]
    · simp [hvx, hwx, hb]
  have hXcard : X.card ≤ 3 * h.M := by
    have hc := Finset.card_le_card hXsub
    have h₁ := Finset.card_union_le (badNeighbors G f p u v) (badNeighbors G f p u w)
    have h₂ := Finset.card_union_le
      (badNeighbors G f p u v ∪ badNeighbors G f p u w) (badNeighbors G f p v w)
    have hab := h.bad u v huv
    have hac := h.bad u w huw
    have hbc := h.bad v w hvw
    omega
  have hcover : parityClass p false ⊆
      ((X ∪ closedMissing G u) ∪ closedMissing G v) ∪ closedMissing G w := by
    intro x hx
    by_cases ha : G.Adj u x
    · by_cases hb : G.Adj v x
      · by_cases hc : G.Adj w x
        · have hX : x ∈ X := by simp [X, hx, ha, hb, hc]
          simp [hX]
        · simp [hc]
      · simp [hb]
    · simp [ha]
  have hcard := Finset.card_le_card hcover
  have h₁ := Finset.card_union_le X (closedMissing G u)
  have h₂ := Finset.card_union_le (X ∪ closedMissing G u) (closedMissing G v)
  have h₃ := Finset.card_union_le
    ((X ∪ closedMissing G u) ∪ closedMissing G v) (closedMissing G w)
  have hu := h.missing u
  have hv := h.missing v
  have hw := h.missing w
  omega

theorem minority_card_lower (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hone : ∃ u : V, p u = true) :
    Fintype.card V ≤ (parityClass p true).card + 3 * (h.D + h.M) := by
  have hb := majority_card_upper G f p h
    (majority_class_large G f p h hregion hminority) hone
  have hp := parity_card_partition p
  omega

theorem minority_card_gt_three_D (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hone : ∃ u : V, p u = true) :
    3 * h.D < (parityClass p true).card := by
  have hb := minority_card_lower G f p h hregion hminority hone
  omega

end DLP.S10ParityBounds
