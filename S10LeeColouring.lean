/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
-/
module

public import S10MajorityQuotient
public import S10LargeClasses

@[expose] public section

/-!
# S10: constructing the actual Lee colouring

The three majority labels are actual twin-class fibres. An equivalence with
`Fin 3` numbers them by the three nonzero colours; the minority receives zero.
The triangle completion rule is derived from the actual edge sign rule.
-/

noncomputable section

namespace DLP.S10LeeColouring

open Finset DLP.S10MixedCore DLP.S10ParityBounds DLP.S10MajorityStructure
open DLP.S10MajorityQuotient DLP.S10FractionalCover DLP.Structural DLP.S2GraphBridge

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (f : V → V → Bool) (p : V → Bool)

/-- Zero is the minority; successor colours enumerate the actual majority labels. -/
def colourOfLabels (e : MajorityLabel G f p ≃ Fin 3) (v : V) : Fin 4 :=
  if hp : p v = false then (e (labelOf G f p ⟨v, hp⟩)).succ else 0

omit [DecidableEq V] in
theorem colour_of_majority (e : MajorityLabel G f p ≃ Fin 3) (v : V) (hp : p v = false) :
    colourOfLabels G f p e v = (e (labelOf G f p ⟨v, hp⟩)).succ := by
  simp [colourOfLabels, hp]

omit [DecidableEq V] in
theorem colour_zero_iff (e : MajorityLabel G f p ≃ Fin 3) (v : V) :
    colourOfLabels G f p e v = 0 ↔ p v = true := by
  cases hp : p v <;> simp [colourOfLabels, hp]

omit [DecidableEq V] in
theorem colour_ne_zero_iff (e : MajorityLabel G f p ≃ Fin 3) (v : V) :
    colourOfLabels G f p e v ≠ 0 ↔ p v = false := by
  simp only [ne_eq, colour_zero_iff]
  cases p v <;> decide

omit [DecidableEq V] in
theorem colour_succ_iff_mem_label (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (i : Fin 3) (v : V) :
    colourOfLabels G f p e v = i.succ ↔ v ∈ (e.symm i).val := by
  cases hp : p v with
  | true =>
      have hzero := (colour_zero_iff G f p e v).mpr hp
      have hnot : v ∉ (e.symm i).val := by
        intro hv
        have hf := label_member_parity G f p (e.symm i) v hv
        rw [hp] at hf
        contradiction
      simp [hzero, hnot, Ne.symm (Fin.succ_ne_zero i)]
  | false =>
      rw [colour_of_majority G f p e v hp, Fin.succ_inj,
        mem_label_iff G f p h hregion ⟨v, hp⟩ (e.symm i)]
      constructor
      · intro he
        apply e.injective
        simpa using he.symm
      · intro he
        simpa using congrArg e he.symm

omit [DecidableEq V] in
theorem colour_fiber_zero (e : MajorityLabel G f p ≃ Fin 3) :
    (Finset.univ.filter fun v => colourOfLabels G f p e v = 0) = parityClass p true := by
  ext v
  simp [colour_zero_iff, parityClass]

omit [DecidableEq V] in
theorem colour_fiber_succ (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V) (i : Fin 3) :
    (Finset.univ.filter fun v => colourOfLabels G f p e v = i.succ) = (e.symm i).val := by
  ext v
  simp [colour_succ_iff_mem_label G f p e h hregion i v]

omit [DecidableEq V] in
theorem colour_card_zero (e : MajorityLabel G f p ≃ Fin 3) :
    Fintype.card (ColourClass (colourOfLabels G f p e) 0) = (parityClass p true).card := by
  change Fintype.card {v : V // colourOfLabels G f p e v = 0} = _
  rw [Fintype.card_subtype, colour_fiber_zero]

omit [DecidableEq V] in
theorem colour_card_succ (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V) (i : Fin 3) :
    Fintype.card (ColourClass (colourOfLabels G f p e) i.succ) = (e.symm i).val.card := by
  change Fintype.card {v : V // colourOfLabels G f p e v = i.succ} = _
  rw [Fintype.card_subtype, colour_fiber_succ G f p e h hregion i]

omit [DecidableEq V] in
theorem majority_colours_eq_iff_twin (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (u v : V) (hpu : p u = false) (hpv : p v = false) :
    colourOfLabels G f p e u = colourOfLabels G f p e v ↔ Twin G f p u v := by
  rw [colour_of_majority G f p e u hpu, colour_of_majority G f p e v hpv,
    Fin.succ_inj, e.injective.eq_iff]
  exact labelOf_eq_iff_twin G f p h hregion ⟨u, hpu⟩ ⟨v, hpv⟩

/-- Binary parity and signs of the standard four-colour Lee pattern. -/
def colourParity (i : Fin 4) : Bool := decide (i = 0)

def colourSign (i j : Fin 4) : Bool := decide (i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j)

omit [DecidableEq V] in
theorem parity_eq_colourParity (e : MajorityLabel G f p ≃ Fin 3) (v : V) :
    p v = colourParity (colourOfLabels G f p e v) := by
  cases hp : p v with
  | false =>
      have hn := (colour_ne_zero_iff G f p e v).mpr hp
      simp [colourParity, hn]
  | true =>
      have hz := (colour_zero_iff G f p e v).mpr hp
      simp [colourParity, hz]

/-- The finite Lee completion table, checked by the kernel on 64 colour triples. -/
theorem colour_bit_completion : ∀ i j k : Fin 4,
    triangleBit (colourSign i j) (colourSign i k) (colourSign j k)
      (colourParity i) (colourParity j) (colourParity k) = decide (k = leeCompletion i j) := by
  decide

theorem actual_edge_sign_rule (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p)
    (u v : V) (huv : G.Adj u v) :
    f u v = colourSign (colourOfLabels G f p e u) (colourOfLabels G f p e v) := by
  by_cases hpu : p u = true
  · have hsign := hNormal u v huv (Or.inl hpu)
    have hc := (colour_zero_iff G f p e u).mpr hpu
    simp [hsign, hc, colourSign]
  by_cases hpv : p v = true
  · have hsign := hNormal u v huv (Or.inr hpv)
    have hc := (colour_zero_iff G f p e v).mpr hpv
    simp [hsign, hc, colourSign]
  have hpu0 : p u = false := by simpa using hpu
  have hpv0 : p v = false := by simpa using hpv
  have hcu := (colour_ne_zero_iff G f p e u).mpr hpu0
  have hcv := (colour_ne_zero_iff G f p e v).mpr hpv0
  have hs := majority_edge_positive_iff_twin G f p h hregion hminority hlarge hNormal
    u v huv hpu0 hpv0
  have hc := majority_colours_eq_iff_twin G f p e h hregion u v hpu0 hpv0
  cases hf : f u v with
  | false =>
      have heq := hc.mpr (hs.mp hf)
      simp [colourSign, heq]
  | true =>
      have hne : colourOfLabels G f p e u ≠ colourOfLabels G f p e v := by
        intro heq
        have hfalse := hs.mpr (hc.mp heq)
        rw [hf] at hfalse
        contradiction
      simp [colourSign, hcu, hcv, hne]

/-- The exact Lee support is obtained on each actual graph triangle. -/
theorem actual_triangle_completion (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    badBit f p u v w = true ↔ colourOfLabels G f p e w =
      leeCompletion (colourOfLabels G f p e u) (colourOfLabels G f p e v) := by
  unfold badBit
  rw [actual_edge_sign_rule G f p e h hregion hminority hlarge hNormal u v huv,
    actual_edge_sign_rule G f p e h hregion hminority hlarge hNormal u w huw,
    actual_edge_sign_rule G f p e h hregion hminority hlarge hNormal v w hvw,
    parity_eq_colourParity G f p e u, parity_eq_colourParity G f p e v,
    parity_eq_colourParity G f p e w, colour_bit_completion]
  simp

/-- The completion-count field is inherited from actual bad neighbours via
the proved triangle rule. There is no assumption about the colour degrees. -/
def weakLeeDataOfLabels (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p) :
    DLP.S10LargeClasses.WeakLeeData G (colourOfLabels G f p e) where
  D := h.D
  M := h.M
  missing := h.missing
  completion := by
    classical
    intro i j u v huv
    let S := Finset.univ.filter fun w : ColourClass (colourOfLabels G f p e) (leeCompletion i j) =>
      G.Adj u.val w.val ∧ G.Adj v.val w.val
    have hsub : S.image Subtype.val ⊆ badNeighbors G f p u.val v.val := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hw' : G.Adj u.val w.val ∧ G.Adj v.val w.val := (Finset.mem_filter.mp hw).2
      apply (mem_badNeighbors G f p u.val v.val w.val).mpr
      refine ⟨hw'.1, hw'.2, ?_⟩
      apply (actual_triangle_completion G f p e h hregion hminority hlarge hNormal
        u.val v.val w.val huv hw'.1 hw'.2).mpr
      simpa only [u.property, v.property] using w.property
    have hcard : (S.image Subtype.val).card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    change S.card ≤ h.M
    rw [← hcard]
    exact (Finset.card_le_card hsub).trans (h.bad u.val v.val huv)

theorem colour_class_upper (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hsmall : (parityClass p true).card ≤ h.M + 2 * h.D)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p) (i : Fin 4) :
    Fintype.card (ColourClass (colourOfLabels G f p e) i) ≤ h.M + 2 * h.D := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [colour_card_zero]
    exact hsmall
  · rw [colour_card_succ G f p e h hregion j]
    obtain ⟨u, hu, hq⟩ := (e.symm j).property
    rw [hq]
    exact majority_twinClass_card_le G f p h hregion hminority hlarge hNormal u hu

theorem colour_class_pair_lower (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hNormal : MinorityNormalized G f p)
    (i j : Fin 4) (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j) :
    Fintype.card V ≤ Fintype.card (ColourClass (colourOfLabels G f p e) i) +
      Fintype.card (ColourClass (colourOfLabels G f p e) j) + 2 * h.M + 3 * h.D := by
  have hsucc : ∀ i : Fin 4, i ≠ 0 → ∃ k : Fin 3, k.succ = i := by decide
  obtain ⟨a, ha⟩ := hsucc i hi0
  obtain ⟨b, hb⟩ := hsucc j hj0
  obtain ⟨u, hu, hqu⟩ := (e.symm a).property
  obtain ⟨v, hv, hqv⟩ := (e.symm b).property
  have hnt : ¬Twin G f p u v := by
    intro ht
    have hclass := twinClass_eq_of_twin G f p h hregion ht
    have hlabels : e.symm a = e.symm b := Subtype.ext (hqu.trans (hclass.trans hqv.symm))
    have hab : a = b := by simpa using congrArg e hlabels
    exact hij (ha.symm.trans ((congrArg Fin.succ hab).trans hb))
  rw [← ha, ← hb, colour_card_succ G f p e h hregion a,
    colour_card_succ G f p e h hregion b, hqu, hqv]
  exact distinct_majority_class_pair_lower G f p h hregion hNormal u v hu hv hnt

/-- All four colour classes are proved large from the structural bounds and
the actual coupling theorem, retaining the original numerical budgets. -/
def leeDataOfLabels (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hsmall : (parityClass p true).card ≤ h.M + 2 * h.D)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p) : LeeData G (colourOfLabels G f p e) := by
  have hone : ∃ u, p u = true := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (parityClass p true).card by omega)
    exact ⟨u, (mem_parityClass p true u).mp hu⟩
  have hzero : 3 * h.D < Fintype.card (ColourClass (colourOfLabels G f p e) 0) := by
    rw [colour_card_zero]
    exact minority_card_gt_three_D G f p h hregion hminority hone
  have hdense : 12 * h.D < Fintype.card V := by
    obtain ⟨u, hpu⟩ := hone
    obtain ⟨v, hv⟩ := label_nonempty G f p (e.symm 0)
    have hpv := label_member_parity G f p (e.symm 0) v hv
    exact DLP.S10GraphRows.twelve_D_lt_order G f p h hregion u v (by rw [hpu, hpv]; decide)
  exact DLP.S10LargeClasses.leeData_of_structural_bounds G (colourOfLabels G f p e)
    (weakLeeDataOfLabels G f p e h hregion hminority hlarge hNormal)
    hzero (colour_class_upper G f p e h hregion hminority hsmall hlarge hNormal)
    (colour_class_pair_lower G f p e h hregion hNormal) hregion hdense

@[simp] theorem leeDataOfLabels_D (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hsmall : (parityClass p true).card ≤ h.M + 2 * h.D)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p) :
    (leeDataOfLabels G f p e h hregion hminority hsmall hlarge hNormal).D = h.D := by
  rfl

@[simp] theorem leeDataOfLabels_M (e : MajorityLabel G f p ≃ Fin 3)
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hsmall : (parityClass p true).card ≤ h.M + 2 * h.D)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p) :
    (leeDataOfLabels G f p e h hregion hminority hsmall hlarge hNormal).M = h.M := by
  rfl

/-- The normalized actual host produces a four-colour Lee representation and
the full large-class data, with its original missing and bad-degree budgets. -/
theorem exists_lee_colouring
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hsmall : (parityClass p true).card ≤ h.M + 2 * h.D)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p) :
    ∃ colour : V → Fin 4, ∃ L : LeeData G colour,
      L.D = h.D ∧ L.M = h.M ∧ (∀ v, colour v = 0 ↔ p v = true) ∧
      ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        (badBit f p u v w = true ↔ colour w = leeCompletion (colour u) (colour v)) := by
  let e : MajorityLabel G f p ≃ Fin 3 := Fintype.equivFinOfCardEq
    (majorityLabel_card_eq_three G f p h hregion hminority hsmall hlarge hNormal)
  refine ⟨colourOfLabels G f p e,
    leeDataOfLabels G f p e h hregion hminority hsmall hlarge hNormal,
    leeDataOfLabels_D G f p e h hregion hminority hsmall hlarge hNormal,
    leeDataOfLabels_M G f p e h hregion hminority hsmall hlarge hNormal,
    colour_zero_iff G f p e, ?_⟩
  exact actual_triangle_completion G f p e h hregion hminority hlarge hNormal

end DLP.S10LeeColouring
