module

public import S10MajorityStructure
public import S10MajorityWeights
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Three actual majority classes

Labels are the actual finite twin classes represented by parity-zero
vertices. Their weights are derived from cardinalities of these classes.
-/

noncomputable section

namespace DLP.S10MajorityQuotient

open scoped BigOperators
open DLP.S10MixedCore DLP.S10Twins DLP.S10ParityBounds DLP.S10MajorityStructure

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (f : V → V → Bool) (p : V → Bool)

abbrev MajorityVertex := {v : V // p v = false}

abbrev MajorityLabel := {C : Finset V // ∃ u : V, p u = false ∧ C = twinClass G f p u}

noncomputable instance : Fintype (MajorityLabel G f p) := by
  classical
  unfold MajorityLabel
  exact Fintype.ofFinite _

noncomputable instance : DecidableEq (MajorityLabel G f p) := Classical.decEq _

def labelOf (v : MajorityVertex p) : MajorityLabel G f p :=
  ⟨twinClass G f p v.val, v.val, v.property, rfl⟩

omit [DecidableEq V] in
theorem label_member_parity (q : MajorityLabel G f p) (v : V) (hv : v ∈ q.val) :
    p v = false := by
  obtain ⟨u, hu, hq⟩ := q.property
  rw [hq] at hv
  exact (twinClass_parity G f p u v hv).trans hu

omit [DecidableEq V] in
theorem label_nonempty (q : MajorityLabel G f p) : q.val.Nonempty := by
  obtain ⟨u, _, hq⟩ := q.property
  rw [hq]
  exact ⟨u, self_mem_twinClass G f p u⟩

omit [DecidableEq V] in
theorem labelOf_eq_iff_twin (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (u v : MajorityVertex p) :
    labelOf G f p u = labelOf G f p v ↔ Twin G f p u.val v.val := by
  constructor
  · intro heq
    have hv := self_mem_twinClass G f p v.val
    have heq' : twinClass G f p u.val = twinClass G f p v.val := congrArg Subtype.val heq
    rw [← heq'] at hv
    exact (mem_twinClass G f p u.val v.val).mp hv
  · intro ht
    apply Subtype.ext
    exact twinClass_eq_of_twin G f p h hregion ht

omit [DecidableEq V] in
theorem mem_label_iff (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (v : MajorityVertex p) (q : MajorityLabel G f p) :
    v.val ∈ q.val ↔ q = labelOf G f p v := by
  obtain ⟨u, hu, hq⟩ := q.property
  have hq' : q = labelOf G f p ⟨u, hu⟩ := Subtype.ext hq
  rw [hq', show (labelOf G f p ⟨u, hu⟩).val = twinClass G f p u from rfl]
  exact (mem_twinClass G f p u v.val).trans
    (labelOf_eq_iff_twin G f p h hregion ⟨u, hu⟩ v).symm

omit [DecidableEq V] in
theorem labelOf_surjective : Function.Surjective (labelOf G f p) := by
  intro q
  obtain ⟨u, hu, hq⟩ := q.property
  exact ⟨⟨u, hu⟩, Subtype.ext hq.symm⟩

theorem label_card_eq_sum (q : MajorityLabel G f p) :
    (q.val.card : ℚ) = ∑ v : MajorityVertex p, if v.val ∈ q.val then 1 else 0 := by
  classical
  have he : {v : MajorityVertex p // v.val ∈ q.val} ≃ {v : V // v ∈ q.val} :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      invFun := fun v => ⟨⟨v.val, label_member_parity G f p q v.val v.property⟩, v.property⟩
      left_inv := fun v => by cases v; rfl
      right_inv := fun v => by cases v; rfl }
  have hc := Fintype.card_congr he
  rw [Finset.sum_boole]
  have hf : (Finset.univ.filter fun v : MajorityVertex p => v.val ∈ q.val).card = q.val.card := by
    simpa [Fintype.card_subtype] using hc
  exact_mod_cast hf.symm

theorem label_sum_identity (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (a : MajorityLabel G f p → ℚ) :
    (∑ q, a q * (q.val.card : ℚ)) = ∑ v : MajorityVertex p, a (labelOf G f p v) := by
  classical
  simp_rw [label_card_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp only [mem_label_iff G f p h hregion v]
  simp [mul_ite]

theorem sum_label_card (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V) :
    (∑ q : MajorityLabel G f p, (q.val.card : ℚ)) = (parityClass p false).card := by
  have hs := label_sum_identity G f p h hregion (fun _ => 1)
  simpa [parityClass, Fintype.card_subtype] using hs

theorem outside_label_card (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (i j : MajorityLabel G f p) :
    (∑ q : MajorityLabel G f p, if q = i ∨ q = j then (0 : ℚ) else q.val.card) =
      (parityClass p false \ (i.val ∪ j.val)).card := by
  classical
  have hs := label_sum_identity G f p h hregion (fun q => if q = i ∨ q = j then 0 else 1)
  simp only [ite_mul, zero_mul, one_mul] at hs
  rw [hs]
  have he : {v : MajorityVertex p // ¬ (labelOf G f p v = i ∨ labelOf G f p v = j)} ≃
      {v : V // v ∈ parityClass p false \ (i.val ∪ j.val)} :=
    { toFun := fun v => ⟨v.val.val, by
        have hi := mem_label_iff G f p h hregion v.val i
        have hj := mem_label_iff G f p h hregion v.val j
        simp only [Finset.mem_sdiff, mem_parityClass, Finset.mem_union]
        exact ⟨v.val.property, by simpa only [hi, hj, eq_comm] using v.property⟩⟩
      invFun := fun v =>
        ⟨⟨v.val, (Finset.mem_sdiff.mp v.property).1 |> (mem_parityClass p false v.val).mp⟩, by
          have hi := mem_label_iff G f p h hregion
            ⟨v.val, (mem_parityClass p false v.val).mp (Finset.mem_sdiff.mp v.property).1⟩ i
          have hj := mem_label_iff G f p h hregion
            ⟨v.val, (mem_parityClass p false v.val).mp (Finset.mem_sdiff.mp v.property).1⟩ j
          simpa only [Finset.mem_union, hi, hj, eq_comm] using (Finset.mem_sdiff.mp v.property).2⟩
      left_inv := fun v => by cases v; rfl
      right_inv := fun v => by cases v; rfl }
  have hc := Fintype.card_congr he
  have hsum : (∑ v : MajorityVertex p, if labelOf G f p v = i ∨ labelOf G f p v = j
      then (0 : ℚ) else 1) =
      ((Finset.univ.filter fun v : MajorityVertex p =>
        ¬ (labelOf G f p v = i ∨ labelOf G f p v = j)).card : ℚ) := by
    simpa only [ite_not] using
      (Finset.sum_boole (R := ℚ)
        (fun v : MajorityVertex p => ¬ (labelOf G f p v = i ∨ labelOf G f p v = j)) Finset.univ)
  rw [hsum]
  have hc' : (Finset.univ.filter fun v : MajorityVertex p =>
      ¬ (labelOf G f p v = i ∨ labelOf G f p v = j)).card =
      (parityClass p false \ (i.val ∪ j.val)).card := by
    rw [Fintype.card_coe] at hc
    simpa only [Fintype.card_subtype] using hc
  exact_mod_cast hc'

def classWeight (q : MajorityLabel G f p) : ℚ := (q.val.card : ℚ) / Fintype.card V

theorem sum_classWeight (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V) :
    (∑ q, classWeight G f p q) = (parityClass p false).card / (Fintype.card V : ℚ) := by
  unfold classWeight
  rw [← Finset.sum_div, sum_label_card G f p h hregion]

theorem pairOutside_classWeight (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (i j : MajorityLabel G f p) :
    DLP.S10MajorityWeights.pairOutside (classWeight G f p) i j =
      (parityClass p false \ (i.val ∪ j.val)).card / (Fintype.card V : ℚ) := by
  classical
  have hs := congrArg (fun z : ℚ => z / (Fintype.card V : ℚ))
    (outside_label_card G f p h hregion i j)
  simp only [Finset.sum_div, ite_div, zero_div] at hs
  simpa only [DLP.S10MajorityWeights.pairOutside, classWeight] using hs

omit [DecidableEq V] in
theorem card_weight_lt_third (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (k : ℕ) (hk : k ≤ h.M + 2 * h.D) :
    (k : ℚ) / Fintype.card V < (1 : ℚ) / 3 := by
  have hn : 0 < (Fintype.card V : ℚ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have ht : 3 * (k : ℚ) < (Fintype.card V : ℚ) := by
    exact_mod_cast (show 3 * k < Fintype.card V by omega)
  apply (div_lt_iff₀ hn).mpr
  linarith

/-- The actual majority has exactly three twin classes. All weight and pair
complement inputs come from cardinalities of real graph classes. -/
theorem majorityLabel_card_eq_three (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (parityClass p true).card ≤ (parityClass p false).card)
    (hsmall : (parityClass p true).card ≤ h.M + 2 * h.D)
    (hlarge : 2 * h.D < (parityClass p true).card)
    (hNormal : MinorityNormalized G f p) :
    Fintype.card (MajorityLabel G f p) = 3 := by
  classical
  have hn : (Fintype.card V : ℚ) ≠ 0 := by
    exact_mod_cast (show Fintype.card V ≠ 0 by omega)
  apply DLP.S10MajorityWeights.card_eq_three (classWeight G f p)
    ((parityClass p true).card / (Fintype.card V : ℚ))
  · intro q
    unfold classWeight
    positivity
  · rw [sum_classWeight G f p h hregion, ← add_div, ← Nat.cast_add,
      parity_card_partition p, div_self hn]
  · exact card_weight_lt_third G f p h hregion _ hsmall
  · intro q
    obtain ⟨u, hu, hq⟩ := q.property
    have hb := majority_twinClass_card_le G f p h hregion hminority hlarge hNormal u hu
    have hb' : q.val.card ≤ h.M + 2 * h.D := by simpa only [hq] using hb
    exact card_weight_lt_third G f p h hregion _ hb'
  · intro i j hij
    rw [pairOutside_classWeight G f p h hregion]
    obtain ⟨u, hu, hi⟩ := i.property
    obtain ⟨v, hv, hj⟩ := j.property
    have hnt : ¬ Twin G f p u v := by
      intro ht
      apply hij
      apply Subtype.ext
      rw [hi, hj]
      exact twinClass_eq_of_twin G f p h hregion ht
    have hb := majority_outside_pair_card_le G f p h hregion hNormal u v hu hv hnt
    have hb' : (parityClass p false \ (i.val ∪ j.val)).card ≤ h.M + 2 * h.D := by
      simpa only [hi, hj] using hb
    exact card_weight_lt_third G f p h hregion _ hb'

end DLP.S10MajorityQuotient
