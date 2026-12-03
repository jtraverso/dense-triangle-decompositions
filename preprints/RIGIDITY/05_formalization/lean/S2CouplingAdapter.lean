module

public import S2EqualityLocal
public import S2Coupling
public import Mathlib.Data.Rat.BigOperators

/-!
# Rational certificates for real-valued uniform couplings

The combinatorial construction can work over the rationals.  This file
transports its certificate to the real-valued averaging interface, without
changing the relation on which the coupling is strictly positive.
-/

@[expose] public section

namespace DLP.Structural

open scoped BigOperators

noncomputable def FullSupportUniformCoupling.ofRational
    {U V : Type*} [Fintype U] [Fintype V] {R : U → V → Prop}
    (w : U → V → ℚ)
    (hnonneg : ∀ u v, 0 ≤ w u v)
    (hpositive : ∀ u v, 0 < w u v ↔ R u v)
    (hleft : ∀ u, ∑ v, w u v = (Fintype.card U : ℚ)⁻¹)
    (hright : ∀ v, ∑ u, w u v = (Fintype.card V : ℚ)⁻¹) :
    FullSupportUniformCoupling R where
  weight u v := (w u v : ℝ)
  nonneg u v := Rat.cast_nonneg.mpr (hnonneg u v)
  positive u v huv := Rat.cast_pos.mpr ((hpositive u v).mpr huv)
  zero_off u v huv := by
    have hz : w u v = 0 := le_antisymm
      (le_of_not_gt fun hp => huv ((hpositive u v).mp hp)) (hnonneg u v)
    simp [hz]
  left_marginal u := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hleft u)
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h
  right_marginal v := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hright v)
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h

/-- A rational witness supplies the exact real coupling required by local rigidity. -/
theorem fullSupportUniformCoupling_of_rational_certificate
    {U V : Type*} [Fintype U] [Fintype V] {R : U → V → Prop}
    (h : ∃ w : U → V → ℚ,
      (∀ u v, 0 ≤ w u v) ∧
      (∀ u v, 0 < w u v ↔ R u v) ∧
      (∀ u, ∑ v, w u v = (Fintype.card U : ℚ)⁻¹) ∧
      (∀ v, ∑ u, w u v = (Fintype.card V : ℚ)⁻¹)) :
    Nonempty (FullSupportUniformCoupling R) := by
  obtain ⟨w, hn, hp, hl, hr⟩ := h
  exact ⟨FullSupportUniformCoupling.ofRational w hn hp hl hr⟩

/-- The graph missing-degree condition constructs the coupling used by S2. -/
theorem fullSupportUniformCoupling_of_missing_bound
    {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → Prop) [DecidableRel R] (D : ℕ)
    (hU : 2 * D < Fintype.card U) (hV : 2 * D < Fintype.card V)
    (hrow : ∀ u, (Finset.univ.filter fun v => ¬R u v).card ≤ D)
    (hcol : ∀ v, (Finset.univ.filter fun u => ¬R u v).card ≤ D) :
    Nonempty (FullSupportUniformCoupling R) :=
  fullSupportUniformCoupling_of_rational_certificate
    (DLP.S2Coupling.exists_coupling_of_missing_bound R D hU hV hrow hcol)

/-- Two left vertices have a common partner whenever each misses at most `D`
right vertices and the right side has more than `2 * D` vertices. -/
theorem common_partner_of_missing_bound
    {U V : Type*} [Fintype V]
    (R : U → V → Prop) [DecidableRel R] (D : ℕ)
    (hV : 2 * D < Fintype.card V)
    (hrow : ∀ u, (Finset.univ.filter fun v => ¬R u v).card ≤ D) :
    ∀ u u', ∃ v, R u v ∧ R u' v := by
  classical
  intro u u'
  let s := Finset.univ.filter fun v => ¬R u v
  let t := Finset.univ.filter fun v => ¬R u' v
  have hcard : (s ∪ t).card ≤ 2 * D := by
    have hs : s.card ≤ D := hrow u
    have ht : t.card ≤ D := hrow u'
    have hu := Finset.card_union_le s t
    omega
  have hlt : (s ∪ t).card < (Finset.univ : Finset V).card := by
    simpa only [Finset.card_univ] using lt_of_le_of_lt hcard hV
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨v, by simpa [s, t] using hv⟩

/-- Equality in the mean inequality is pointwise under the original finite
missing-degree hypotheses; both coupling and common partners are constructed. -/
theorem pointwise_of_mean_eq_of_missing_bound
    {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → Prop) [DecidableRel R] (D : ℕ)
    (hU : 2 * D < Fintype.card U) (hV : 2 * D < Fintype.card V)
    (hrow : ∀ u, (Finset.univ.filter fun v => ¬R u v).card ≤ D)
    (hcol : ∀ v, (Finset.univ.filter fun u => ¬R u v).card ≤ D)
    (A : U → ℝ) (B : V → ℝ) (C : ℝ)
    (hbound : ∀ u v, R u v → C ≤ A u + B v)
    (heq : finiteMean A + finiteMean B = C) :
    ∀ u, A u = finiteMean A := by
  have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨q⟩ := fullSupportUniformCoupling_of_missing_bound R D hU hV hrow hcol
  exact q.left_pointwise_of_mean_eq A B C hbound heq
    (common_partner_of_missing_bound R D hV hrow)

end DLP.Structural
