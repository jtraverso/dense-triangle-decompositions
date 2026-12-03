module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The number of positive classes in the majority branch

If the zero class and each positive class have mass below one third, and
every pair of positive classes leaves mass below one third outside the
pair, then there are exactly three positive classes.  The upper bound uses
only two disjoint pairs, avoiding an unnecessary average over all pairs.
-/

@[expose] public section

namespace DLP.S10MajorityWeights

open scoped BigOperators

noncomputable def pairOutside {B : Type*} [Fintype B]
    (w : B → ℚ) (i j : B) : ℚ := by
  classical
  exact ∑ x, if x = i ∨ x = j then 0 else w x

/-- The final weighted counting step in the one-zero-class branch. -/
theorem card_eq_three {B : Type*} [Fintype B]
    (w : B → ℚ) (a : ℚ)
    (hw : ∀ b, 0 ≤ w b)
    (hmass : a + ∑ b, w b = 1)
    (ha : a < 1 / 3)
    (hsingle : ∀ b, w b < 1 / 3)
    (hpair : ∀ i j, i ≠ j → pairOutside w i j < 1 / 3) :
    Fintype.card B = 3 := by
  classical
  have hpositive : 0 < Fintype.card B := by
    by_contra hn
    have hz : Fintype.card B = 0 := by omega
    have : IsEmpty B := Fintype.card_eq_zero_iff.mp hz
    have heq : a = 1 := by simpa using hmass
    linarith
  have : Nonempty B := Fintype.card_pos_iff.mp hpositive
  have htotal : (2 : ℚ) / 3 < ∑ b, w b := by linarith
  have hsumlt : (∑ b, w b) < (Fintype.card B : ℚ) / 3 := by
    calc
      (∑ b, w b) < ∑ _b : B, (1 : ℚ) / 3 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hsingle b
      _ = (Fintype.card B : ℚ) / 3 := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hlower : 3 ≤ Fintype.card B := by
    by_contra hn
    have hcard : (Fintype.card B : ℚ) ≤ 2 := by
      exact_mod_cast (show Fintype.card B ≤ 2 by omega)
    linarith
  have hupper : Fintype.card B ≤ 3 := by
    by_contra hn
    have hfour : 3 < (Finset.univ : Finset B).card := by
      simpa only [Finset.card_univ] using (show 3 < Fintype.card B by omega)
    obtain ⟨i, j, k, l, _, _, _, _, hij, hik, hil, hjk, hjl, hkl⟩ :=
      Finset.three_lt_card_iff.mp hfour
    have hpoint (x : B) : w x ≤
        (if x = i ∨ x = j then 0 else w x) +
        (if x = k ∨ x = l then 0 else w x) := by
      by_cases hleft : x = i ∨ x = j
      · rcases hleft with rfl | rfl
        · simp [hik, hil]
        · simp [hjk, hjl]
      · by_cases hright : x = k ∨ x = l
        · simp [hleft, hright]
        · simp [hleft, hright, hw x]
    have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset B)) => hpoint x)
    simp only [Finset.sum_add_distrib] at hsum
    change (∑ x, w x) ≤ pairOutside w i j + pairOutside w k l at hsum
    linarith [hpair i j hij, hpair k l hkl]
  omega

end DLP.S10MajorityWeights
