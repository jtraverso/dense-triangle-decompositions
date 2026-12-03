/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
-/
module

public import Mathlib.Tactic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# S10: the fractional-cover certificate core

This file proves finite weighted duality for an explicitly supplied cover,
the pointwise certificates in the two three-row branches, and the exact
antibalanced-clique coefficient calculations. `S10MaximalClique` supplies the
geometric extraction from a negative triangle, and `S10Quotient` closes the
weighted ideal-quotient classification. The mixed-host bridge is separate.
-/

noncomputable section
open Finset

namespace DLP.S10FractionalCover

variable {R X : Type*} [Fintype R] [Fintype X]

/-- Weighted load of one row, over a finite column probability space. -/
def rowLoad (H : R → X → ℚ) (w : X → ℚ) (r : R) : ℚ :=
  ∑ x, w x * H r x

/-- Finite exchange of the row/column pairing. -/
theorem pairing_identity (H : R → X → ℚ) (w : X → ℚ) (coeff : R → ℚ) :
    (∑ r, coeff r * rowLoad H w r) =
      ∑ x, w x * ∑ r, coeff r * H r x := by
  classical
  simp only [rowLoad, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- A nonnegative fractional cover of total mass at most three forces any
common upper bound on its row loads to be at least one third. -/
theorem one_le_three_mul_of_cover
    (H : R → X → ℚ) (w : X → ℚ) (coeff : R → ℚ) (β : ℚ)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hcoeff : ∀ r, 0 ≤ coeff r) (hmass : ∑ r, coeff r ≤ 3)
    (hcover : ∀ x, 1 ≤ ∑ r, coeff r * H r x)
    (hload : ∀ r, rowLoad H w r ≤ β) :
    1 ≤ 3 * β := by
  classical
  have hpair : 1 ≤ (∑ r, coeff r) * β := by
    calc
      1 = ∑ x, w x * 1 := by simpa using hw_sum.symm
      _ ≤ ∑ x, w x * ∑ r, coeff r * H r x :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcover x) (hw x)
      _ = ∑ r, coeff r * rowLoad H w r := (pairing_identity H w coeff).symm
      _ ≤ ∑ r, coeff r * β :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hload r) (hcoeff r)
      _ = (∑ r, coeff r) * β := (Finset.sum_mul _ _ _).symm
  have hmass_nonneg : 0 ≤ ∑ r, coeff r := Finset.sum_nonneg fun r _ => hcoeff r
  have hβ : 0 ≤ β := by
    by_contra h
    have hprod : (∑ r, coeff r) * β ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hmass_nonneg (le_of_lt (lt_of_not_ge h))
    linarith
  exact hpair.trans (mul_le_mul_of_nonneg_right hmass hβ)

/-- An explicitly supplied cover yields a heavy row. This is a theorem over
arbitrary finite probability weights, rather than a bounded enumeration. -/
theorem exists_row_load_ge_third [Nonempty R]
    (H : R → X → ℚ) (w : X → ℚ) (coeff : R → ℚ)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hcoeff : ∀ r, 0 ≤ coeff r) (hmass : ∑ r, coeff r ≤ 3)
    (hcover : ∀ x, 1 ≤ ∑ r, coeff r * H r x) :
    ∃ r, (1 : ℚ) / 3 ≤ rowLoad H w r := by
  classical
  obtain ⟨r, _, hr⟩ :=
    Finset.exists_max_image Finset.univ (rowLoad H w) Finset.univ_nonempty
  have hb := one_le_three_mul_of_cover H w coeff (rowLoad H w r)
    hw hw_sum hcoeff hmass hcover (fun s => hr s (Finset.mem_univ s))
  exact ⟨r, by linarith⟩

/-- Zero-one rational value of a Boolean incidence. -/
def bit (b : Bool) : ℚ := if b then 1 else 0

theorem bit_nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]

/-- The algebraic triangle sign, with `true` meaning negative. -/
def signTriangle (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

/-- Half of the mod-four triangle sum in parity/sign coordinates. -/
def triangleBit (a b c p q r : Bool) : Bool :=
  Bool.xor (signTriangle a b c) (signTriangle p q r)

/-- A literal Boolean cover produces the corresponding rational inequality. -/
theorem three_bits_cover {a b c : Bool}
    (h : a = true ∨ b = true ∨ c = true) :
    1 ≤ bit a + bit b + bit c := by
  cases a <;> cases b <;> cases c <;> simp_all [bit]

/-- Local three-row identity for two balanced minority roots and a negative
triangle witness in the other parity class. This is the exact pointwise
identity used by S10 section 2.2. -/
theorem balanced_minority_three_rows
    (a b c d e f q : Bool)
    (hroot : signTriangle a b c = true)
    (hminority : q = true → signTriangle a d e = false) :
    triangleBit a d e true true q = true ∨
      triangleBit b d f true false q = true ∨
      triangleBit c e f true false q = true := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases q <;>
    simp_all [signTriangle, triangleBit]

/-- Local three-row identity for an induced positive-sign path on the
parity-zero side. Its parity-one column has all three root incidences positive.
This is the exact certificate in S10 section 2.3's induced-path branch. -/
theorem singleton_path_three_rows
    (a b c d e f q : Bool)
    (hroot : signTriangle a b c = true)
    (hpositive : a = false ∨ b = false ∨ c = false)
    (hcolumn : q = true → d = false ∧ e = false ∧ f = false) :
    triangleBit a d e false false q = true ∨
      triangleBit b d f false false q = true ∨
      triangleBit c e f false false q = true := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases q <;>
    simp_all [signTriangle, triangleBit]

/-- A supplied three-row cover gives a heavy row for arbitrary probability
weights. The conclusion lists the three rows explicitly. -/
theorem three_rows_weighted
    (a b c : X → ℚ) (w : X → ℚ)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hcover : ∀ x, 1 ≤ a x + b x + c x) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * a x ∨
      (1 : ℚ) / 3 ≤ ∑ x, w x * b x ∨
      (1 : ℚ) / 3 ≤ ∑ x, w x * c x := by
  have hsum : 1 ≤ (∑ x, w x * a x) + (∑ x, w x * b x) +
      ∑ x, w x * c x := by
    calc
      1 = ∑ x, w x * 1 := by simpa using hw_sum.symm
      _ ≤ ∑ x, w x * (a x + b x + c x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcover x) (hw x)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib]
  by_contra h
  push Not at h
  linarith [h.1, h.2.1, h.2.2]

/-- Actual ideal bad-completion row in binary parity/sign coordinates. -/
def signedRow {V : Type*} (f : V → V → Bool) (p : V → Bool) (i j x : V) : ℚ :=
  bit (triangleBit (f i j) (f i x) (f j x) (p i) (p j) (p x))

/-- Weighted form of the balanced-minority witness branch. Only its
structural witness is assumed; the three-row covering inequality is proved. -/
theorem balanced_minority_witness_heavy
    (f : X → X → Bool) (p : X → Bool) (w : X → ℚ) (i j k : X)
    (hi : p i = true) (hj : p j = true) (hk : p k = false)
    (hroot : signTriangle (f i j) (f i k) (f j k) = true)
    (hminority : ∀ x, p x = true → signTriangle (f i j) (f i x) (f j x) = false)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * signedRow f p i j x ∨
      (1 : ℚ) / 3 ≤ ∑ x, w x * signedRow f p i k x ∨
      (1 : ℚ) / 3 ≤ ∑ x, w x * signedRow f p j k x := by
  apply three_rows_weighted (signedRow f p i j) (signedRow f p i k)
    (signedRow f p j k) w hw hw_sum
  intro x
  unfold signedRow
  rw [hi, hj, hk]
  exact three_bits_cover (balanced_minority_three_rows (f i j) (f i k) (f j k)
    (f i x) (f j x) (f k x) (p x) hroot (hminority x))

/-- Weighted form of the induced-positive-path branch. The normalized
parity-one columns have positive incidence to all three roots. -/
theorem singleton_path_witness_heavy
    (f : X → X → Bool) (p : X → Bool) (w : X → ℚ) (i j k : X)
    (hi : p i = false) (hj : p j = false) (hk : p k = false)
    (hroot : signTriangle (f i j) (f i k) (f j k) = true)
    (hpositive : f i j = false ∨ f i k = false ∨ f j k = false)
    (hcolumn : ∀ x, p x = true → f i x = false ∧ f j x = false ∧ f k x = false)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * signedRow f p i j x ∨
      (1 : ℚ) / 3 ≤ ∑ x, w x * signedRow f p i k x ∨
      (1 : ℚ) / 3 ≤ ∑ x, w x * signedRow f p j k x := by
  apply three_rows_weighted (signedRow f p i j) (signedRow f p i k)
    (signedRow f p j k) w hw hw_sum
  intro x
  unfold signedRow
  rw [hi, hj, hk]
  exact three_bits_cover (singleton_path_three_rows (f i j) (f i k) (f j k)
    (f i x) (f j x) (f k x) (p x) hroot hpositive (hcolumn x))

/-- The opposite-sign pair count of any nontrivial split is at least t-1.
Here u,v are the two nonempty part sizes, embedded in the rationals. -/
theorem opposite_split_lower (u v : ℚ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    u + v - 1 ≤ u * v := by
  have hp : 0 ≤ (u - 1) * (v - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Same-sign unordered pair count bound for an even total. -/
theorem same_split_even_lower (u v k : ℚ) (hsum : u + v = 2 * k) :
    k * (k - 1) ≤ (u * (u - 1) + v * (v - 1)) / 2 := by
  have hs := congrArg (fun x : ℚ => x ^ 2) hsum
  nlinarith [sq_nonneg (u - v)]

/-- The integer parity of an odd total gives the missing quarter-unit in the
same-sign count estimate; a purely real relaxation would be insufficient. -/
theorem same_split_odd_lower (u v k : ℤ) (hsum : u + v = 2 * k + 1) :
    2 * k * k ≤ u * (u - 1) + v * (v - 1) := by
  have hne : u ≠ v := by omega
  have hsq : 1 ≤ (u - v) ^ 2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have : u + 1 ≤ v := by omega
      nlinarith
    · have : v + 1 ≤ u := by omega
      nlinarith
  have hs := congrArg (fun x : ℤ => x ^ 2) hsum
  nlinarith

/-- The pointwise antibalanced certificate from the two split-count bounds.
`a` is the lower count in parity one and `mu` the lower count in parity zero.
The diagonal row is exactly the parity indicator. -/
theorem antibalanced_column_cover (count a μ : ℚ) (p : Bool)
    (hμ : 0 < μ)
    (hA : p = true → a ≤ count)
    (hB : p = false → μ ≤ count) :
    1 ≤ count / μ + max 0 (1 - a / μ) * bit p := by
  cases p
  · have hc : 1 ≤ count / μ := (le_div_iff₀ hμ).2 (by simpa using hB rfl)
    simpa [bit] using hc
  · have hc : a / μ ≤ count / μ := div_le_div_of_nonneg_right (hA rfl) hμ.le
    have hm : 1 - a / μ ≤ max 0 (1 - a / μ) := le_max_right _ _
    simp only [bit, ite_true, mul_one]
    linarith

/-- Exact mass of the t=3 certificate. -/
theorem antibalanced_mass_three :
    (3 : ℚ) / 1 + max 0 (1 - 2 / 1) = 3 := by norm_num

/-- Exact mass of the t=4 certificate. -/
theorem antibalanced_mass_four :
    (6 : ℚ) / 2 + max 0 (1 - 3 / 2) = 3 := by norm_num

/-- Exact mass for odd t=2k+1>=5, with mu=k^2 and t-1=2k. -/
theorem antibalanced_mass_odd (k : ℚ) (hk : 2 ≤ k) :
    k * (2 * k + 1) / (k * k) + max 0 (1 - (2 * k) / (k * k)) =
      3 - 1 / k := by
  have hkpos : 0 < k := by linarith
  have hden : 0 < k * k := mul_pos hkpos hkpos
  have hdiag : 0 ≤ 1 - (2 * k) / (k * k) := by
    apply sub_nonneg.mpr
    apply (div_le_one hden).2
    nlinarith
  rw [max_eq_right hdiag]
  field_simp
  ring

/-- Exact mass for even t=2k>=6, with mu=k(k-1) and t-1=2k-1. -/
theorem antibalanced_mass_even (k : ℚ) (hk : 3 ≤ k) :
    k * (2 * k - 1) / (k * (k - 1)) +
      max 0 (1 - (2 * k - 1) / (k * (k - 1))) = 3 - 1 / k := by
  have hkpos : 0 < k := by linarith
  have hkm : 0 < k - 1 := by linarith
  have hden : 0 < k * (k - 1) := mul_pos hkpos hkm
  have hdiag : 0 ≤ 1 - (2 * k - 1) / (k * (k - 1)) := by
    apply sub_nonneg.mpr
    apply (div_le_one hden).2
    have hp : 0 ≤ (k - 3) * k := mul_nonneg (by linarith) hkpos.le
    nlinarith
  rw [max_eq_right hdiag]
  field_simp
  ring

theorem antibalanced_mass_odd_lt_three (k : ℚ) (hk : 2 ≤ k) :
    k * (2 * k + 1) / (k * k) + max 0 (1 - (2 * k) / (k * k)) < 3 := by
  rw [antibalanced_mass_odd k hk]
  have hp : 0 < 1 / k := one_div_pos.mpr (by linarith)
  linarith

theorem antibalanced_mass_even_lt_three (k : ℚ) (hk : 3 ≤ k) :
    k * (2 * k - 1) / (k * (k - 1)) +
      max 0 (1 - (2 * k - 1) / (k * (k - 1))) < 3 := by
  rw [antibalanced_mass_even k hk]
  have hp : 0 < 1 / k := one_div_pos.mpr (by linarith)
  linarith

/-- The all-negative majority singleton branch has cover mass at most three
once there are at least four majority labels. -/
theorem singleton_majority_mass_le_three (l : ℚ) (hl : 4 ≤ l) :
    1 + l / (l - 2) ≤ 3 := by
  have hden : 0 < l - 2 := by linarith
  have hquot : l / (l - 2) ≤ 2 := (div_le_iff₀ hden).2 (by linarith)
  linarith

/-- Add the common diagonal/parity row to a supplied family of pair rows. -/
def withDiagonal (H : R → X → ℚ) (p : X → Bool) : Option R → X → ℚ
  | none => fun x => bit (p x)
  | some r => H r

/-- The explicit antibalanced coefficients: all pair rows have the same
weight, while the diagonal supplies any remaining minority coverage. -/
def antibalancedCoefficients (a μ : ℚ) : Option R → ℚ
  | none => max 0 (1 - a / μ)
  | some _ => 1 / μ

/-- The global antibalanced certificate follows from the two split counts.
The mass premise here is instantiated below by the exact parity formulas;
it is not a hypothesis about a row-load threshold. -/
theorem exists_heavy_of_antibalanced_counts
    (H : R → X → ℚ) (p : X → Bool) (w : X → ℚ) (a μ : ℚ)
    (hμ : 0 < μ)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hA : ∀ x, p x = true → a ≤ ∑ r, H r x)
    (hB : ∀ x, p x = false → μ ≤ ∑ r, H r x)
    (hmass : (Fintype.card R : ℚ) / μ + max 0 (1 - a / μ) ≤ 3) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ r, (1 : ℚ) / 3 ≤ rowLoad H w r := by
  classical
  have hcoeff : ∀ r : Option R, 0 ≤ antibalancedCoefficients a μ r := by
    intro r
    cases r with
    | none => exact le_max_left _ _
    | some r => exact (one_div_pos.mpr hμ).le
  have hmass' : (∑ r : Option R, antibalancedCoefficients a μ r) ≤ 3 := by
    simpa [antibalancedCoefficients, Fintype.sum_option, div_eq_mul_inv,
      mul_comm, add_comm] using hmass
  have hcover : ∀ x, 1 ≤ ∑ r : Option R,
      antibalancedCoefficients a μ r * withDiagonal H p r x := by
    intro x
    have h := antibalanced_column_cover (∑ r, H r x) a μ (p x) hμ (hA x) (hB x)
    simpa [antibalancedCoefficients, withDiagonal, Fintype.sum_option,
      div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_comm, add_comm] using h
  obtain ⟨r, hr⟩ := exists_row_load_ge_third (withDiagonal H p) w
    (antibalancedCoefficients a μ) hw hw_sum hcoeff hmass' hcover
  cases r with
  | none => exact Or.inl hr
  | some r => exact Or.inr ⟨r, hr⟩

/-- Any odd antibalanced clique size t=2k+1>=5 supplies a certificate of mass
strictly below three once its pair counts have been obtained. -/
theorem exists_heavy_antibalanced_odd
    (H : R → X → ℚ) (p : X → Bool) (w : X → ℚ) (k : ℕ)
    (hk : 2 ≤ k) (hcard : Fintype.card R = k * (2 * k + 1))
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hA : ∀ x, p x = true → 2 * (k : ℚ) ≤ ∑ r, H r x)
    (hB : ∀ x, p x = false → (k : ℚ) * k ≤ ∑ r, H r x) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ r, (1 : ℚ) / 3 ≤ rowLoad H w r := by
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
  apply exists_heavy_of_antibalanced_counts H p w (2 * k) ((k : ℚ) * k)
    (by positivity) hw hw_sum hA hB
  rw [hcard]
  push_cast
  exact (antibalanced_mass_odd_lt_three k hkq).le

/-- Any even antibalanced clique size t=2k>=6 supplies the analogous explicit
certificate, with mu=k(k-1). -/
theorem exists_heavy_antibalanced_even
    (H : R → X → ℚ) (p : X → Bool) (w : X → ℚ) (k : ℕ)
    (hk : 3 ≤ k) (hcard : Fintype.card R = k * (2 * k - 1))
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hA : ∀ x, p x = true → 2 * (k : ℚ) - 1 ≤ ∑ r, H r x)
    (hB : ∀ x, p x = false → (k : ℚ) * (k - 1) ≤ ∑ r, H r x) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ r, (1 : ℚ) / 3 ≤ rowLoad H w r := by
  have hkq : (3 : ℚ) ≤ k := by exact_mod_cast hk
  apply exists_heavy_of_antibalanced_counts H p w (2 * k - 1)
    ((k : ℚ) * (k - 1)) (mul_pos (by linarith) (by linarith)) hw hw_sum hA hB
  rw [hcard]
  have hsub : (1 : ℕ) ≤ 2 * k := by omega
  push_cast [Nat.cast_sub hsub]
  exact (antibalanced_mass_even_lt_three k hkq).le

/-- The minimal negative-triangle clique t=3 has three pair rows, mu=1 and
minority split lower count two. -/
theorem exists_heavy_antibalanced_three
    (H : R → X → ℚ) (p : X → Bool) (w : X → ℚ)
    (hcard : Fintype.card R = 3)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hA : ∀ x, p x = true → 2 ≤ ∑ r, H r x)
    (hB : ∀ x, p x = false → 1 ≤ ∑ r, H r x) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ r, (1 : ℚ) / 3 ≤ rowLoad H w r := by
  apply exists_heavy_of_antibalanced_counts H p w 2 1 (by norm_num)
    hw hw_sum hA hB
  norm_num [hcard]

/-- The four-root clique has six pair rows, mu=2 and minority lower count
three; its diagonal coefficient is zero. -/
theorem exists_heavy_antibalanced_four
    (H : R → X → ℚ) (p : X → Bool) (w : X → ℚ)
    (hcard : Fintype.card R = 6)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hA : ∀ x, p x = true → 3 ≤ ∑ r, H r x)
    (hB : ∀ x, p x = false → 2 ≤ ∑ r, H r x) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ r, (1 : ℚ) / 3 ≤ rowLoad H w r := by
  apply exists_heavy_of_antibalanced_counts H p w 3 2 (by norm_num)
    hw hw_sum hA hB
  norm_num [hcard]

section ConcreteSplitCounts

variable {K : Type*} [Fintype K]

def trueCount (s : K → Bool) : ℚ := ∑ i, bit (s i)

def falseCount (s : K → Bool) : ℚ := ∑ i, bit (!(s i))

theorem split_count_total (s : K → Bool) :
    trueCount s + falseCount s = Fintype.card K := by
  classical
  unfold trueCount falseCount
  rw [← Finset.sum_add_distrib]
  have h : ∀ i, bit (s i) + bit (!(s i)) = (1 : ℚ) := by
    intro i
    cases s i <;> norm_num [bit]
  simp_rw [h]
  simp

theorem opposite_ordered_pair_count (s : K → Bool) :
    (∑ i, ∑ j, bit (Bool.xor (s i) (s j))) =
      2 * trueCount s * falseCount s := by
  have h : ∀ i j, bit (Bool.xor (s i) (s j)) =
      bit (s i) * bit (!(s j)) + bit (!(s i)) * bit (s j) := by
    intro i j
    cases s i <;> cases s j <;> norm_num [bit]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold trueCount falseCount
  ring

theorem same_ordered_pair_count (s : K → Bool) :
    (∑ i, ∑ j, bit (!(Bool.xor (s i) (s j)))) =
      trueCount s ^ 2 + falseCount s ^ 2 := by
  have h : ∀ i j, bit (!(Bool.xor (s i) (s j))) =
      bit (s i) * bit (s j) + bit (!(s i)) * bit (!(s j)) := by
    intro i j
    cases s i <;> cases s j <;> norm_num [bit]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold trueCount falseCount
  ring

/-- Same-sign ordered pairs with distinct endpoints. The diagonal is removed
exactly, so no additive endpoint error is being hidden in the count. -/
def sameOffDiagonalCount [DecidableEq K] (s : K → Bool) : ℚ :=
  ∑ i, ∑ j, if i = j then 0 else bit (!(Bool.xor (s i) (s j)))

theorem same_off_diagonal_count [DecidableEq K] (s : K → Bool) :
    sameOffDiagonalCount s = trueCount s ^ 2 + falseCount s ^ 2 -
      Fintype.card K := by
  have h : ∀ i j, (if i = j then 0 else bit (!(Bool.xor (s i) (s j)))) =
      bit (!(Bool.xor (s i) (s j))) - (if i = j then (1 : ℚ) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst j
      cases s i <;> norm_num [bit]
    · simp [hij]
  unfold sameOffDiagonalCount
  simp_rw [h, Finset.sum_sub_distrib]
  rw [same_ordered_pair_count]
  simp

theorem split_counts_ge_one (s : K → Bool)
    (htrue : ∃ i, s i = true) (hfalse : ∃ i, s i = false) :
    1 ≤ trueCount s ∧ 1 ≤ falseCount s := by
  classical
  obtain ⟨i, hi⟩ := htrue
  obtain ⟨j, hj⟩ := hfalse
  constructor
  · calc
      1 = bit (s i) := by simp [hi, bit]
      _ ≤ ∑ k, bit (s k) :=
        Finset.single_le_sum (fun k _ => bit_nonneg (s k)) (Finset.mem_univ i)
  · calc
      1 = bit (!(s j)) := by simp [hj, bit]
      _ ≤ ∑ k, bit (!(s k)) :=
        Finset.single_le_sum (fun k _ => bit_nonneg (!(s k))) (Finset.mem_univ j)

/-- Concrete ordered-pair bound for every nonconstant root-sign column. -/
theorem opposite_ordered_pair_lower (s : K → Bool)
    (htrue : ∃ i, s i = true) (hfalse : ∃ i, s i = false) :
    2 * ((Fintype.card K : ℚ) - 1) ≤
      ∑ i, ∑ j, bit (Bool.xor (s i) (s j)) := by
  obtain ⟨ht, hf⟩ := split_counts_ge_one s htrue hfalse
  have h := opposite_split_lower (trueCount s) (falseCount s) ht hf
  rw [opposite_ordered_pair_count]
  have htotal := split_count_total s
  nlinarith

theorem same_off_diagonal_even_lower [DecidableEq K] (s : K → Bool) (k : ℕ)
    (hcard : Fintype.card K = 2 * k) :
    2 * (k : ℚ) * (k - 1) ≤ sameOffDiagonalCount s := by
  have hcardq : (Fintype.card K : ℚ) = 2 * k := by exact_mod_cast hcard
  have htotal := split_count_total s
  have h := same_split_even_lower (trueCount s) (falseCount s) k
    (by linarith)
  rw [same_off_diagonal_count]
  nlinarith

theorem same_off_diagonal_odd_lower [DecidableEq K] (s : K → Bool) (k : ℕ)
    (hcard : Fintype.card K = 2 * k + 1) :
    2 * (k : ℚ) * k ≤ sameOffDiagonalCount s := by
  let u : ℤ := ∑ i, if s i then 1 else 0
  let v : ℤ := ∑ i, if s i then 0 else 1
  have hu : (u : ℚ) = trueCount s := by
    dsimp [u, trueCount]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> norm_num [bit]
  have hv : (v : ℚ) = falseCount s := by
    dsimp [v, falseCount]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    cases s i <;> norm_num [bit]
  have hcardq : (Fintype.card K : ℚ) = 2 * k + 1 := by exact_mod_cast hcard
  have htotal := split_count_total s
  have hsumq : (u : ℚ) + v = 2 * k + 1 := by rw [hu, hv]; linarith
  have hsumz : u + v = 2 * (k : ℤ) + 1 := by exact_mod_cast hsumq
  have h := same_split_odd_lower u v k hsumz
  have hq : 2 * (k : ℚ) * k ≤
      (u : ℚ) * (u - 1) + (v : ℚ) * (v - 1) := by exact_mod_cast h
  rw [hu, hv] at hq
  rw [same_off_diagonal_count]
  nlinarith

/-- Ordered distinct root pairs. Both orientations are retained and their
coefficients will be halved; this avoids an arbitrary ordering of the roots. -/
abbrev OrderedDistinctPair (K : Type*) := Σ i : K, {j : K // j ≠ i}

theorem ordered_distinct_pair_card [DecidableEq K] :
    Fintype.card (OrderedDistinctPair K) =
      Fintype.card K * (Fintype.card K - 1) := by
  simp [OrderedDistinctPair, Fintype.card_sigma, Fintype.card_subtype_compl]

/-- In an all-negative root clique, parity-one columns count opposite signs;
parity-zero columns count equal signs. This is the actual zero-one pair row. -/
def antibalancedRootRows (s : K → X → Bool) (p : X → Bool)
    (r : OrderedDistinctPair K) (x : X) : ℚ :=
  if p x then bit (Bool.xor (s r.1 x) (s r.2.1 x))
  else bit (!(Bool.xor (s r.1 x) (s r.2.1 x)))

omit [Fintype X] in
theorem root_pair_sum_true [DecidableEq K]
    (s : K → X → Bool) (p : X → Bool) (x : X) (hp : p x = true) :
    (∑ r, antibalancedRootRows s p r x) =
      ∑ i, ∑ j, bit (Bool.xor (s i x) (s j x)) := by
  simp only [antibalancedRootRows, hp, ite_true, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have h := Fintype.sum_eq_add_sum_subtype_ne
    (fun j => bit (Bool.xor (s i x) (s j x))) i
  have hdiag : bit (Bool.xor (s i x) (s i x)) = 0 := by
    cases s i x <;> norm_num [bit]
  rw [hdiag, zero_add] at h
  exact h.symm

omit [Fintype X] in
theorem root_pair_sum_false [DecidableEq K]
    (s : K → X → Bool) (p : X → Bool) (x : X) (hp : p x = false) :
    (∑ r, antibalancedRootRows s p r x) =
      sameOffDiagonalCount (fun i => s i x) := by
  simp only [antibalancedRootRows, hp, Bool.false_eq_true, ite_false, Fintype.sum_sigma]
  unfold sameOffDiagonalCount
  apply Finset.sum_congr rfl
  intro i _
  have h := Fintype.sum_eq_add_sum_subtype_ne
    (fun j => bit (!(Bool.xor (s i x) (s j x)))) i
  have hdiag : bit (!(Bool.xor (s i x) (s i x))) = 1 := by
    cases s i x <;> norm_num [bit]
  have hpoint : ∀ j, (if i = j then 0 else bit (!(Bool.xor (s i x) (s j x)))) =
      bit (!(Bool.xor (s i x) (s j x))) - (if i = j then (1 : ℚ) else 0) := by
    intro j
    by_cases hij : i = j
    · subst j
      norm_num [bit]
    · simp [hij]
  simp_rw [hpoint, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hdiag] at h
  linarith

/-- Concrete even-root antibalanced certificate. All coverage and mass
inequalities are derived here from the sign columns and the number of roots;
neither a fractional-cover assumption nor a row-load lower bound is assumed. -/
theorem antibalanced_root_columns_even [DecidableEq K]
    (s : K → X → Bool) (p : X → Bool) (w : X → ℚ) (k : ℕ)
    (hk : 2 ≤ k) (hcard : Fintype.card K = 2 * k)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hsplit : ∀ x, p x = true →
      (∃ i, s i x = true) ∧ (∃ i, s i x = false)) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ r, (1 : ℚ) / 3 ≤ rowLoad (antibalancedRootRows s p) w r := by
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hcardq : (Fintype.card K : ℚ) = 2 * k := by exact_mod_cast hcard
  apply exists_heavy_of_antibalanced_counts (antibalancedRootRows s p) p w
    (2 * (2 * k - 1)) (2 * (k : ℚ) * (k - 1))
    (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) hw hw_sum
  · intro x hp
    rw [root_pair_sum_true s p x hp]
    obtain ⟨ht, hf⟩ := hsplit x hp
    have h := opposite_ordered_pair_lower (fun i => s i x) ht hf
    rwa [hcardq] at h
  · intro x hp
    rw [root_pair_sum_false s p x hp]
    exact same_off_diagonal_even_lower (fun i => s i x) k hcard
  · rw [ordered_distinct_pair_card]
    have hcardpos : 1 ≤ Fintype.card K := by omega
    push_cast [Nat.cast_sub hcardpos]
    rw [hcardq]
    by_cases hk2 : k = 2
    · subst k; norm_num
    · have hk3 : 3 ≤ k := by omega
      have hk3q : (3 : ℚ) ≤ k := by exact_mod_cast hk3
      have h₁ : (2 * (k : ℚ)) * (2 * k - 1) / (2 * k * (k - 1)) =
          k * (2 * k - 1) / (k * (k - 1)) := by field_simp
      have h₂ : 2 * (2 * (k : ℚ) - 1) / (2 * k * (k - 1)) =
          (2 * k - 1) / (k * (k - 1)) := by field_simp
      rw [h₁, h₂]
      exact (antibalanced_mass_even_lt_three k hk3q).le

/-- Concrete odd-root version, including the three-root case. -/
theorem antibalanced_root_columns_odd [DecidableEq K]
    (s : K → X → Bool) (p : X → Bool) (w : X → ℚ) (k : ℕ)
    (hk : 1 ≤ k) (hcard : Fintype.card K = 2 * k + 1)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hsplit : ∀ x, p x = true →
      (∃ i, s i x = true) ∧ (∃ i, s i x = false)) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ r, (1 : ℚ) / 3 ≤ rowLoad (antibalancedRootRows s p) w r := by
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hcardq : (Fintype.card K : ℚ) = 2 * k + 1 := by exact_mod_cast hcard
  apply exists_heavy_of_antibalanced_counts (antibalancedRootRows s p) p w
    (4 * k) (2 * (k : ℚ) * k) (by positivity) hw hw_sum
  · intro x hp
    rw [root_pair_sum_true s p x hp]
    obtain ⟨ht, hf⟩ := hsplit x hp
    have h := opposite_ordered_pair_lower (fun i => s i x) ht hf
    rw [hcardq] at h
    linarith
  · intro x hp
    rw [root_pair_sum_false s p x hp]
    exact same_off_diagonal_odd_lower (fun i => s i x) k hcard
  · rw [ordered_distinct_pair_card]
    have hcardpos : 1 ≤ Fintype.card K := by omega
    push_cast [Nat.cast_sub hcardpos]
    rw [hcardq]
    by_cases hk1 : k = 1
    · subst k; norm_num
    · have hk2 : 2 ≤ k := by omega
      have hk2q : (2 : ℚ) ≤ k := by exact_mod_cast hk2
      have h₁ : (2 * (k : ℚ) + 1) * (2 * k + 1 - 1) / (2 * k * k) =
          k * (2 * k + 1) / (k * k) := by field_simp; ring
      have h₂ : 4 * (k : ℚ) / (2 * k * k) = (2 * k) / (k * k) :=
        by field_simp; ring
      rw [h₁, h₂]
      exact (antibalanced_mass_odd_lt_three k hk2q).le

/-- The full antibalanced-root column certificate for an arbitrary finite
root set of size at least three. Maximal clique extraction is not assumed:
its necessary conclusion (both signs on every minority column) is explicit.
This also applies directly to the locally imputed columns of S10 section 4. -/
theorem antibalanced_root_columns_heavy [DecidableEq K]
    (s : K → X → Bool) (p : X → Bool) (w : X → ℚ)
    (hcard : 3 ≤ Fintype.card K)
    (hw : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1)
    (hsplit : ∀ x, p x = true →
      (∃ i, s i x = true) ∧ (∃ i, s i x = false)) :
    (1 : ℚ) / 3 ≤ ∑ x, w x * bit (p x) ∨
      ∃ r, (1 : ℚ) / 3 ≤ rowLoad (antibalancedRootRows s p) w r := by
  obtain ⟨k, heven | hodd⟩ := Nat.even_or_odd' (Fintype.card K)
  · exact antibalanced_root_columns_even s p w k (by omega) heven hw hw_sum hsplit
  · exact antibalanced_root_columns_odd s p w k (by omega) hodd hw hw_sum hsplit

end ConcreteSplitCounts

end DLP.S10FractionalCover
