import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace DLP.PaperC

open scoped Classical

private theorem record_band_endpoints (center : ℝ) (W : ℕ) (n : ℤ)
    (h : |(n : ℝ) - center| ≤ (W : ℝ)) :
    ⌊center⌋ - (W : ℤ) ≤ n ∧ n ≤ ⌊center⌋ + (W : ℤ) := by
  have hh := abs_le.mp h
  constructor
  · have hc := Int.floor_le center
    exact_mod_cast (show ((⌊center⌋ - (W : ℤ) : ℤ) : ℝ) ≤ (n : ℝ) from by
      push_cast
      linarith)
  · have hc : n - (W : ℤ) ≤ ⌊center⌋ := (Int.le_floor).mpr (by
      push_cast
      linarith)
    omega

/-- The alphabet of possible records in a cell has bounded size
independent of the type counts and of the number of vertices. -/
theorem record_band_card {L : Type*} [Fintype L] (center : L → ℝ) (W : ℕ)
    (records : Finset (L → ℤ))
    (hBand : ∀ r ∈ records, ∀ j, |(r j : ℝ) - center j| ≤ (W : ℝ)) :
    records.card ≤ (2*W+1) ^ Fintype.card L := by
  let base (j : L) : ℤ := ⌊center j⌋ - (W : ℤ)
  have hb (r : ↥records) (j : L) : base j ≤ r.val j ∧ r.val j - base j ≤ 2 * (W : ℤ) := by
    have h := record_band_endpoints (center j) W (r.val j) (hBand r r.property j)
    change ⌊center j⌋ - (W : ℤ) ≤ r.val j ∧
      r.val j - (⌊center j⌋ - (W : ℤ)) ≤ 2 * (W : ℤ)
    omega
  let code (r : ↥records) (j : L) : Fin (2*W+1) :=
    ⟨(r.val j - base j).toNat, by have h := hb r j; omega⟩
  have hInjective : Function.Injective code := by
    intro r s h
    apply Subtype.ext
    funext j
    have hEq := congrArg Fin.val (congrFun h j)
    change (r.val j - base j).toNat = (s.val j - base j).toNat at hEq
    have hr := (hb r j).1
    have hs := (hb s j).1
    omega
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    using Fintype.card_le_of_injective code hInjective

#print axioms record_band_card

end DLP.PaperC
