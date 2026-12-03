import ThreeBlockReserveRateEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.BigOperators.Field

namespace DLP.PaperC

open Finset
open scoped NNReal

noncomputable def reserveLabelRates {L : Type*} (mass : L → ℕ) (live : ℕ) : L → ℝ≥0 :=
  fun l => (mass l : ℝ≥0) / (live : ℝ≥0)

/-- The totals of the remaining labels define a normalized law.
Every label rate can only increase when the unavailable edges
are removed from the denominator. -/
theorem reserve_label_rates {L : Type*} [Fintype L] (mass : L → ℕ) (live total : ℕ)
    (hLive : 0 < live) (hTotal : live ≤ total) (hSum : ∑ l, mass l = live)
    {δ : ℝ} (hHoles : (total : ℝ)-live ≤ δ*(total : ℝ)) :
    (∑ l, reserveLabelRates mass live l) = 1 ∧
    ∀ l, let μ : ℝ := (mass l : ℝ)/total
      let ν : ℝ := reserveLabelRates mass live l
      μ ≤ ν ∧ |ν-μ| ≤ δ ∧ 0 ≤ ν ∧ ν ≤ 1 := by
  have hCast : (0 : ℝ) < live := by exact_mod_cast hLive
  have hTotalR : (live : ℝ) ≤ total := by exact_mod_cast hTotal
  constructor
  · apply NNReal.coe_injective
    simp only [NNReal.coe_sum,NNReal.coe_one,reserveLabelRates,NNReal.coe_div,NNReal.coe_natCast]
    rw [← sum_div,← Nat.cast_sum,hSum,div_self hCast.ne']
  · intro l
    have hml : mass l ≤ live := hSum ▸
      single_le_sum (f := mass) (fun _ _ => Nat.zero_le _) (mem_univ l)
    have hp : (0 : ℝ) ≤ mass l ∧ (mass l : ℝ) ≤ live :=
      ⟨Nat.cast_nonneg _,by exact_mod_cast hml⟩
    have hRate := reserve_normalized_rate_error hCast hTotalR hp hHoles
    simp only [reserveLabelRates,NNReal.coe_div,NNReal.coe_natCast]
    exact ⟨div_le_div_of_nonneg_left hp.1 hCast hTotalR,hRate⟩

#print axioms reserve_label_rates

end DLP.PaperC
