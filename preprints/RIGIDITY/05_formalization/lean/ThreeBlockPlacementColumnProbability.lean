import ThreeBlockPlacementColumnCounts
import Mathlib.Probability.Distributions.Uniform

namespace DLP.PaperC

open Finset MeasureTheory
open scoped ENNReal Classical

noncomputable section

variable {R L : Type*} [Fintype R] [MeasurableSpace (Equiv.Perm R)]

/-- The probability of a within-column pattern under uniform shuffling. -/
theorem reserve_shuffled_column_probability (label request : R → L) (S : Finset R)
    (hMeas : MeasurableSet {σ : Equiv.Perm R | ∀ r ∈ S, label (σ r) = request r}) :
    (PMF.uniformOfFintype (Equiv.Perm R)).toMeasure.real
        {σ : Equiv.Perm R | ∀ r ∈ S, label (σ r) = request r} =
      (reserveColumnPatterns label S request).card / (Fintype.card (Equiv.Perm R) : ℝ) := by
  let A : Set (Equiv.Perm R) := {σ | ∀ r ∈ S, label (σ r) = request r}
  letI := Fintype.ofFinite A
  have hSize : Fintype.card A = (reserveColumnPatterns label S request).card := by
    rw [Fintype.card_subtype]
    rfl
  change (PMF.uniformOfFintype (Equiv.Perm R)).toMeasure.real A = _
  unfold Measure.real
  rw [PMF.toMeasure_uniformOfFintype_apply A hMeas,hSize,ENNReal.toReal_div]
  simp

theorem reserve_shuffled_column_marginal (label request : R → L) (x : R)
    (hMeas : MeasurableSet {σ : Equiv.Perm R | ∀ r ∈ ({x} : Finset R), label (σ r) = request r}) :
    (PMF.uniformOfFintype (Equiv.Perm R)).toMeasure.real
        {σ : Equiv.Perm R | ∀ r ∈ ({x} : Finset R), label (σ r) = request r} =
      (univ.filter (fun r => label r = request x)).card / (Fintype.card R : ℝ) := by
  letI : Nonempty R := ⟨x⟩
  rw [reserve_shuffled_column_probability label request {x} hMeas]
  have hPerm : (0 : ℝ) < Fintype.card (Equiv.Perm R) := by exact_mod_cast Fintype.card_pos
  have hRows : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  apply (div_eq_div_iff hPerm.ne' hRows.ne').2
  rw [mul_comm ((univ.filter (fun r => label r = request x)).card : ℝ)]
  exact_mod_cast reserve_column_single_pattern_count label request x

/-- The bound from sampling without replacement is uniform in the
size of the column, with its loss depending only on the query size. -/
theorem reserve_shuffled_column_probability_lower (label request : R → L) (S : Finset R)
    (k lower : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hRows : 0 < Fintype.card R) (hSize : S.card ≤ k)
    (hCount : ∀ x ∈ S, lower ≤ (univ.filter (fun r => label r = request x)).card)
    (hSlack : γ*(Fintype.card R : ℝ) ≤ ((lower-k : ℕ) : ℝ))
    (hMeas : MeasurableSet {σ : Equiv.Perm R | ∀ r ∈ S, label (σ r) = request r}) :
    γ^S.card ≤ (PMF.uniformOfFintype (Equiv.Perm R)).toMeasure.real
      {σ : Equiv.Perm R | ∀ r ∈ S, label (σ r) = request r} := by
  rw [reserve_shuffled_column_probability label request S hMeas]
  have hm : (0 : ℝ) < Fintype.card R := by exact_mod_cast hRows
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm R) := by exact_mod_cast Fintype.card_pos
  have hBase := (le_div_iff₀ hm).2 hSlack
  refine (pow_le_pow_left₀ hγ hBase _).trans ?_
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos hm _) hp).2
  rw [mul_comm _ (Fintype.card (Equiv.Perm R) : ℝ)]
  exact_mod_cast reserve_column_pattern_count_lower label request S k lower hSize hCount

#print axioms reserve_shuffled_column_marginal
#print axioms reserve_shuffled_column_probability_lower

end

end DLP.PaperC
