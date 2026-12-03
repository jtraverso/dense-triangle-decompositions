import ThreeBlockReserveJointSample
import ThreeBlockReserveTailBudget

namespace DLP.PaperC

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Uniform concentration for independent columns. The event at one
column may depend on any number of rows of that column. -/
theorem reserve_uniform_column_sample {c ε : ℝ} (k : ℕ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q Y : Type*} [Fintype Y], N₀ ≤ Fintype.card Y →
      ∀ {Ω : Y → Type*} [∀ y, MeasurableSpace (Ω y)]
        (μ : ∀ y, Measure (Ω y)) [∀ y, IsProbabilityMeasure (μ y)]
        (tests : Finset Q) (allowed : Q → ∀ y, Set (Ω y)),
        (tests.card : ℝ) ≤ c*(Fintype.card Y : ℝ)^k →
        (∀ q ∈ tests, ∀ y, MeasurableSet (allowed q y)) →
        ∃ ω : ∀ y, Ω y, ∀ q ∈ tests,
          |(reserveEventCount (fun y => {ω' : ∀ z, Ω z | ω' y ∈ allowed q y}) univ ω : ℝ) -
            ∑ y, (μ y).real (allowed q y)| < ε*(Fintype.card Y : ℝ) := by
  obtain ⟨N,hN⟩ := reserve_polynomial_tail_budget (C := c) k hε
  refine ⟨N+1,?_⟩
  intro Q Y _ hSize Ω _ μ _ tests allowed hCount hAllowed
  let n := Fintype.card Y
  let event (q : Q) (y : Y) : Set (∀ z, Ω z) := {ω' | ω' y ∈ allowed q y}
  have hN' : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ N) hSize
  have hRisk := hN n (by omega) tests (fun _ => n) (fun _ => ε*(n : ℝ)) hCount
    (fun q hq => ⟨hN',le_rfl,le_rfl⟩)
  obtain ⟨ω,hω⟩ := reserve_joint_count_sample (Measure.pi μ) tests (fun _ => (univ : Finset Y))
    event (fun _ => ε*(n : ℝ))
    (fun q hq y => (hAllowed q hq y).preimage (measurable_pi_apply y))
    (fun q hq => reserve_product_coordinate_events μ (allowed q) (hAllowed q hq))
    (fun _ _ => mul_nonneg hε.le (Nat.cast_nonneg _))
    (by simpa only [card_univ] using hRisk)
  refine ⟨ω,?_⟩
  intro q hq
  have hMean (y : Y) : (Measure.pi μ).real (event q y) = (μ y).real (allowed q y) := by
    unfold Measure.real
    change ((Measure.pi μ) (Function.eval y ⁻¹' allowed q y)).toReal = _
    rw [(measurePreserving_eval μ y).measure_preimage (hAllowed q hq y).nullMeasurableSet]
  simpa only [hMean] using hω q hq

#print axioms reserve_uniform_column_sample

end DLP.PaperC
