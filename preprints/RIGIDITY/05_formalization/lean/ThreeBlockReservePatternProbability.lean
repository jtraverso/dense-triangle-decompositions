import Mathlib.Probability.Independence.Basic

namespace DLP.PaperC

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The event that all prescribed coordinates realize their values. -/
def reservePatternEvent {E Ω : Type*} (events : E → Set Ω) (pattern : Finset E) : Set Ω :=
  ⋂ e ∈ pattern, events e

theorem reserve_pattern_measurable {E Ω : Type*} [MeasurableSpace Ω]
    {events : E → Set Ω} (hMeas : ∀ e, MeasurableSet (events e)) (pattern : Finset E) :
    MeasurableSet (reservePatternEvent events pattern) := by
  exact MeasurableSet.biInter pattern.countable_toSet (fun e _ => hMeas e)

theorem reserve_pattern_probability {E Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {events : E → Set Ω} (hMeas : ∀ e, MeasurableSet (events e)) (hInd : iIndepSet events μ)
    (pattern : Finset E) :
    μ (reservePatternEvent events pattern) = ∏ e ∈ pattern, μ (events e) :=
  (iIndepSet_iff_meas_biInter hMeas).mp hInd pattern

/-- Patterns using disjoint coordinates are independent, even when
different patterns ask for different numbers of values. In a
common-neighbor test the coordinate sets are indexed by the candidate
vertex, so the sets of queried edges are disjoint. -/
theorem reserve_disjoint_patterns_independent {E J Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {events : E → Set Ω} (hMeas : ∀ e, MeasurableSet (events e))
    (hInd : iIndepSet events μ) (blocks : J → Finset E)
    (hDisj : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j)) :
    iIndepSet (fun j => reservePatternEvent events (blocks j)) μ := by
  classical
  apply (iIndepSet_iff_meas_biInter (fun j => reserve_pattern_measurable hMeas (blocks j))).mpr
  intro T
  have hUnion : (⋂ j ∈ T, reservePatternEvent events (blocks j)) =
      reservePatternEvent events (T.biUnion blocks) := by
    ext ω
    simp only [reservePatternEvent,Set.mem_iInter,mem_biUnion]
    constructor
    · rintro h e ⟨j,hj,he⟩
      exact h j hj e he
    · intro h j hj e he
      exact h e ⟨j,hj,he⟩
  rw [hUnion,reserve_pattern_probability μ hMeas hInd,
    prod_biUnion (fun i _ j _ h => hDisj i j h)]
  apply prod_congr rfl
  intro j _
  exact (reserve_pattern_probability μ hMeas hInd (blocks j)).symm

/-- In the finite product law, prescribing a set of values at each
coordinate defines independent coordinate events. -/
theorem reserve_product_coordinate_events {E : Type*} [Fintype E]
    {Ω : E → Type*} [∀ e, MeasurableSpace (Ω e)]
    (μ : (e : E) → Measure (Ω e)) [∀ e, IsProbabilityMeasure (μ e)]
    (allowed : ∀ e, Set (Ω e)) (hAllowed : ∀ e, MeasurableSet (allowed e)) :
    iIndepSet (fun e => {ω : ∀ e, Ω e | ω e ∈ allowed e}) (Measure.pi μ) := by
  let events (e : E) : Set (∀ e, Ω e) := (fun ω => ω e) ⁻¹' allowed e
  have hMeas (e : E) : MeasurableSet (events e) := (hAllowed e).preimage (measurable_pi_apply e)
  have hInd : iIndepFun (fun e (ω : ∀ e, Ω e) => ω e) (Measure.pi μ) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  exact (iIndepSet_iff_meas_biInter hMeas).mpr (fun T =>
    (iIndepFun_iff _ _ _).mp hInd T (f' := events) (fun e _ => ⟨allowed e,hAllowed e,rfl⟩))

#print axioms reserve_disjoint_patterns_independent
#print axioms reserve_product_coordinate_events

end DLP.PaperC
