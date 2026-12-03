import ThreeBlockReservePatternProbability
import ThreeBlockReserveConcentration

namespace DLP.PaperC

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- A finite family of count queries can be imposed simultaneously by
summing the two tail errors of every query. Independence is needed
within each count, and the count queries may share coordinates. -/
theorem reserve_joint_count_sample {Q J Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tests : Finset Q) (indices : Q → Finset J) (event : Q → J → Set Ω) (width : Q → ℝ)
    (hMeas : ∀ q ∈ tests, ∀ j, MeasurableSet (event q j))
    (hInd : ∀ q ∈ tests, iIndepSet (event q) μ)
    (hWidth : ∀ q ∈ tests, 0 ≤ width q)
    (hBudget : (∑ q ∈ tests, 2*Real.exp (-(width q)^2 / (2 * ((indices q).card : ℝ) * (1/4)))) < 1) :
    ∃ ω, ∀ q ∈ tests,
      |(reserveEventCount (event q) (indices q) ω : ℝ) -
          ∑ j ∈ indices q, μ.real (event q j)| < width q := by
  let centered (q : Q) (ω : Ω) : ℝ := (reserveEventCount (event q) (indices q) ω : ℝ) -
    ∑ j ∈ indices q, μ.real (event q j)
  let failure (q : Q) : Set Ω := {ω | width q ≤ centered q ω} ∪ {ω | width q ≤ -centered q ω}
  have hRisk (q : Q) (hq : q ∈ tests) :
      μ.real (failure q) ≤ 2*Real.exp (-(width q)^2 / (2 * ((indices q).card : ℝ) * (1/4))) := by
    obtain ⟨hUpper,hLower⟩ := reserve_event_count_tails μ (event q) (hMeas q hq) (hInd q hq)
      (indices q) (width q) (hWidth q hq)
    have hLo : μ.real {ω | width q ≤ -centered q ω} ≤
        Real.exp (-(width q)^2 / (2 * ((indices q).card : ℝ) * (1/4))) := by
      simpa only [centered,neg_sub] using hLower
    exact (measureReal_union_le _ _).trans (by linarith [add_le_add hUpper hLo])
  let U := ⋃ q ∈ tests, failure q
  have hU : μ.real U < 1 := calc
    _ ≤ ∑ q ∈ tests, μ.real (failure q) := measureReal_biUnion_finset_le tests failure
    _ ≤ _ := sum_le_sum hRisk
    _ < _ := hBudget
  have hMissing : ∃ ω, ω ∉ U := by
    by_contra! h
    have he : U = Set.univ := Set.eq_univ_of_forall h
    simp [he] at hU
  obtain ⟨ω,hω⟩ := hMissing
  refine ⟨ω,?_⟩
  intro q hq
  have hNot : ω ∉ failure q := fun h =>
    hω (Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨hq,h⟩⟩)
  have hAbove : centered q ω < width q := lt_of_not_ge (fun h => hNot (Or.inl h))
  have hBelow : -centered q ω < width q := lt_of_not_ge (fun h => hNot (Or.inr h))
  exact abs_lt.mpr ⟨by linarith,hAbove⟩

/-- Independent coordinates supply one assignment meeting all the
prescribed count windows when the sum of the risks is less than one.
A query can prescribe a different set of acceptable values at each
coordinate. -/
theorem reserve_sample_product_patterns {Q J E : Type*} [Fintype E]
    {Ω : E → Type*} [∀ e, MeasurableSpace (Ω e)]
    (μ : (e : E) → Measure (Ω e)) [∀ e, IsProbabilityMeasure (μ e)]
    (tests : Finset Q) (indices : Q → Finset J) (blocks : Q → J → Finset E)
    (allowed : Q → ∀ e, Set (Ω e)) (width : Q → ℝ)
    (hAllowed : ∀ q ∈ tests, ∀ e, MeasurableSet (allowed q e))
    (hDisj : ∀ q ∈ tests, ∀ i j, i ≠ j → Disjoint (blocks q i) (blocks q j))
    (hWidth : ∀ q ∈ tests, 0 ≤ width q)
    (hBudget : (∑ q ∈ tests, 2*Real.exp (-(width q)^2 / (2 * ((indices q).card : ℝ) * (1/4)))) < 1) :
    ∃ ω : ∀ e, Ω e, ∀ q ∈ tests,
      |(reserveEventCount (fun j => reservePatternEvent
            (fun e => {ω' : ∀ e, Ω e | ω' e ∈ allowed q e}) (blocks q j)) (indices q) ω : ℝ) -
        ∑ j ∈ indices q, (∏ e ∈ blocks q j, μ e (allowed q e)).toReal| < width q := by
  let ν := Measure.pi μ
  let ev (q : Q) (e : E) : Set (∀ e, Ω e) := (fun ω => ω e) ⁻¹' allowed q e
  let pat (q : Q) (j : J) := reservePatternEvent (ev q) (blocks q j)
  have hMeas (q : Q) (hq : q ∈ tests) (e : E) : MeasurableSet (ev q e) :=
    (hAllowed q hq e).preimage (measurable_pi_apply e)
  have hInd (q : Q) (hq : q ∈ tests) : iIndepSet (ev q) ν :=
    reserve_product_coordinate_events μ (allowed q) (hAllowed q hq)
  have hPatInd (q : Q) (hq : q ∈ tests) : iIndepSet (pat q) ν :=
    reserve_disjoint_patterns_independent ν (hMeas q hq) (hInd q hq) (blocks q) (hDisj q hq)
  have hMean (q : Q) (hq : q ∈ tests) (j : J) :
      ν.real (pat q j) = (∏ e ∈ blocks q j, μ e (allowed q e)).toReal := by
    unfold Measure.real pat
    rw [reserve_pattern_probability ν (hMeas q hq) (hInd q hq)]
    congr 1
    apply prod_congr rfl
    intro e _
    exact (measurePreserving_eval μ e).measure_preimage (hAllowed q hq e).nullMeasurableSet
  obtain ⟨ω,hω⟩ := reserve_joint_count_sample ν tests indices pat width
    (fun q hq j => reserve_pattern_measurable (hMeas q hq) (blocks q j)) hPatInd hWidth hBudget
  refine ⟨ω,?_⟩
  intro q hq
  change |(reserveEventCount (pat q) (indices q) ω : ℝ) -
    ∑ j ∈ indices q, (∏ e ∈ blocks q j, μ e (allowed q e)).toReal| < width q
  simpa only [hMean q hq] using hω q hq

#print axioms reserve_joint_count_sample
#print axioms reserve_sample_product_patterns

end DLP.PaperC
