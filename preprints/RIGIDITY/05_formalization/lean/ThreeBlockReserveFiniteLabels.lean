import ThreeBlockReserveJointSample
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace DLP.PaperC

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def reservePatternCount {E J : Type*} {L : E → Type*}
    (sample target : ∀ e, L e) (indices : Finset J) (blocks : J → Finset E) : ℕ := by
  classical
  exact (indices.filter (fun j => ∀ e ∈ blocks j, sample e = target e)).card

/-- A finite product of label distributions provides an assignment
realizing all its count windows. The expectation is the explicit sum
of products of the requested rates. -/
theorem reserve_sample_finite_labels {Q J E : Type*} [Fintype E]
    {L : E → Type*} [∀ e, Fintype (L e)] (rate : ∀ e, L e → ℝ≥0)
    (hNorm : ∀ e, ∑ l, rate e l = 1)
    (tests : Finset Q) (indices : Q → Finset J) (blocks : Q → J → Finset E)
    (target : Q → ∀ e, L e) (width : Q → ℝ)
    (hDisj : ∀ q ∈ tests, ∀ i j, i ≠ j → Disjoint (blocks q i) (blocks q j))
    (hWidth : ∀ q ∈ tests, 0 ≤ width q)
    (hBudget : (∑ q ∈ tests, 2*Real.exp (-(width q)^2 / (2 * ((indices q).card : ℝ) * (1/4)))) < 1) :
    ∃ sample : ∀ e, L e, ∀ q ∈ tests,
      |(reservePatternCount sample (target q) (indices q) (blocks q) : ℝ) -
        ∑ j ∈ indices q, ∏ e ∈ blocks q j, (rate e (target q e) : ℝ)| < width q := by
  classical
  letI : ∀ e, MeasurableSpace (L e) := fun _ => ⊤
  let p (e : E) : PMF (L e) := PMF.ofFintype (fun l => (rate e l : ℝ≥0∞))
    (by rw [← ENNReal.coe_finset_sum,hNorm,ENNReal.coe_one])
  let μ (e : E) : Measure (L e) := (p e).toMeasure
  letI : ∀ e, IsProbabilityMeasure (μ e) := fun e => inferInstanceAs (IsProbabilityMeasure (p e).toMeasure)
  let allowed (q : Q) (e : E) : Set (L e) := {target q e}
  have hMeas (q : Q) (_hq : q ∈ tests) (e : E) : MeasurableSet (allowed q e) := trivial
  have hRate (q : Q) (e : E) : μ e (allowed q e) = rate e (target q e) := by
    unfold μ allowed
    rw [PMF.toMeasure_apply_singleton _ _ (by trivial)]
    rfl
  obtain ⟨sample,hSample⟩ := reserve_sample_product_patterns μ tests indices blocks allowed width
    hMeas hDisj hWidth hBudget
  refine ⟨sample,?_⟩
  intro q hq
  have hCount : reserveEventCount (fun j => reservePatternEvent
          (fun e => {ω : ∀ e, L e | ω e ∈ allowed q e}) (blocks q j)) (indices q) sample =
      reservePatternCount sample (target q) (indices q) (blocks q) := by
    unfold reserveEventCount reservePatternCount
    congr 1
    ext j
    simp only [mem_filter,reservePatternEvent,Set.mem_iInter,Set.mem_setOf_eq,allowed,Set.mem_singleton_iff]
  simpa [hCount,hRate,ENNReal.toReal_prod] using hSample q hq

#print axioms reserve_sample_finite_labels

end DLP.PaperC
