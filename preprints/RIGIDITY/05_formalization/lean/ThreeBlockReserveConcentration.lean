import Mathlib.Probability.Moments.SubGaussian

namespace DLP.PaperC

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def reserveEventCount {J Ω : Type*} (events : J → Set Ω)
    (queries : Finset J) (ω : Ω) : ℕ := by
  classical
  exact (queries.filter (fun j => ω ∈ events j)).card

private theorem reserve_event_count_indicator {J Ω : Type*} (events : J → Set Ω)
    (queries : Finset J) (ω : Ω) :
    (reserveEventCount events queries ω : ℝ) =
      ∑ j ∈ queries, (events j).indicator (fun _ => (1 : ℝ)) ω := by
  classical
  unfold reserveEventCount
  calc
    _ = ∑ _ ∈ queries.filter (fun j => ω ∈ events j), (1 : ℝ) := by simp
    _ = _ := by rw [sum_filter]; simp only [Set.indicator]

/-- The two tails for the number of independent pattern events that
occur. The variables may have different probabilities. -/
theorem reserve_event_count_tails {J Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (events : J → Set Ω) (hMeas : ∀ j, MeasurableSet (events j))
    (hInd : iIndepSet events μ) (queries : Finset J) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (reserveEventCount events queries ω : ℝ) - ∑ j ∈ queries, μ.real (events j)} ≤
      Real.exp (-t^2 / (2 * (queries.card : ℝ) * (1/4))) ∧
    μ.real {ω | t ≤ (∑ j ∈ queries, μ.real (events j)) - (reserveEventCount events queries ω : ℝ)} ≤
      Real.exp (-t^2 / (2 * (queries.card : ℝ) * (1/4))) := by
  classical
  let X (j : J) (ω : Ω) := (events j).indicator (fun _ => (1 : ℝ)) ω
  let centered (j : J) (ω : Ω) := X j ω - μ.real (events j)
  have hXi : iIndepFun X μ := hInd.iIndepFun_indicator
  have hX (j : J) : Measurable (X j) := measurable_const.indicator (hMeas j)
  have hCentered : iIndepFun centered μ :=
    hXi.comp (fun j a => a - μ.real (events j)) (fun _ => measurable_id.sub measurable_const)
  have hSub (j : J) : HasSubgaussianMGF (centered j) (1/4 : ℝ≥0) μ := by
    have he : (∫ ω, X j ω ∂μ) = μ.real (events j) := integral_indicator_one (hMeas j)
    have hb : ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall (fun ω => by by_cases h : ω ∈ events j <;> simp [X,Set.indicator,h])
    have h := hasSubgaussianMGF_of_mem_Icc (hX j).aemeasurable hb
    rw [he] at h
    convert h using 1 <;> norm_num
  have hNeg : iIndepFun (fun j ω => -centered j ω) μ :=
    hCentered.comp (fun _ a => -a) (fun _ => measurable_neg)
  have hSum (ω : Ω) : (∑ j ∈ queries, centered j ω) =
      (reserveEventCount events queries ω : ℝ) - ∑ j ∈ queries, μ.real (events j) := by
    simp only [centered,sum_sub_distrib,X,reserve_event_count_indicator]
  have hSum' (ω : Ω) : (∑ j ∈ queries, -centered j ω) =
      (∑ j ∈ queries, μ.real (events j)) - (reserveEventCount events queries ω : ℝ) := by
    rw [sum_neg_distrib,hSum,neg_sub]
  have hUp := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hCentered (c := fun _ => (1/4 : ℝ≥0))
    (s := queries) (fun j _ => hSub j) ht
  have hDown := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hNeg (c := fun _ => (1/4 : ℝ≥0))
    (s := queries) (fun j _ => (hSub j).neg) ht
  have hFour : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
  constructor
  · simpa only [hFour,hSum,sum_const,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_div,NNReal.coe_one,mul_assoc] using hUp
  · simpa only [hFour,hSum',sum_const,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_div,NNReal.coe_one,mul_assoc] using hDown

#print axioms reserve_event_count_tails

end DLP.PaperC
