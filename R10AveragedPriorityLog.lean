module

public import R10PrioritySections
public import R10ConditionalPriorityLog

@[expose] public section

namespace DLP.R10
open Finset MeasureTheory Set

noncomputable section
open Classical

/-- Integrate the fixed-priority bound at the exposed coordinate.
The active pair and the six coordinates of each alternative are
indexed by the remaining edges. -/
theorem averaged_priority_log_mass {E F : Type*} [Fintype E]
    (A : Finset E) (alts : Finset F) (required : F → Finset E) (w : F → ℝ)
    (q : ℝ) (hq : 0 < q) (hA : A.card = 2)
    (hw : ∀ f ∈ alts, 0 ≤ w f)
    (hreq : ∀ f ∈ alts, (required f).card = 6 ∧ Disjoint A (required f)) :
    let mass := fun (t : ℝ) (x : E → ℝ) =>
      q+∑ f ∈ alts, (prioritiesBelow (required f) t).indicator (fun _ => w f) x
    Integrable (fun p : (E → ℝ) × ℝ =>
      (prioritiesBelow A p.2).indicator (fun x => Real.log (mass p.2 x)) p.1)
      ((priorityLaw E).prod unitPriority) ∧
    (∫ p, (prioritiesBelow A p.2).indicator (fun x => Real.log (mass p.2 x)) p.1
      ∂(priorityLaw E).prod unitPriority) ≤
    ∫ t, t^2*Real.log (q+t^6*(∑ f ∈ alts, w f)) ∂unitPriority := by
  intro mass
  let M := q+∑ f ∈ alts, w f
  let B := max |Real.log q| |Real.log M|
  let μ := priorityLaw E
  letI : IsProbabilityMeasure μ := by dsimp [μ,priorityLaw]; infer_instance
  let joint := fun p : (E → ℝ) × ℝ =>
    (prioritiesBelow A p.2).indicator (fun x => Real.log (mass p.2 x)) p.1
  have hM (t : ℝ) (x : E → ℝ) : mass t x ∈ Icc q M := by
    have hb (f : F) (hf : f ∈ alts) :
        (prioritiesBelow (required f) t).indicator (fun _ => w f) x ∈ Icc 0 (w f) := by
      by_cases h : x ∈ prioritiesBelow (required f) t <;> simp [h,hw f hf]
    exact ⟨le_add_of_nonneg_right (sum_nonneg (fun f hf => (hb f hf).1)),
      add_le_add_right (sum_le_sum (fun f hf => (hb f hf).2)) _⟩
  have hAbs {z : ℝ} (hz : z ∈ Icc q M) : |Real.log z| ≤ B := by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (Real.log_le_log hq hz.1)),
      (Real.log_le_log (hq.trans_le hz.1) hz.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hMeas (S : Finset E) : MeasurableSet {p : (E → ℝ) × ℝ | p.1 ∈ prioritiesBelow S p.2} := by
    have h : {p : (E → ℝ) × ℝ | p.1 ∈ prioritiesBelow S p.2} =
        ⋂ i ∈ (S : Set E), {p | 0 ≤ p.1 i} ∩ {p | p.1 i ≤ p.2} := by
      ext p
      simp [prioritiesBelow,Set.mem_pi,Set.mem_Icc]
    rw [h]
    exact MeasurableSet.biInter (Finset.finite_toSet S).countable fun i _ =>
      (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst)).inter
        (measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd)
  have hMass : Measurable (fun p : (E → ℝ) × ℝ => mass p.2 p.1) := by
    change Measurable (fun p : (E → ℝ) × ℝ =>
      q+∑ f ∈ alts, ({p | p.1 ∈ prioritiesBelow (required f) p.2} : Set ((E → ℝ) × ℝ)).indicator
        (fun _ => w f) p)
    exact measurable_const.add (Finset.measurable_sum _ fun f _ => measurable_const.indicator (hMeas _))
  have hjm : Measurable joint := by
    change Measurable (({p | p.1 ∈ prioritiesBelow A p.2} : Set ((E → ℝ) × ℝ)).indicator
      (fun p => Real.log (mass p.2 p.1)))
    exact (Real.measurable_log.comp hMass).indicator (hMeas _)
  have hj : Integrable joint (μ.prod unitPriority) := by
    refine (integrable_const B).mono' hjm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    change |(prioritiesBelow A p.2).indicator (fun x => Real.log (mass p.2 x)) p.1| ≤ B
    by_cases h : p.1 ∈ prioritiesBelow A p.2
    · simpa only [indicator_of_mem h] using hAbs (hM p.2 p.1)
    · rw [indicator_of_notMem h,abs_zero]
      exact (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨hj,?_⟩
  change (∫ p, joint p ∂μ.prod unitPriority) ≤ _
  rw [integral_prod_symm _ hj]
  have hsum : 0 ≤ ∑ f ∈ alts, w f := sum_nonneg hw
  have hR : Integrable (fun t : ℝ => t^2 * Real.log (q+t^6*(∑ f ∈ alts, w f))) unitPriority := by
    unfold unitPriority
    apply ContinuousOn.integrableOn_Icc
    have hLog : Continuous (fun t : ℝ => Real.log (q+t^6*(∑ f ∈ alts, w f))) := by
      apply Continuous.log (by fun_prop)
      intro t
      exact ne_of_gt (hq.trans_le (le_add_of_nonneg_right (mul_nonneg ((by decide : Even 6).pow_nonneg _) hsum)))
    exact ((continuous_id.pow 2).mul hLog).continuousOn
  refine integral_mono_ae hj.integral_prod_right hR ?_
  have hI : ∀ᵐ t ∂unitPriority, t ∈ Ioc (0 : ℝ) 1 := by
    have hclosed : ∀ᵐ t ∂unitPriority, t ∈ Icc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Icc
    haveI : NullSingletonClass unitPriority := by unfold unitPriority; infer_instance
    filter_upwards [hclosed,Measure.ae_ne unitPriority 0] with t ht hne
    exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hne),ht.2⟩
  filter_upwards [hI] with t ht
  change (∫ x, (prioritiesBelow A t).indicator (fun y => Real.log (mass t y)) x ∂μ) ≤ _
  rw [integral_indicator (measurableSet_prioritiesBelow A t)]
  exact conditional_priority_log_mass A alts required w q t hq ht.1 ht.2 hA hw hreq

end
end DLP.R10

#print axioms DLP.R10.averaged_priority_log_mass

