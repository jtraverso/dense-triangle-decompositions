module

public import R10PriorityProductMeasure
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace DLP.R10
open Finset MeasureTheory Set
open scoped ENNReal

noncomputable section
open Classical

/-- The upper-bound exposure step with the priority of e fixed.
On the active event the true face contributes q and each alternative
survives on its six additional independent coordinates. -/
theorem conditional_priority_log_mass {E F : Type*} [Fintype E]
    (A : Finset E) (alts : Finset F) (required : F → Finset E) (w : F → ℝ)
    (q t : ℝ) (hq : 0 < q) (ht : 0 < t) (ht₁ : t ≤ 1) (hA : A.card = 2)
    (hw : ∀ f ∈ alts, 0 ≤ w f)
    (hreq : ∀ f ∈ alts, (required f).card = 6 ∧ Disjoint A (required f)) :
    let mass := fun x : E → ℝ =>
      q+∑ f ∈ alts, (prioritiesBelow (required f) t).indicator (fun _ => w f) x
    (∫ x in prioritiesBelow A t, Real.log (mass x) ∂priorityLaw E) ≤
      t^2*Real.log (q+t^6*(∑ f ∈ alts, w f)) := by
  intro mass
  let U := prioritiesBelow A t
  let μ := (priorityLaw E).restrict U
  letI : IsProbabilityMeasure (priorityLaw E) := by unfold priorityLaw; infer_instance
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let M := q+∑ f ∈ alts, w f
  have hAct : priorityLaw E U = ENNReal.ofReal (t^2) := by
    rw [show U = prioritiesBelow A t from rfl,priority_below_probability _ ht.le ht₁,hA]
  have hAct₀ : priorityLaw E U ≠ 0 := by
    rw [hAct]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hActR : (priorityLaw E).real U = t^2 := by
    rw [measureReal_def,hAct,ENNReal.toReal_ofReal (by positivity)]
  have hμ : μ.real univ = t^2 := by
    change ((priorityLaw E).restrict U).real univ = _
    rw [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,hActR]
  have hR (x : E → ℝ) : mass x ∈ Set.Icc q M := by
    have hl (f : F) (hf : f ∈ alts) :
        0 ≤ (prioritiesBelow (required f) t).indicator (fun _ => w f) x := by
      by_cases h : x ∈ prioritiesBelow (required f) t <;> simp [h,hw f hf]
    have hu (f : F) (hf : f ∈ alts) :
        (prioritiesBelow (required f) t).indicator (fun _ => w f) x ≤ w f := by
      by_cases h : x ∈ prioritiesBelow (required f) t <;> simp [h,hw f hf]
    exact ⟨le_add_of_nonneg_right (sum_nonneg hl),
      add_le_add_right (sum_le_sum hu) _⟩
  have hf (f : F) : Integrable ((prioritiesBelow (required f) t).indicator (fun _ => w f)) μ :=
    (integrable_const _).indicator (measurableSet_prioritiesBelow _ _)
  have hfi : Integrable mass μ := (integrable_const q).add (integrable_finsetSum _ (fun f _ => hf f))
  have hgi : Integrable (Real.log ∘ mass) μ := by
    refine (integrable_const (max |Real.log q| |Real.log M|)).mono'
      (Real.measurable_log.comp_aemeasurable hfi.aemeasurable).aestronglyMeasurable ?_
    filter_upwards with x
    obtain ⟨hl,hu⟩ := hR x
    have hlo := Real.log_le_log hq hl
    have hhi := Real.log_le_log (hq.trans_le hl) hu
    rw [Function.comp_apply,Real.norm_eq_abs,abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hlo),
      hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hConc : ConcaveOn ℝ (Set.Icc q M) Real.log := by
    have hc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
    exact hc.subset (fun _ hx => hq.trans_le hx.1) (convex_Icc _ _)
  have hcont : ContinuousOn Real.log (Set.Icc q M) :=
    Real.continuousOn_log.mono (fun _ hx => ne_of_gt (hq.trans_le hx.1))
  have hJ := hConc.le_map_set_average hcont isClosed_Icc hAct₀ (measure_ne_top _ _) (ae_of_all _ hR) hfi hgi
  have hInt : (∫ x, mass x ∂μ) = t^2*q+t^8*(∑ f ∈ alts, w f) := by
    change (∫ x, q+∑ f ∈ alts, (prioritiesBelow (required f) t).indicator (fun _ => w f) x ∂μ) = _
    rw [integral_add (integrable_const q) (integrable_finsetSum _ (fun f _ => hf f)),
      integral_const,hμ,smul_eq_mul,integral_finsetSum _ (fun f _ => hf f),Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro f hf'
    exact priority_alternative_mass A (required f) hA (hreq f hf').1 (hreq f hf').2 ht.le ht₁ (w f)
  rw [setAverage_eq,setAverage_eq,hActR,smul_eq_mul,smul_eq_mul] at hJ
  change (t^2)⁻¹ * (∫ x, Real.log (mass x) ∂μ) ≤ Real.log ((t^2)⁻¹*(∫ x, mass x ∂μ)) at hJ
  rw [hInt,show (t^2)⁻¹*(t^2*q+t^8*(∑ f ∈ alts, w f)) = q+t^6*(∑ f ∈ alts, w f) by
    field_simp [ht.ne'] <;> ring] at hJ
  have h := mul_le_mul_of_nonneg_left hJ (show 0 ≤ t^2 by positivity)
  change (∫ x, Real.log (mass x) ∂μ) ≤ _
  rwa [mul_inv_cancel_left₀ (pow_ne_zero 2 ht.ne')] at h

end
end DLP.R10

#print axioms DLP.R10.conditional_priority_log_mass
