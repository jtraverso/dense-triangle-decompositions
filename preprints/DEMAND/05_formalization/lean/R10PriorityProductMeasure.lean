module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace DLP.R10
open Finset MeasureTheory Set
open scoped ENNReal

noncomputable section
open Classical

/-- The uniform probability measure used for each independent
priority coordinate in the weighted exposure proof. -/
def unitPriority : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unitPriority := by
  constructor
  rw [unitPriority,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

def priorityLaw (E : Type*) [Fintype E] : Measure (E → ℝ) :=
  Measure.pi (fun _ : E => unitPriority)

/-- Specified coordinates are at most the fixed priority t. -/
def prioritiesBelow {E : Type*} (S : Finset E) (t : ℝ) : Set (E → ℝ) :=
  (S : Set E).pi (fun _ => Set.Icc 0 t)

theorem measurableSet_prioritiesBelow {E : Type*} [Fintype E] (S : Finset E) (t : ℝ) :
    MeasurableSet (prioritiesBelow S t) :=
  MeasurableSet.pi (Finset.finite_toSet S).countable (fun _ _ => measurableSet_Icc)

/-- An independent threshold test on k coordinates has probability
t^k under the product of uniform priorities. -/
theorem priority_below_probability {E : Type*} [Fintype E] (S : Finset E) {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    priorityLaw E (prioritiesBelow S t) = ENNReal.ofReal (t^S.card) := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right ht₁
  have hunit : unitPriority (Set.Icc 0 t) = ENNReal.ofReal t := by
    rw [unitPriority,Measure.restrict_apply measurableSet_Icc,Set.inter_eq_left.mpr hsub,
      Real.volume_Icc,sub_zero]
  rw [priorityLaw,prioritiesBelow,Measure.pi_pi_finset]
  simp only [hunit,Finset.prod_const,← ENNReal.ofReal_pow ht₀]

theorem prioritiesBelow_union {E : Type*} (S T : Finset E) (t : ℝ) :
    prioritiesBelow (S ∪ T) t = prioritiesBelow S t ∩ prioritiesBelow T t := by
  ext x
  simp only [prioritiesBelow,Set.mem_pi,Set.mem_inter_iff,Finset.mem_coe,Finset.mem_union]
  constructor
  · exact fun h => ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩
  · exact fun ⟨h,k⟩ i hi => hi.elim (h i) (k i)

/-- After fixing the priority of the revealed edge, an alternative
uses six coordinates disjoint from the two active coordinates. The
integral of its weighted indicator over the active event is t^8*w. -/
theorem priority_alternative_mass {E : Type*} [Fintype E] (A S : Finset E)
    (hA : A.card = 2) (hS : S.card = 6) (hdis : Disjoint A S)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (w : ℝ) :
    ∫ x in prioritiesBelow A t,
      (prioritiesBelow S t).indicator (fun _ => w) x ∂priorityLaw E = t^8*w := by
  rw [integral_indicator_const _ (measurableSet_prioritiesBelow S t),measureReal_restrict_apply
    (measurableSet_prioritiesBelow S t),inter_comm,← prioritiesBelow_union]
  change (priorityLaw E (prioritiesBelow (A ∪ S) t)).toReal • w = _
  rw [priority_below_probability _ ht₀ ht₁,card_union_of_disjoint hdis,hA,hS,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

end
end DLP.R10

#print axioms DLP.R10.priority_below_probability
#print axioms DLP.R10.priority_alternative_mass
