module

public import R10PriorityProductMeasure
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace DLP.R10
open MeasureTheory Set

noncomputable section
open Classical

private instance : NullSingletonClass unitPriority := by
  unfold unitPriority
  infer_instance

/-- Split the product law into the coordinate being exposed and the
priority coordinates of the remaining edges. -/
def prioritySections {E : Type*} (e : E) :
    (({g : E // g ≠ e} → ℝ) × ℝ) ≃ᵐ (E → ℝ) :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option {g : E // g ≠ e} => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : E => ℝ) (Equiv.optionSubtypeNe e))

@[simp] theorem prioritySections_same {E : Type*} (e : E) (x : {g : E // g ≠ e} → ℝ) (t : ℝ) :
    prioritySections e (x,t) e = t := by
  simp [prioritySections,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
  rfl

@[simp] theorem prioritySections_other {E : Type*} (e : E) (x : {g : E // g ≠ e} → ℝ) (t : ℝ)
    (g : {g : E // g ≠ e}) : prioritySections e (x,t) g = x g := by
  have h := Equiv.optionSubtypeNe_symm_of_ne g.property
  simp [prioritySections,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast,h]
  rfl

theorem measurePreserving_prioritySections {E : Type*} [Fintype E] (e : E) :
    MeasurePreserving (prioritySections e)
      ((priorityLaw {g : E // g ≠ e}).prod unitPriority) (priorityLaw E) := by
  have h : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd
        (fun _ : Option {g : E // g ≠ e} => ℝ)).symm
      ((priorityLaw {g : E // g ≠ e}).prod unitPriority)
      (priorityLaw (Option {g : E // g ≠ e})) :=
    ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable,
      Measure.pi_map_piOptionEquivProd (fun _ => unitPriority)⟩
  exact (measurePreserving_piCongrLeft (fun _ : E => unitPriority)
    (Equiv.optionSubtypeNe e)).comp h

theorem integral_priority_sections {E : Type*} [Fintype E] (e : E) (f : (E → ℝ) → ℝ)
    (hf : Integrable f (priorityLaw E)) :
    (∫ x, f x ∂priorityLaw E) =
      ∫ t, ∫ y, f (prioritySections e (y,t)) ∂priorityLaw {g : E // g ≠ e} ∂unitPriority := by
  have h := measurePreserving_prioritySections e
  rw [← h.integral_comp' f]
  letI : IsProbabilityMeasure (priorityLaw {g : E // g ≠ e}) := by unfold priorityLaw; infer_instance
  exact integral_prod_symm _ ((h.integrable_comp_emb (prioritySections e).measurableEmbedding).2 hf)

theorem priority_ae_injective {E : Type*} [Fintype E] :
    ∀ᵐ x ∂priorityLaw E, Function.Injective x := by
  have hpair (i j : E) (hne : i ≠ j) : ∀ᵐ x ∂priorityLaw E, x i ≠ x j := by
    have h := measurePreserving_prioritySections i
    rw [← h.map_eq]
    have hs : MeasurableSet {x : E → ℝ | x i ≠ x j} :=
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
    apply (ae_map_iff (p := fun x : E → ℝ => x i ≠ x j) h.measurable.aemeasurable hs).2
    change ∀ᵐ p ∂(priorityLaw {g : E // g ≠ i}).prod unitPriority,
      prioritySections i p i ≠ prioritySections i p j
    -- The split coordinate has an atomless law even after fixing the other coordinates.
    simp only [show ∀ p : ({g : E // g ≠ i} → ℝ) × ℝ,
        prioritySections i p i = p.2 from fun ⟨_,_⟩ => prioritySections_same _ _ _,
      show ∀ p : ({g : E // g ≠ i} → ℝ) × ℝ,
        prioritySections i p j = p.1 ⟨j,hne.symm⟩ from fun ⟨y,t⟩ => prioritySections_other i y t ⟨j,hne.symm⟩]
    let g : {g : E // g ≠ i} := ⟨j,hne.symm⟩
    letI : IsProbabilityMeasure (priorityLaw {g : E // g ≠ i}) := by unfold priorityLaw; infer_instance
    have hs' : MeasurableSet {p : ({g : E // g ≠ i} → ℝ) × ℝ | p.2 ≠ p.1 g} :=
      (measurableSet_eq_fun measurable_snd ((measurable_pi_apply g).comp measurable_fst)).compl
    exact (Measure.ae_prod_iff_ae_ae hs').mpr
      (ae_of_all _ fun y => Measure.ae_ne unitPriority (y g))
  have h (i j : E) : ∀ᵐ x ∂priorityLaw E, x i = x j → i = j := by
    by_cases he : i = j
    · exact ae_of_all _ fun _ _ => he
    · filter_upwards [hpair i j he] with x hx heq using False.elim (hx heq)
  exact (ae_all_iff.2 fun i => ae_all_iff.2 (h i))

/-- Reverse real priorities become the ascending natural keys expected
by the weighted reveal theorem. -/
def priorityKey {E : Type*} [Fintype E] (x : E → ℝ) (i : E) : ℕ :=
  (Finset.univ.filter fun j => x i < x j).card

theorem priorityKey_le_iff {E : Type*} [Fintype E] {x : E → ℝ}
    (i j : E) :
    priorityKey x i ≤ priorityKey x j ↔ x j ≤ x i := by
  have hmono (k l : E) (hkl : x l ≤ x k) :
      (Finset.univ.filter fun a => x k < x a) ⊆ (Finset.univ.filter fun a => x l < x a) :=
    fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkl.trans_lt (Finset.mem_filter.mp ha).2⟩
  refine ⟨fun h => ?_,fun h => Finset.card_le_card (hmono i j h)⟩
  by_contra! hlt
  have hsub := hmono j i hlt.le
  have hnot : ¬ (Finset.univ.filter fun a => x i < x a) ⊆ (Finset.univ.filter fun a => x j < x a) := by
    intro hs
    have hj := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hlt⟩)
    exact (lt_irrefl _) (Finset.mem_filter.mp hj).2
  exact (not_lt_of_ge h) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => hnot he.symm.subset⟩))

theorem priorityKey_injective {E : Type*} [Fintype E] {x : E → ℝ}
    (hx : Function.Injective x) : Function.Injective (priorityKey x) := by
  intro i j h
  exact hx (le_antisymm ((priorityKey_le_iff (x := x) j i).mp h.ge) ((priorityKey_le_iff (x := x) i j).mp h.le))

end
end DLP.R10

#print axioms DLP.R10.integral_priority_sections
#print axioms DLP.R10.priority_ae_injective


#print axioms DLP.R10.priorityKey_le_iff
#print axioms DLP.R10.priorityKey_injective
