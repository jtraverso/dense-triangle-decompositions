module

public import R10HostPriorityTests
public import R10AveragedPriorityLog
public import R10UpperPriorityScalar

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle MeasureTheory

noncomputable section
open Classical

variable {V A : Type*} [Fintype V] {H : Host V A} {types : Set (Multiset A)}

set_option maxHeartbeats 1200000 in
/-- The expected active log-reference at a physical host edge. The
comparison uses only candidate faces through the edge and their unit
load. -/
theorem expected_host_active_log (P : HostDecomposition H types) (e : Sym2 V)
    (howner : edgeOwner P e ∈ P.val) (he : e ∈ triEdges (edgeOwner P e))
    (w : Finset V → ℝ) (hw : ∀ T, 0 ≤ w T)
    (hq : 0 < w (edgeOwner P e))
    (hload : (∑ T ∈ univ.filter (fun T : Finset V => IsAllowed H types T ∧ e ∈ triEdges T), w T) ≤ 1) :
    let g := fun x : Sym2 V → ℝ =>
      if firstOwnerEdge P (priorityKey x) e then
        Real.log (∑ T ∈ candidatesAt P (priorityKey x) e, w T) else 0
    Integrable g (priorityLaw (Sym2 V)) ∧
      (∫ x, g x ∂priorityLaw (Sym2 V)) ≤
        (-2+Real.pi*Real.sqrt (w (edgeOwner P e)))/3 := by
  intro g
  let T₀ := edgeOwner P e
  let q := w T₀
  let S := univ.filter (fun T : Finset V => IsAllowed H types T ∧ e ∈ triEdges T ∧ T ≠ T₀)
  let C := remainingCoordinates e ((triEdges T₀).erase e)
  let R := fun T => remainingCoordinates e (requiredOwnerEdges P e T)
  let E := {a : Sym2 V // a ≠ e}
  let ν := (priorityLaw {a : Sym2 V // a ≠ e}).prod unitPriority
  let μ := priorityLaw (Sym2 V)
  let sec := prioritySections e
  let mass := fun (t : ℝ) (y : E → ℝ) =>
    q+∑ T ∈ S, (prioritiesBelow (R T) t).indicator (fun _ => w T) y
  let G := fun p : (E → ℝ) × ℝ =>
    (prioritiesBelow C p.2).indicator (fun y => Real.log (mass p.2 y)) p.1
  obtain ⟨hC,hR,hTests⟩ := host_priority_tests P e howner he
  have hW : 0 ≤ ∑ T ∈ S, w T := sum_nonneg (fun T _ => hw T)
  have hW₁ : (∑ T ∈ S, w T) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (fun T hT =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hT).2.1,(mem_filter.mp hT).2.2.1⟩)
      (fun T _ _ => hw T)).trans hload
  have hAvg := averaged_priority_log_mass C S R w q hq hC (fun T _ => hw T) hR
  have hSec : MeasurePreserving sec ν μ := by
    unfold sec ν μ
    convert (measurePreserving_prioritySections e) using 3 <;> first | rfl | exact Subsingleton.elim _ _
  have hNonneg : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i := by
    refine ae_all_iff.2 fun i => ?_
    have h : ∀ᵐ t ∂unitPriority, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    exact ((measurePreserving_eval (fun _ : Sym2 V => unitPriority) i).quasiMeasurePreserving.ae
      (h.mono fun _ ht => ht.1))
  have hAE : (fun p => g (sec p)) =ᵐ[ν] G := by
    filter_upwards [hSec.quasiMeasurePreserving.ae hNonneg] with p hp
    obtain ⟨y,t⟩ := p
    have hy (i : E) : 0 ≤ y i := by
      have hh := hp i.val
      change 0 ≤ prioritySections e (y,t) i.val at hh
      rw [prioritySections_other] at hh
      exact hh
    obtain ⟨ha,hav⟩ := hTests y t hy
    let k := priorityKey (sec (y,t))
    change (if firstOwnerEdge P k e then Real.log (∑ T ∈ candidatesAt P k e, w T) else 0) =
      (prioritiesBelow C t).indicator (fun z => Real.log (mass t z)) y
    by_cases hAct : firstOwnerEdge P k e
    · rw [if_pos hAct,Set.indicator_of_mem (ha.mp hAct)]
      congr 1
      have hOwner : T₀ ∈ candidatesAt P k e := by
        refine mem_filter.mpr ⟨mem_univ _,P.property.1 _ howner,he,?_⟩
        intro f hf i hi
        have hmem := P.property.subset howner (mem_of_mem_erase hf)
        have hOwnData : edgeOwner P f ∈ P.val ∧ f ∈ triEdges (edgeOwner P f) := by
          simpa only [edgeOwner,dif_pos hmem] using Classical.choose_spec (P.property.exists_mem hmem)
        have hOwn := P.property.unique hOwnData.1 howner hOwnData.2 (mem_of_mem_erase hf)
        exact hAct i (hOwn ▸ hi)
      let live := S.filter fun T => y ∈ prioritiesBelow (R T) t
      have hEq : candidatesAt P k e = insert T₀ live := by
        ext T
        by_cases hT : T = T₀
        · subst T
          simp [hOwner]
        · rw [mem_insert,or_iff_right hT]
          constructor
          · intro h
            have hS : T ∈ S := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1,hT⟩
            exact mem_filter.mpr ⟨hS,(hav T hS).mp h⟩
          · intro h
            exact (hav T (mem_filter.mp h).1).mpr (mem_filter.mp h).2
      have hNo : T₀ ∉ live := fun ht => (mem_filter.mp (mem_filter.mp ht).1).2.2.2 rfl
      rw [hEq,sum_insert hNo]
      congr 1
      rw [show live = S.filter (fun T => y ∈ prioritiesBelow (R T) t) from rfl,sum_filter]
      exact sum_congr rfl fun T _ => by
        by_cases hT : y ∈ prioritiesBelow (R T) t <;> simp [hT]
    · rw [if_neg hAct,Set.indicator_of_notMem (fun hb => hAct (ha.mpr hb))]
  have hI : Integrable g μ := (hSec.integrable_comp_emb sec.measurableEmbedding).mp
    (hAvg.1.congr hAE.symm)
  refine ⟨hI,?_⟩
  rw [← hSec.integral_comp' g,integral_congr_ae hAE]
  exact hAvg.2.trans (upper_priority_scalar_bound hq hW hW₁)

end
end DLP.R10

#print axioms DLP.R10.expected_host_active_log
