module

public import R10HostExpectedReference

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle MeasureTheory

noncomputable section
open Classical

variable {V A : Type*} [Fintype V]

set_option maxHeartbeats 1600000 in
/-- Average the weighted entropy chain over all real priority orders.
The finite Gibbs score is common to the designs in the fiber. -/
theorem host_log_count_upper (H : Host V A) (types : Set (Multiset A))
    (S : Finset (HostDecomposition H types)) (hS : S.Nonempty)
    (w : Finset V → ℝ) (hw : ∀ T, 0 ≤ w T)
    {Q score : ℝ}
    (hcap : ∀ P ∈ S, ∀ T ∈ P.val, 0 < w T ∧ w T ≤ Q)
    (hload : ∀ e ∈ edges H,
      (∑ T ∈ univ.filter (fun T : Finset V => IsAllowed H types T ∧ e ∈ triEdges T), w T) ≤ 1)
    (hscore : ∀ P ∈ S, ∑ T ∈ P.val, Real.log (w T) = score) :
    Real.log S.card + score ≤ (edges H).card*((-2+Real.pi*Real.sqrt Q)/3) := by
  let μ := priorityLaw (Sym2 V)
  letI : IsProbabilityMeasure μ := by unfold μ priorityLaw; infer_instance
  let f (P : HostDecomposition H types) (e : Sym2 V) (x : Sym2 V → ℝ) :=
    if firstOwnerEdge P (priorityKey x) e then
      Real.log (∑ T ∈ candidatesAt P (priorityKey x) e, w T) else 0
  let M := (-2+Real.pi*Real.sqrt Q)/3
  have hAverage (P : HostDecomposition H types) (hP : P ∈ S) (e : Sym2 V) (he : e ∈ edges H) :
      Integrable (f P e) μ ∧ (∫ x, f P e x ∂μ) ≤ M := by
    have howner : edgeOwner P e ∈ P.val ∧ e ∈ triEdges (edgeOwner P e) := by
      simpa only [edgeOwner,dif_pos he] using Classical.choose_spec (P.property.exists_mem he)
    obtain ⟨hpos,hq⟩ := hcap P hP _ howner.1
    obtain ⟨hi,hh⟩ := expected_host_active_log P e howner.1 howner.2 w hw hpos (hload e he)
    refine ⟨hi,hh.trans ?_⟩
    unfold M
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq)
      (show 0 ≤ Real.pi from by positivity)
    linarith only [h]
  have hPoint : ∀ᵐ x ∂μ, (S.card : ℝ)*(Real.log S.card+score) ≤
      ∑ P ∈ S, ∑ e ∈ edges H, f P e x := by
    filter_upwards [priority_ae_injective (E := Sym2 V)] with x hx
    have hkey : Set.InjOn (priorityKey x) (edges H) := (priorityKey_injective hx).injOn
    have h := host_weighted_reveal_bound H types S hS (priorityKey x) hkey w hw
      (fun P hP T hT => (hcap P hP T hT).1)
    have hf (P : HostDecomposition H types) (hP : P ∈ S) :
        (∑ e ∈ edges H, if firstOwnerEdge P (priorityKey x) e then
          Real.log (∑ T ∈ candidatesAt P (priorityKey x) e, w T) -
            Real.log (w (edgeOwner P e)) else 0) = (∑ e ∈ edges H, f P e x)-score := by
      rw [← hscore P hP,← host_active_reference_score P (priorityKey x) hkey w,← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by
        by_cases ha : firstOwnerEdge P (priorityKey x) e <;> simp [f,ha]
    rw [sum_congr rfl hf,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    linarith only [h]
  have hi (P : HostDecomposition H types) (hP : P ∈ S) :
      Integrable (fun x => ∑ e ∈ edges H, f P e x) μ :=
    integrable_finsetSum _ (fun e he => (hAverage P hP e he).1)
  have hb := integral_mono_ae (integrable_const ((S.card : ℝ)*(Real.log S.card+score)))
    (integrable_finsetSum _ hi) hPoint
  rw [integral_finsetSum _ hi] at hb
  have hInt (P : HostDecomposition H types) (hP : P ∈ S) :
      (∫ x, ∑ e ∈ edges H, f P e x ∂μ) ≤ (edges H).card*M := by
    rw [integral_finsetSum _ (fun e he => (hAverage P hP e he).1)]
    exact (sum_le_sum fun e he => (hAverage P hP e he).2).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
  have hTot := (sum_le_sum hInt)
  rw [sum_const,nsmul_eq_mul] at hTot
  have hcon : (∫ _ : Sym2 V → ℝ, (S.card : ℝ)*(Real.log S.card+score) ∂μ) =
      (S.card : ℝ)*(Real.log S.card+score) := by simp
  rw [hcon] at hb
  exact le_of_mul_le_mul_left (hb.trans hTot) (by exact_mod_cast hS.card_pos)

end
end DLP.R10

#print axioms DLP.R10.host_log_count_upper
