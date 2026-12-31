module

public import R10StarLogBudget

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

def averageIncidentPotential (C : Complex V) (p : UnorderedEdge C → ℝ) (u : V) : ℝ :=
  (∑ v ∈ C.nbrs u, |physicalPotential C p u v|)/C.order

theorem average_incident_potential_nonneg (C : Complex V) (p : UnorderedEdge C → ℝ)
    (u : V) : 0 ≤ averageIncidentPotential C p u := by
  unfold averageIncidentPotential
  exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (C.order_pos u).le

theorem order_mul_sum_average_incident (C : Complex V) (p : UnorderedEdge C → ℝ)
    (u : V) :
    C.order*(∑ v, averageIncidentPotential C p v) = 2*(∑ e, |p e|) := by
  rw [mul_sum]
  calc
    _ = ∑ a, ∑ b ∈ C.nbrs a, |physicalPotential C p a b| := by
      apply sum_congr rfl
      intro a _
      rw [averageIncidentPotential,mul_comm,div_mul_cancel₀ _ (C.order_pos u).ne']
    _ = _ := sum_incident_potential_budget C p

/-- The R10 star logarithmic budget with the global potential mass made
explicit. The constant is uniform whenever that mass is O(order²). -/
theorem physical_local_log_budget (C : Complex V) {d₁ d₂ K : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁/OptimizedAnalytic.alpha+d₂/OptimizedAnalytic.beta ≤ 1)
    (seed m : Face C → ℝ) (p : UnorderedEdge C → ℝ) (hK : 1 ≤ K)
    (hs : ∀ t, 1/K ≤ seed t ∧ seed t ≤ K) (hm : ∀ t, 0 < m t)
    (hsLoad : ∀ e, ∑ t, unorderedMatrix C e t*seed t = C.order)
    (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e) (u : V) :
    (∑ t ∈ faceStar C u, |Real.log (m t)|) ≤
      K*((Real.log K+4)*(C.order^2/2)+K*(17*(∑ e, |p e|)))+
        (Real.log K+2)*(C.order^2/2) := by
  let s := averageIncidentPotential C p
  let q := starReference C u s p m
  let S := faceStar C u
  have hu := C.order_pos u
  have hdeg : C.degree u ≤ C.order := by
    unfold Complex.degree Complex.order
    exact_mod_cast card_le_univ (C.nbrs u)
  have hprod : C.degree u*C.order/2 ≤ C.order^2/2 := by
    have h := mul_le_mul_of_nonneg_right hdeg hu.le
    nlinarith only [h]
  have hsize : (Fintype.card (↥S) : ℝ) ≤ C.order^2/2 := by
    rw [Fintype.card_coe]
    have h := star_card_le_normalized_budget C u
    rw [incident_indicator_sum C u] at h
    exact h.trans hprod
  have hmass (w : Face C → ℝ) (hw : ∀ e, ∑ t, unorderedMatrix C e t*w t = C.order) :
      (∑ t : ↥S, w t.val) ≤ C.order^2/2 := by
    calc
      _ = ∑ t ∈ S, w t := by simpa only [attach_eq_univ] using (sum_attach S w)
      _ = C.degree u*C.order/2 := by
        change (∑ t ∈ faceStar C u, w t) = _
        rw [normalized_star_mass C u w hw,incident_indicator_sum C u]
      _ ≤ _ := hprod
  have hs' (v : V) : 0 ≤ s v := average_incident_potential_nonneg C p v
  have hstar (v : V) : (∑ a ∈ C.nbrs v, |physicalPotential C p v a|) ≤ C.order*s v := by
    dsimp [s,averageIncidentPotential]
    rw [mul_comm,div_mul_cancel₀ _ (C.order_pos v).ne']
  have hpu (a b : V) (hab : C.graph.Adj a b) :
      physicalPotential C p a b ≤ Real.log 4+8*(s a+s b) :=
    physical_potential_le_of_star_bounds C hC h₂ hregion m p hm hmLoad hg a b hab
      (hs' a) (hs' b) (hstar a) (hstar b)
  have hq (t : ↥S) : 0 < q t.val ∧ q t.val ≤ 4 := by
    refine ⟨mul_pos (hm _) (Real.exp_pos _),?_⟩
    obtain ⟨a,b,hT,hf⟩ := star_face_vertices C u t.val t.property
    have hval : t.val = (⟨{u,a,b},hT⟩ : Face C) := Subtype.ext hf
    rw [hval]
    exact star_reference_le_four C u s p m hm hg hpu hT
  have hlog : (∑ t : ↥S, max 0 (-Real.log (q t.val))) ≤ 17*(∑ e, |p e|) := by
    have h := star_reference_negative_log_budget C u s p m hs' hm hg
    change (∑ t ∈ S.attach, max 0 (-Real.log (q t.val))) ≤
      (∑ e, |p e|)+8*C.order*(∑ v, s v) at h
    have htotal := order_mul_sum_average_incident C p u
    change C.order*(∑ v, s v) = 2*(∑ e, |p e|) at htotal
    rw [attach_eq_univ,mul_assoc,htotal] at h
    nlinarith only [h]
  have hsPos (t : Face C) : 0 < seed t :=
    (by positivity : 0 < 1/K).trans_le (hs t).1
  have hkl :
      (∑ t : ↥S, generalizedKL (seed t.val) (m t.val)) ≤
        ∑ t : ↥S, generalizedKL (seed t.val) (q t.val) := by
    have h := physical_star_KL C u seed m (fun e => starReplacement u s e.val-p e)
      hsPos hm (fun e => (hsLoad e).trans (hmLoad e).symm)
    change (∑ t ∈ S, generalizedKL (seed t) (m t)) ≤
      ∑ t ∈ S, generalizedKL (seed t) (q t) at h
    simpa only [← sum_attach S (fun t => generalizedKL (seed t) (m t)),
      ← sum_attach S (fun t => generalizedKL (seed t) (q t)),attach_eq_univ] using h
  have h := local_absolute_log_budget
    (fun t : ↥S => seed t.val) (fun t : ↥S => m t.val) (fun t : ↥S => q t.val) hK
    (fun t => hs t.val) (fun t => hm t.val) hq hsize (hmass seed hsLoad) (hmass m hmLoad) hlog hkl
  calc
    _ = ∑ t : ↥S, |Real.log (m t.val)| := by
      symm
      simpa only [attach_eq_univ] using sum_attach S (fun t => |Real.log (m t)|)
    _ ≤ _ := h

end
end DLP.R10

#print axioms DLP.R10.physical_local_log_budget
