module

public import R10DeletionMass

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- The change of normalized entropy is bounded by removed potentials,
removed mass, and the quadratic cost of the feasible repair. -/
theorem physical_deletion_entropy_bound (C J : Complex V) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (hn : 0 < C.order)
    (w : Face C → ℝ) (p : UnorderedEdge C → ℝ) (y ψ : Face J → ℝ)
    {a δ η P : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hw : ∀ t, a ≤ w t) (hp : ∀ e, |p e| ≤ P)
    (hg : ∀ t, Real.log (C.order*w t) = ∑ e, unorderedMatrix C e t*p e)
    (hwload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1)
    (hyload : ∀ e, ∑ t, unorderedMatrix J e t*y t = 1)
    (hψload : ∀ e, ∑ t, unorderedMatrix J e t*ψ t = 1)
    (hdef : ∀ e, 1-(∑ t, unorderedMatrix J e t*restrictFaceWeights hF w t) ≤ η)
    (hy : ∀ t, 0 < y t) (hψ : ∀ t, 0 < ψ t)
    (hscore : (∑ t, Real.negMulLog (ψ t)) ≤ ∑ t, Real.negMulLog (y t))
    (hrepair : ∀ t, |ψ t-restrictFaceWeights hF w t| ≤ δ) :
    let x := extendFaceWeights C J y
    let D := univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)
    |(∑ t, (Real.negMulLog (x t)-x t*Real.log C.order))-
        (∑ t, (Real.negMulLog (w t)-w t*Real.log C.order))| ≤
      (P+2/3)*(D.card : ℝ)+(Fintype.card (UnorderedEdge C) : ℝ)*η/3+
        (Fintype.card (Face J) : ℝ)*(δ^2/a) := by
  let x := extendFaceWeights C J y
  let D := univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)
  let m := restrictFaceWeights hF w
  have hwpos (t : Face C) := ha.trans_le (hw t)
  have hm (t : Face J) : a ≤ m t := hw ⟨t.val,hF t.property⟩
  let q (e : UnorderedEdge C) := p e-Real.log C.order/3
  have hq (t : Face C) : Real.log (w t) = ∑ e, unorderedMatrix C e t*q e := by
    have hh := hg t
    rw [Real.log_mul hn.ne' (hwpos t).ne'] at hh
    simp only [q,mul_sub,sum_sub_distrib,← sum_mul,unordered_column_sum]
    linarith only [hh]
  obtain ⟨r,hr⟩ := restrict_gibbs_potential C J hG hF w q hq
  have mass (z : Face J → ℝ) (hz : ∀ e, ∑ t, unorderedMatrix J e t*z t = 1) :
      (∑ t, z t) = (Fintype.card (UnorderedEdge J) : ℝ)/3 := by
    have h := incidence_pairing (unorderedMatrix J) z (fun _ => 1)
    simp only [mul_one,hz,unordered_column_sum,sum_const,card_univ,
      nsmul_eq_mul,← sum_mul] at h
    linarith only [h]
  have hKL := (entropy_le_iff_KL_le_on_fiber (unorderedMatrix J) m ψ y r
    (fun t => ha.trans_le (hm t)) hr (fun e => (hψload e).trans (hyload e).symm)
    ((mass ψ hψload).trans (mass y hyload).symm)).mp hscore
  have hrepairKL (t : Face J) : generalizedKL (ψ t) (m t) ≤ δ^2/a := calc
    _ ≤ (ψ t-m t)^2/m t := generalizedKL_le_sq_div (hψ t) (ha.trans_le (hm t))
    _ ≤ δ^2/m t := by
      apply div_le_div_of_nonneg_right _ (ha.trans_le (hm t)).le
      have habs : |ψ t-m t| ≤ δ := hrepair t
      have hs := mul_le_mul habs habs (abs_nonneg _) hδ
      rwa [← sq,sq_abs,← sq] at hs
    _ ≤ δ^2/a := div_le_div_of_nonneg_left (sq_nonneg _) ha (hm t)
  have hrepairSum : (∑ t, generalizedKL (ψ t) (m t)) ≤ (Fintype.card (Face J) : ℝ)*(δ^2/a) := by
    simpa [nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset (Face J))) (fun t _ => hrepairKL t))
  have hdiff : (∑ t, w t)-(∑ t, x t) = (D.card : ℝ)/3 := by
    have h := incidence_pairing (unorderedMatrix C) (fun t => w t-x t) (fun _ => 1)
    simp only [mul_one,one_mul,mul_sub,sum_sub_distrib,hwload,unordered_column_sum,
      ← sum_mul,x,deletion_zero_extension_load C J hF y hyload] at h
    have hd : (∑ e : UnorderedEdge C, ((1 : ℝ) - (if e.val ∈ J.graph.edgeFinset then 1 else 0))) =
        (D.card : ℝ) := calc
      _ = ∑ _ ∈ D, (1 : ℝ) := by
        rw [sum_filter]
        exact sum_congr rfl (fun e _ => by
          by_cases he : e.val ∈ J.graph.edgeFinset
          · simp only [ite_eq_left he,ite_eq_right (not_not_intro he),sub_self]
          · simp only [ite_eq_right he,ite_eq_left he,sub_zero])
      _ = _ := by simp
    rw [sum_sub_distrib] at hd
    rw [hd] at h
    linarith only [h]
  have hpot : |∑ e ∈ D, p e| ≤ (D.card : ℝ)*P := calc
    _ ≤ ∑ e ∈ D, |p e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ D, P := sum_le_sum (fun e _ => hp e)
    _ = _ := by simp [nsmul_eq_mul]
  have hlost := deleted_face_mass_bound C J hF w hwload hη hdef
  have hsplit := zero_extension_KL_split C J hF w y
  have hkl₀ : 0 ≤ ∑ t, generalizedKL (x t) (w t) := by
    apply sum_nonneg
    intro t _
    by_cases ht : t.val ∈ J.faces
    · rw [show x t = y ⟨t.val,ht⟩ by simp [x,extendFaceWeights,ht]]
      exact generalizedKL_nonneg (hy _) (hwpos t)
    · simpa [x,extendFaceWeights,ht,generalizedKL] using (hwpos t).le
  have hidentity := deletion_normalized_entropy_difference C J hF hn w p y hwpos hg hwload hyload
  have hcard : 0 ≤ (D.card : ℝ) := by positivity
  have htotal : (∑ t, generalizedKL (x t) (w t)) ≤
      ((D.card : ℝ)+(Fintype.card (UnorderedEdge C) : ℝ)*η)/3+
        (Fintype.card (Face J) : ℝ)*(δ^2/a) := by
    change (∑ t, generalizedKL (x t) (w t)) = _ at hsplit
    change _ ≤ ((D.card : ℝ)+(Fintype.card (UnorderedEdge C) : ℝ)*η)/3 at hlost
    linarith only [hsplit,hlost,hKL,hrepairSum]
  dsimp only at hidentity ⊢
  rw [hidentity]
  change |(∑ e ∈ D, p e)+((∑ t, w t)-(∑ t, x t))-
      (∑ t, generalizedKL (x t) (w t))| ≤ _
  rw [hdiff]
  obtain ⟨hpotlo,hpothi⟩ := abs_le.mp hpot
  apply abs_le.mpr
  constructor <;> linarith only [hpotlo,hpothi,hkl₀,htotal,hcard,hη,
    mul_nonneg (show 0 ≤ (Fintype.card (UnorderedEdge C) : ℝ) by positivity) hη,
    mul_nonneg (show 0 ≤ (Fintype.card (Face J) : ℝ) by positivity)
      (div_nonneg (sq_nonneg δ) ha.le)]

end
end DLP.R10

#print axioms DLP.R10.physical_deletion_entropy_bound
