module

public import R10DeletionLoadDefect
public import R10HostBudgets
public import R10OptimizerStability

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- The surviving faces retain the old Gibbs log weights evaluated with
the old potentials on surviving edges. The loads may change. -/
theorem restrict_gibbs_potential (C J : Complex V) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (w : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hg : ∀ t, Real.log (w t) = ∑ e, unorderedMatrix C e t*p e) :
    ∃ q : UnorderedEdge J → ℝ, ∀ t,
      Real.log (restrictFaceWeights hF w t) = ∑ e, unorderedMatrix J e t*q e := by
  let q (e : UnorderedEdge J) : ℝ :=
    p ⟨e.val, (edgeFinset_mono hG) e.property⟩
  refine ⟨q,?_⟩
  rintro ⟨T,hT⟩
  obtain ⟨u,v,z,_,_,_,rfl⟩ := card_eq_three.mp (J.face_valid T hT).card_eq
  have hJ : J.Tri u v z := hT
  have hC : C.Tri u v z := hF hT
  change Real.log (w ⟨{u,v,z},hC⟩) =
    ∑ e, unorderedMatrix J e ⟨{u,v,z},hJ⟩*q e
  rw [hg,face_potential_sum C p hC,face_potential_sum J q hJ]
  obtain ⟨huv,huz,hvz⟩ := J.tri_adj hJ
  simp only [physicalPotential,dite_eq_left huv,dite_eq_left huz,dite_eq_left hvz,
    dite_eq_left (hG huv),dite_eq_left (hG huz),dite_eq_left (hG hvz),q]

/-- Specialize the quadratic estimate to physical edges and surviving
faces, with unit load automatically supplying the common mass. -/
theorem physical_squared_optimizer_change_le (C J : Complex V) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (w : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hg : ∀ t, Real.log (w t) = ∑ e, unorderedMatrix C e t*p e)
    (ψ y : Face J → ℝ) {a B δ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hw : ∀ t, a ≤ w t ∧ w t ≤ B) (hψ : ∀ t, 0 < ψ t)
    (hy : ∀ t, 0 < y t ∧ y t ≤ B)
    (hψload : ∀ e, ∑ t, unorderedMatrix J e t*ψ t = 1)
    (hyload : ∀ e, ∑ t, unorderedMatrix J e t*y t = 1)
    (hscore : (∑ t, Real.negMulLog (ψ t)) ≤ ∑ t, Real.negMulLog (y t))
    (hrepair : ∀ t, |ψ t-restrictFaceWeights hF w t| ≤ δ) :
    (∑ t, (y t-restrictFaceWeights hF w t)^2) ≤
      (4*B)*((Fintype.card (Face J) : ℝ)*(δ^2/a)) := by
  obtain ⟨q,hq⟩ := restrict_gibbs_potential C J hG hF w p hg
  have hmass (z : Face J → ℝ) (hz : ∀ e, ∑ t, unorderedMatrix J e t*z t = 1) :
      (∑ t, z t) = (Fintype.card (UnorderedEdge J) : ℝ)/3 := by
    have h := incidence_pairing (unorderedMatrix J) z (fun _ => 1)
    simp only [mul_one,one_mul,hz,unordered_column_sum,sum_const,card_univ,
      nsmul_eq_mul,← sum_mul] at h
    linarith only [h]
  exact squared_optimizer_change_le (unorderedMatrix J) (restrictFaceWeights hF w) ψ y q
    ha hB hδ (fun t => hw ⟨t.val,hF t.property⟩) hψ hy hq
    (fun e => (hψload e).trans (hyload e).symm)
    ((hmass ψ hψload).trans (hmass y hyload).symm) hscore hrepair

end
end DLP.R10

#print axioms DLP.R10.restrict_gibbs_potential
#print axioms DLP.R10.physical_squared_optimizer_change_le
