module

public import R10PhysicalGibbs
public import R10DeletionGeometry

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

def restrictFaceWeights {C J : Complex V} (hF : J.faces ⊆ C.faces)
    (w : Face C → ℝ) (t : Face J) : ℝ :=
  w ⟨t.val,hF t.property⟩

/-- A surviving physical edge loses just the old seed mass on its deleted
extensions. The actual loss is nonnegative and bounded by codegree loss
times the diffuse upper weight. -/
theorem deletion_load_defect (C J : Complex V) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (w : Face C → ℝ) {M δ : ℝ} (hM : 0 ≤ M)
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ M)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1)
    (u v : V) (huv : J.graph.Adj u v)
    (hd : (((C.link u v) \ (J.link u v)).card : ℝ) ≤ δ) :
    |1-∑ t, unorderedMatrix J ⟨s(u,v),mem_edgeFinset.mpr huv⟩ t*
      restrictFaceWeights hF w t| ≤ M*δ := by
  let mass (a : V) : ℝ := if h : a ∈ C.link u v then w (extensionFace C u v a h) else 0
  have hsub : J.link u v ⊆ C.link u v := by
    intro a ha
    exact C.mem_link.mpr (hF (J.mem_link.mp ha))
  have hC' : (∑ a ∈ C.link u v, mass a) = 1 := by
    rw [← sum_attach (C.link u v) mass,← hload ⟨s(u,v),mem_edgeFinset.mpr (hG huv)⟩,
      sum_physical_link C u v (hG huv) w]
    exact sum_congr rfl (fun a _ => by simp only [mass,dite_eq_left a.property])
  have hJ' : (∑ a ∈ J.link u v, mass a) =
      ∑ t, unorderedMatrix J ⟨s(u,v),mem_edgeFinset.mpr huv⟩ t*restrictFaceWeights hF w t := by
    rw [← sum_attach (J.link u v) mass,
      sum_physical_link J u v huv (restrictFaceWeights hF w)]
    exact sum_congr rfl (fun a _ => by
      simp only [mass,dite_eq_left (hsub a.property),restrictFaceWeights,extensionFace])
  let D := C.link u v\J.link u v
  have hsplit : (∑ a ∈ D, mass a)+(∑ a ∈ J.link u v, mass a) = 1 :=
    (sum_sdiff hsub).trans hC'
  have hMN : ∀ a, 0 ≤ mass a ∧ mass a ≤ M := by
    intro a
    dsimp only [mass]
    split
    · exact hw _
    · exact ⟨le_rfl,hM⟩
  have hnonneg : 0 ≤ ∑ a ∈ D, mass a := sum_nonneg (fun a _ => (hMN a).1)
  have hbound : (∑ a ∈ D, mass a) ≤ M*δ := calc
    _ ≤ ∑ _a ∈ D, M := sum_le_sum (fun a _ => (hMN a).2)
    _ = (D.card : ℝ)*M := by simp
    _ ≤ _ := by
      rw [mul_comm M δ]
      exact mul_le_mul_of_nonneg_right hd hM
  rw [← hJ']
  have heq : 1-(∑ a ∈ J.link u v, mass a) = ∑ a ∈ D, mass a := by
    linarith only [hsplit]
  rw [heq,abs_of_nonneg hnonneg]
  exact hbound

end
end DLP.R10

#print axioms DLP.R10.deletion_load_defect
