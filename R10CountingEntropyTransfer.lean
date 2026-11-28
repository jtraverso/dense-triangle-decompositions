module

public import R10SparseEntropyStability

@[expose] public section

namespace DLP.R10
open Finset ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- Summing the unit edge loads counts the mass of each face three times. -/
theorem unit_load_face_mass (C : Complex V) (x : Face C → ℝ)
    (hx : ∀ e, ∑ t, unorderedMatrix C e t*x t = 1) :
    (∑ t, x t) = (C.graph.edgeFinset.card : ℝ)/3 := by
  have h := incidence_pairing (unorderedMatrix C) x (fun _ => (1 : ℝ))
  simp only [one_mul,mul_one,hx,unordered_column_sum,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul] at h
  have hc : Fintype.card (UnorderedEdge C) = C.graph.edgeFinset.card := Fintype.card_coe _
  rw [hc] at h
  linarith only [h]

/-- Return from normalized entropy to the counting objective. The
linear Stirling correction is transferred at the same time. -/
theorem transfer_counting_entropy (C J : Complex V)
    (w : Face C → ℝ) (y : Face J → ℝ)
    (hw : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1)
    (hy : ∀ e, ∑ t, unorderedMatrix J e t*y t = 1)
    {d E₀ : ℝ} (hn : 1 ≤ C.order)
    (hloss : 0 ≤ (C.graph.edgeFinset.card : ℝ)-(J.graph.edgeFinset.card : ℝ))
    (hloss' : (C.graph.edgeFinset.card : ℝ)-(J.graph.edgeFinset.card : ℝ) ≤ d)
    (hstable : |(∑ t, (Real.negMulLog (y t)-y t*Real.log C.order))-
      (∑ t, (Real.negMulLog (w t)-w t*Real.log C.order))| ≤ E₀) :
    (∑ t, Real.negMulLog (w t))-(2/3:ℝ)*C.graph.edgeFinset.card-
      (E₀+d*Real.log C.order/3) ≤
    (∑ t, Real.negMulLog (y t))-(2/3:ℝ)*J.graph.edgeFinset.card := by
  have h := (abs_le.mp hstable).1
  simp only [sum_sub_distrib,← sum_mul,unit_load_face_mass _ _ hw,unit_load_face_mass _ _ hy] at h
  have hprod := mul_le_mul_of_nonneg_right hloss' (Real.log_nonneg hn)
  nlinarith only [h,hprod,hloss]

end
end DLP.R10

#print axioms DLP.R10.unit_load_face_mass
#print axioms DLP.R10.transfer_counting_entropy

