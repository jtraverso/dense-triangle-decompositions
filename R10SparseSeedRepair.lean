module

public import R10DeletionLoadDefect
public import R10ScaledRepair

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence OptimizedAnalytic

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- Sparse physical deletions preserve slack and permit a nearby diffuse
unit-load seed. The edge-degree and extra face losses have separate inputs. -/
theorem sparse_deletion_repaired_seed (C J : Complex V) {d₁ d₂ σ dG dF K : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hK : 1 ≤ K)
    (hregion : d₁/alpha+d₂/beta ≤ 1-σ) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (hdG : 0 ≤ dG) (hdF : 0 ≤ dF)
    (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG)
    (hM : ∀ u v, J.graph.Adj u v →
      ((((C.link u v) ∩ J.common u v) \ J.link u v).card : ℝ) ≤ dF)
    (hslack : (dG/alpha+dF/beta)/C.order ≤ σ/2)
    (w : Face C → ℝ) (hw : ∀ t, 1/(K*C.order) ≤ w t ∧ w t ≤ K/C.order)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1) :
    let error := 480*K*(2*dG+dF)/(σ^2*C.order^2)
    ∃ ψ : Face J → ℝ, (∀ e, ∑ t, unorderedMatrix J e t*ψ t = 1) ∧
      (∀ t, |ψ t-restrictFaceWeights hF w t| ≤ error) ∧
      ∀ t, 1/(K*C.order)-error ≤ ψ t ∧ ψ t ≤ K/C.order+error := by
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp hn
  have hpos := C.order_pos u₀
  have hKpos : 0 < K := by linarith
  obtain ⟨hJ,hLoss⟩ := sparse_deletion_geometry C J u₀ hC hG hN hM
  have hregionJ : (d₁+dG/C.order)/alpha+(d₂+dF/C.order)/beta ≤ 1-σ/2 := by
    have hα : alpha ≠ 0 := by norm_num [alpha]
    have hβ : beta ≠ 0 := by norm_num [beta]
    have hsplit : (d₁+dG/C.order)/alpha+(d₂+dF/C.order)/beta =
        d₁/alpha+d₂/beta+(dG/alpha+dF/beta)/C.order := by
      field_simp [hpos.ne',hα,hβ] <;> ring
    rw [hsplit]
    linarith only [hregion,hslack]
  let δ := (K/C.order)*(2*dG+dF)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hdefect (e : UnorderedEdge J) :
      |1-∑ t, unorderedMatrix J e t*restrictFaceWeights hF w t| ≤ δ := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ u v =>
      have huv := mem_edgeFinset.mp hj
      exact deletion_load_defect C J hG hF w (by positivity)
        (fun t => ⟨(by positivity : 0 ≤ 1/(K*C.order)).trans (hw t).1,(hw t).2⟩)
        hload u v huv (hLoss u v huv)
  have hr (t : Face J) : 1/(K*C.order) ≤ restrictFaceWeights hF w t ∧
      restrictFaceWeights hF w t ≤ K/C.order := hw _
  obtain ⟨ψ,hψ,hclose,hb⟩ := repair_diffuse_load_defect J hJ
    (by positivity : 0 ≤ d₁+dG/C.order) (by positivity : 0 ≤ d₂+dF/C.order)
    (half_pos hσ) (by linarith) hn hregionJ (restrictFaceWeights hF w) hδ hdefect hr
  have herr : δ*(120/((σ/2)^2*(Fintype.card V : ℝ))) =
      480*K*(2*dG+dF)/(σ^2*C.order^2) := by
    change ((K/C.order)*(2*dG+dF))*(120/((σ/2)^2*C.order)) = _
    field_simp [hpos.ne',hσ.ne'] <;> ring
  dsimp only
  rw [← herr]
  exact ⟨ψ,hψ,hclose,hb⟩

end
end DLP.R10

#print axioms DLP.R10.sparse_deletion_repaired_seed
