module

public import R10DeletionEntropyBound
public import R10SparseOptimizerChange
public import R10DiffuseOptimum

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence OptimizedAnalytic

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

theorem sparse_deletion_normalized_entropy_stability (C J : Complex V)
    {d₁ d₂ σ dG dF K P : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hK : 1 ≤ K) (hP : 0 ≤ P)
    (hregion : d₁/alpha+d₂/beta ≤ 1-σ) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (hdG : 0 ≤ dG) (hdF : 0 ≤ dF)
    (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG)
    (hM : ∀ u v, J.graph.Adj u v →
      ((((C.link u v) ∩ J.common u v) \ J.link u v).card : ℝ) ≤ dF)
    (hslack : (dG/alpha+dF/beta)/C.order ≤ σ/2)
    (hsmall : 480*K*(2*dG+dF)/(σ^2*C.order^2) < 1/(K*C.order))
    (w : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hw : ∀ t, 1/(K*C.order) ≤ w t ∧ w t ≤ K/C.order)
    (hp : ∀ e, |p e| ≤ P)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1)
    (hg : ∀ t, Real.log (C.order*w t) = ∑ e, unorderedMatrix C e t*p e)
    (y : Face J → ℝ) (hy : ∀ t, 0 < y t)
    (hyload : ∀ e, ∑ t, unorderedMatrix J e t*y t = 1)
    (hopt : ∀ ψ : Face J → ℝ, (∀ t, 0 ≤ ψ t) →
      (∀ e, ∑ t, unorderedMatrix J e t*ψ t = 1) →
      (∑ t, Real.negMulLog (ψ t)) ≤ ∑ t, Real.negMulLog (y t)) :
    |(∑ t, (Real.negMulLog (y t)-y t*Real.log C.order))-
        (∑ t, (Real.negMulLog (w t)-w t*Real.log C.order))| ≤
      ((P+2/3)/2+K/3+480*K/σ^2)*C.order*(2*dG+dF) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  have horder := C.order_pos u
  have hKpos : 0 < K := by linarith
  let n := C.order
  let d := 2*dG+dF
  let δ := 480*K*d/(σ^2*n^2)
  let η := (K/n)*d
  let a := 1/(K*n)
  have hδ : 0 ≤ δ := by dsimp [δ,d]; positivity
  have hη : 0 ≤ η := by dsimp [η,d]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hn' : 0 < n := horder
  obtain ⟨_,hLoss⟩ := sparse_deletion_geometry C J u hC hG hN hM
  have hdef (e : UnorderedEdge J) :
      1-(∑ t, unorderedMatrix J e t*restrictFaceWeights hF w t) ≤ η := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ v z =>
      have hvz := mem_edgeFinset.mp hj
      exact (le_abs_self _).trans (deletion_load_defect C J hG hF w (by positivity)
        (fun t => ⟨ha.le.trans (hw t).1,(hw t).2⟩) hload v z hvz (hLoss v z hvz))
  obtain ⟨ψ,hψload,hrepair,hψb⟩ :=
    sparse_deletion_repaired_seed C J hC h₁ h₂ hσ hσ1 hn hK hregion hG hF
      hdG hdF hN hM hslack w hw hload
  have hψ (t : Face J) : 0 < ψ t := by
    have hb := (hψb t).1
    linarith only [hb,hsmall]
  have hbound := physical_deletion_entropy_bound C J hG hF horder w p y ψ
    ha hδ hη (fun t => (hw t).1) hp hg hload hyload hψload hdef hy hψ
    (hopt ψ (fun t => (hψ t).le) hψload) hrepair
  let x := extendFaceWeights C J y
  have hx : (∑ t, (Real.negMulLog (x t)-x t*Real.log n)) =
      ∑ t : Face J, (Real.negMulLog (y t)-y t*Real.log n) := calc
    _ = ∑ t ∈ univ.filter (fun t : Face C => t.val ∈ J.faces),
        (Real.negMulLog (x t)-x t*Real.log n) := by
      rw [sum_filter]
      exact sum_congr rfl (fun t _ => by
        by_cases ht : t.val ∈ J.faces <;> simp [x,extendFaceWeights,ht,Real.negMulLog])
    _ = ∑ t : Face J, (Real.negMulLog (x ⟨t.val,hF t.property⟩)-
        x ⟨t.val,hF t.property⟩*Real.log n) :=
      sum_surviving_faces C J hF _
    _ = _ := sum_congr rfl (fun t _ => by simp [x,extendFaceWeights,t.property])
  let D := univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)
  have hquad : n^3*(δ^2/a) ≤ (480*K/σ^2)*n*d := by
    have hs : δ ≤ a := hsmall.le
    calc
      _ ≤ n^3*δ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_iff₀ ha).mpr
        rw [sq]
        exact mul_le_mul_of_nonneg_left hs hδ
      _ = _ := by
        dsimp only [δ]
        field_simp [hn'.ne',hσ.ne'] <;> ring
  dsimp only at hbound
  rw [← hx]
  refine hbound.trans ?_
  have hd : dG ≤ d := by dsimp [d]; linarith
  have hD := deleted_edge_rows_bound C J hN
  have hE := unordered_edge_count_le_order_sq C
  have hFcount : (Fintype.card (Face J) : ℝ) ≤ n^3 := face_count_le_order_cube J
  have hpot : (P+2/3)*(D.card : ℝ) ≤ (P+2/3)/2*n*d := calc
    _ ≤ (P+2/3)*(n*dG/2) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ (P+2/3)*(n*d/2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hn'.le) (by norm_num)) (by positivity)
    _ = _ := by ring
  have hedge : (Fintype.card (UnorderedEdge C) : ℝ)*η/3 ≤ K/3*n*d := calc
    _ ≤ n^2*η/3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE hη) (by norm_num)
    _ = _ := by
      dsimp only [η]
      field_simp [hn'.ne'] <;> ring
  have hface := (mul_le_mul_of_nonneg_right hFcount (div_nonneg (sq_nonneg δ) ha.le)).trans hquad
  change (P+2/3)*(D.card : ℝ)+(Fintype.card (UnorderedEdge C) : ℝ)*η/3+
      (Fintype.card (Face J) : ℝ)*(δ^2/a) ≤ ((P+2/3)/2+K/3+480*K/σ^2)*n*d
  rw [add_mul,add_mul,add_mul,add_mul]
  linarith only [hpot,hedge,hface]

end
end DLP.R10

#print axioms DLP.R10.sparse_deletion_normalized_entropy_stability
