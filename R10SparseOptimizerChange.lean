module

public import R10SparseSeedRepair
public import R10RestrictedGibbs

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence OptimizedAnalytic

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

theorem face_count_le_order_cube (J : Complex V) : (Fintype.card (Face J) : ℝ) ≤ J.order^3 := by
  have hsub : J.faces ⊆ (univ : Finset V).powersetCard 3 := by
    intro T hT
    exact mem_powersetCard.mpr ⟨subset_univ _,(J.face_valid T hT).card_eq⟩
  have hc := card_le_card hsub
  rw [card_powersetCard,card_univ] at hc
  have hh := hc.trans (Nat.choose_le_pow (Fintype.card V) 3)
  unfold Complex.order
  exact_mod_cast show Fintype.card (Face J) ≤ (Fintype.card V)^3 by simpa using hh

/-- Repair plus entropy optimality gives the quadratic optimizer bound
with the same two geometric deletion parameters used by the repair. -/
theorem sparse_deletion_squared_optimizer_change (C J : Complex V)
    {d₁ d₂ σ dG dF K : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hK : 1 ≤ K)
    (hregion : d₁/alpha+d₂/beta ≤ 1-σ) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (hdG : 0 ≤ dG) (hdF : 0 ≤ dF)
    (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG)
    (hM : ∀ u v, J.graph.Adj u v →
      ((((C.link u v) ∩ J.common u v) \ J.link u v).card : ℝ) ≤ dF)
    (hslack : (dG/alpha+dF/beta)/C.order ≤ σ/2)
    (hsmall : 480*K*(2*dG+dF)/(σ^2*C.order^2) < 1/(K*C.order))
    (w : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hw : ∀ t, 1/(K*C.order) ≤ w t ∧ w t ≤ K/C.order)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1)
    (hg : ∀ t, Real.log (C.order*w t) = ∑ e, unorderedMatrix C e t*p e)
    (y : Face J → ℝ) (hy : ∀ t, 0 < y t ∧ y t ≤ K/C.order)
    (hyload : ∀ e, ∑ t, unorderedMatrix J e t*y t = 1)
    (hopt : ∀ ψ : Face J → ℝ, (∀ t, 0 ≤ ψ t) →
      (∀ e, ∑ t, unorderedMatrix J e t*ψ t = 1) →
      (∑ t, Real.negMulLog (ψ t)) ≤ ∑ t, Real.negMulLog (y t)) :
    (∑ t, (y t-restrictFaceWeights hF w t)^2) ≤
      4*K^2*(480*K)^2*(2*dG+dF)^2/(σ^4*C.order) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  have hn' := C.order_pos u
  have hKpos : 0 < K := by linarith
  let δ := 480*K*(2*dG+dF)/(σ^2*C.order^2)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have ha : 0 < 1/(K*C.order) := by positivity
  obtain ⟨ψ,hψload,hrepair,hψb⟩ :=
    sparse_deletion_repaired_seed C J hC h₁ h₂ hσ hσ1 hn hK hregion hG hF
      hdG hdF hN hM hslack w hw hload
  have hψ (t : Face J) : 0 < ψ t := by
    have hb := (hψb t).1
    linarith only [hb,hsmall]
  let q (e : UnorderedEdge C) := p e-Real.log C.order/3
  have hq (t : Face C) : Real.log (w t) = ∑ e, unorderedMatrix C e t*q e := by
    have hwpos := ha.trans_le (hw t).1
    have hh := hg t
    rw [Real.log_mul hn'.ne' hwpos.ne'] at hh
    simp only [q,mul_sub,sum_sub_distrib,← sum_mul,unordered_column_sum]
    linarith only [hh]
  have hsq := physical_squared_optimizer_change_le C J hG hF w q hq ψ y
    ha (by positivity : 0 ≤ K/C.order) hδ hw hψ hy hψload hyload
    (hopt ψ (fun t => (hψ t).le) hψload) hrepair
  have hcard : (Fintype.card (Face J) : ℝ) ≤ C.order^3 := face_count_le_order_cube J
  refine hsq.trans ?_
  calc
    (4*(K/C.order))*((Fintype.card (Face J) : ℝ)*(δ^2/(1/(K*C.order)))) ≤
        (4*(K/C.order))*(C.order^3*(δ^2/(1/(K*C.order)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
        (by positivity)
    _ = _ := by
      dsimp only [δ]
      field_simp [hn'.ne',hσ.ne',hKpos.ne'] <;> ring

end
end DLP.R10

#print axioms DLP.R10.sparse_deletion_squared_optimizer_change
