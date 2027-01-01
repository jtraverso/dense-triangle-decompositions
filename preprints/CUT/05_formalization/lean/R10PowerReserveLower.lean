module

public import R10PowerGoodHistories
public import R10PhysicalGibbsLowerBound
public import R10PowerCompletionError
public import R10PowerCountingBudget

@[expose] public section

namespace DLP.R10
open Finset Filter TypedTriangle Round8 Round11 Pseudorandom ComplexIncidence
open scoped Topology

noncomputable section
open Classical

set_option maxHeartbeats 450000 in
/-- Run the exact Gibbs optimizer in the surviving subhost with the
power-scale horizon and route the leftover through the installed
absorber. This is the lower estimate relative to the subhost entropy. -/
theorem eventually_gibbs_reserve_lower {a ζ β χ δ c₀ W B : ℝ}
    (hζ : 0 < ζ) (hζa : 2*ζ < a)
    (hβ : 0 < β) (hχ : a < χ) (hδ : 0 < δ)
    (hχ₁ : χ < 1/2-(5+δ)*a-β) (hc₀ : 0 < c₀) (hW : 0 ≤ W) (hB : 0 ≤ B) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (C J : Complex V),
      N ≤ Fintype.card V → let n := J.order
      let b := (J.graph.edgeFinset.card : ℝ)/3
      c₀*n^2 ≤ b → b ≤ n^2 →
      ∀ (X A : Finset (Sym2 V)),
        J.faces ⊆ C.faces → J.graph.edgeFinset = edges (TypedEncoding.host C) \ (X ∪ A) →
        X ⊆ edges (TypedEncoding.host C) → A ⊆ edges (TypedEncoding.host C) → Disjoint X A →
        IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) →
        (∀ u v, C.graph.Adj u v → n^(1-2*ζ)/4 ≤
          ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card) →
        (∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
          ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) tail) →
        ∀ (x : Face J → ℝ) (q : UnorderedEdge J → ℝ),
          (∀ u, 0 < x u ∧ x u ≤ W/n) →
          (∀ e, ∑ u, unorderedMatrix J e u*x u = 1) →
          (∀ u, Real.log (n*x u) = ∑ e, unorderedMatrix J e u*q e) →
          (∀ e, |q e| ≤ B) →
          (∑ u, Real.negMulLog (x u))-2*b-(7*Real.log n+7+6*B)*n^(2-a) ≤
            Real.log (exactDesigns C).card := by
  have ha : 0 < a := by linarith only [hζ,hζa]
  have ha₁ := (history_exponent_margins ha hβ hχ hδ hχ₁).1
  obtain ⟨N₁,hN₁⟩ := eventually_gibbs_good_histories ha hβ hχ hδ hχ₁ hc₀ hW
  obtain ⟨N₂,hN₂⟩ := eventually_power_cover_budget hζ hζa (by linarith) (show 0 ≤ (8 : ℝ) by norm_num)
  have hp := (tendsto_rpow_atTop (show 0 < 2-a by linarith)).eventually_ge_atTop (1/c₀)
  have hg' := (tendsto_rpow_neg_atTop (ha.trans hχ)).eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (hp.and hg').natCast_atTop
  refine ⟨max (max N₁ N₂) (max N₃ 2),?_⟩
  intro V _ _ C J hn n b hb₀ hb₁ X A hfaces hJ hX hA hXA hfull hcand habsorb x q hx hload hg hq
  have hn₁ : N₁ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₃ : N₃ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnOrder : 2 ≤ n := by
    unfold n Complex.order
    exact_mod_cast (le_max_right N₃ 2).trans ((le_max_right _ _).trans hn)
  have hnPos : 0 < n := by linarith
  let t := ⌊b*(1-n^(-a))⌋₊
  let m := ⌊b⌋₊
  let D := ⌈8*n^(1-a)⌉₊
  let K := ⌊n^(1-2*ζ)/4⌋₊
  let γ := n^(-χ)
  have hmass : 1 ≤ b*n^(-a) := by
    have h := (div_le_iff₀ hc₀).mp (hN₃ _ hn₃).1
    have heq : c₀*n^(2-a) = (c₀*n^2)*n^(-a) := by
      rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add hnPos]
      rfl
    rw [mul_comm] at h
    change 1 ≤ c₀*n^(2-a) at h
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_right hb₀ (Real.rpow_nonneg hnPos.le _))
  have hb : 0 < b := (mul_pos hc₀ (by positivity : 0 < n^2)).trans_le hb₀
  obtain ⟨ht,_,hrem,hrem',_,_⟩ := power_counting_horizon (by linarith : 1 ≤ n) hb ha hmass
  obtain ⟨hK,hKD⟩ := hN₂ (Fintype.card V) hn₂
  let w : Finset (Sym2 V) → ℝ := fun T =>
    if h : ∃ u : Face J, triEdges u.val = T then x (Classical.choose h) else 0
  have hw (T : Finset (Sym2 V)) : 0 ≤ w T := by
    dsimp only [w]
    split
    · exact (hx _).1.le
    · exact le_rfl
  have hwx (u : Face J) : w (triEdges u.val) = x u := by
    have h : ∃ v : Face J, triEdges v.val = triEdges u.val := ⟨u,rfl⟩
    dsimp only [w]
    rw [dif_pos h]
    congr 1
    apply Subtype.ext
    have hv := Classical.choose_spec h
    ext v
    rw [mem_of_mem_triEdges_card (J.face_valid _ (Classical.choose h).property).card_eq,
      mem_of_mem_triEdges_card (J.face_valid _ u.property).card_eq,hv]
  have hwB (T : Finset (Sym2 V)) (hT : T ∈ J.faces.image triEdges) : w T ≤ W/n := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    exact (le_of_eq (hwx ⟨U,hU⟩)).trans (hx ⟨U,hU⟩).2
  obtain ⟨_,hm,hγ₀,hγ₁,hGood⟩ := hN₁ J hn₁ hb₀ hb₁ x w hload hw hwB hwx
  have hbm : (m : ℝ) ≤ b := Nat.floor_le hb.le
  have hbm' : b ≤ (m : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hlower := physical_gibbs_design_log_lower (n := t) C J X A hfaces hJ hX hA hXA hfull
    D K hK hKD (fun u v huv => by simpa only [Nat.floor_natCast] using Nat.floor_mono (hcand u v huv)) habsorb
    x q hnPos hγ₀ hγ₁ (fun u => (hx u).1) hload hg hq w hw hwx le_rfl ht hm hbm hbm' hGood
  have hleft : 3*t ≤ J.graph.edgeFinset.card := by
    have h : (t : ℝ) ≤ b := (by exact_mod_cast ht : (t : ℝ) ≤ m).trans hbm
    have hc : (3 : ℝ)*t ≤ J.graph.edgeFinset.card := by dsimp [b] at h; linarith
    exact_mod_cast hc
  have hcast : ((J.graph.edgeFinset.card-3*t : ℕ) : ℝ) = 3*(b-t) := by
    rw [Nat.cast_sub hleft,Nat.cast_mul]
    dsimp [b]
    push_cast
    ring
  rw [hcast] at hlower
  have hErr := completion_error_at_power_horizon hnOrder ha (by linarith) hb hb₁ hm ht hbm hbm'
    hrem hrem' hγ₀ (hN₃ _ hn₃).2.le
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ n) (by linarith : -χ ≤ -a)) hB
  let err := (b-t)*Real.log n+((m-t : ℕ) : ℝ)*Real.log m+
    ((t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t)+3*(b-t)*B)+Real.log 2
  change (∑ u, Real.negMulLog (x u))-2*b-err ≤ Real.log (exactDesigns C).card at hlower
  change err ≤ (7*Real.log n+7+6*B)*n^(2-a) at hErr
  linarith only [hlower,hErr]

end
end DLP.R10

#print axioms DLP.R10.eventually_gibbs_reserve_lower

