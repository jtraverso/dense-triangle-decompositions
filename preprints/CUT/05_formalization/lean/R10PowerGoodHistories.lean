module

public import R08PowerHistoryBudgets
public import R10GibbsGreedyInitialization

@[expose] public section

namespace DLP.R10
open Finset Filter TypedTriangle Round8 ComplexIncidence Pseudorandom
open scoped Topology

noncomputable section
open Classical

set_option maxHeartbeats 350000 in
/-- Instantiate the R8 good-history event with the exact Gibbs weights
of a surviving host. Its degree bound and its prefix law are the ones
used by the finite counting theorem of R10. -/
theorem eventually_gibbs_good_histories {a β χ δ c₀ W : ℝ}
    (ha : 0 < a) (hβ : 0 < β)
    (hχ : a < χ) (hδ : 0 < δ) (hχ₁ : χ < 1/2-(5+δ)*a-β)
    (hc₀ : 0 < c₀) (hW : 0 ≤ W) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (J : Complex V),
      N ≤ Fintype.card V →
      let n := J.order
      let E := J.graph.edgeFinset
      let H := J.faces.image triEdges
      let b := (E.card : ℝ)/3
      c₀*n^2 ≤ b → b ≤ n^2 →
      ∀ (x : Face J → ℝ) (w : Finset (Sym2 V) → ℝ),
        (∀ e, ∑ u, unorderedMatrix J e u*x u = 1) →
        (∀ T, 0 ≤ w T) → (∀ T ∈ H, w T ≤ W/n) →
        (∀ u : Face J, w (triEdges u.val) = x u) →
        let t := ⌊b*(1-n^(-a))⌋₊
        let D := ⌈8*n^(1-a)⌉₊
        let γ := n^(-χ)
        let k := relativeScale b
        let Y := frozenGreedyRun (n := t) E H w γ k
        let p := decisionTableLaw (fun _ : Fin t => frozenGreedyKernel w)
        t ≤ ⌊b⌋₊ ∧ 0 < ⌊b⌋₊ ∧ 0 ≤ γ ∧ γ < 1 ∧
        (1/2 : ℝ) ≤ pProb p (fun ω => (Y t ω).running = true ∧
          (∀ i < t, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ γ) ∧
          ∀ v : V, resourceCount (physicalVertexStar v) (Y t ω) ≤ (D : ℝ)) := by
  have ha₁ := (history_exponent_margins ha hβ hχ hδ hχ₁).1
  obtain ⟨N₁,hN₁⟩ := eventually_physical_history_power_budgets ha hβ hχ hδ hχ₁ hc₀ hW
  have hpow := (tendsto_rpow_atTop (show 0 < 2-a by linarith)).eventually_ge_atTop (1/c₀)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp hpow.natCast_atTop
  refine ⟨max N₁ (max N₂ 1),?_⟩
  intro V _ J hn n E H b hb₀ hb₁ x w hx hw hwB hwx t D γ k Y p
  have hn₁ : N₁ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnOne : 1 ≤ n := by
    unfold n Complex.order
    exact_mod_cast (le_max_right N₂ 1).trans ((le_max_right _ _).trans hn)
  have hnPos : 0 < n := by linarith
  have hbPos : 0 < b := (mul_pos hc₀ (by positivity : 0 < n^2)).trans_le hb₀
  have hMass : 1 ≤ b*n^(-a) := by
    have hh : 1/c₀ ≤ n^(2-a) := hN₂ _ hn₂
    have hh' : 1 ≤ c₀*n^(2-a) := by
      have hv := (div_le_iff₀ hc₀).mp hh
      simpa only [mul_comm] using hv
    calc
      _ ≤ c₀*n^(2-a) := hh'
      _ = (c₀*n^2)*n^(-a) := by
        rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add hnPos]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hb₀ (Real.rpow_nonneg hnPos.le _)
  obtain ⟨ht,hm,hmL,_,hmU,hLog⟩ := power_counting_horizon hnOne hbPos ha hMass
  obtain ⟨_,hγ₀,hγ₁,hLam,hν,hEnv,hTailL,hTailD,hDeg⟩ :=
    hN₁ (Fintype.card V) hn₁ t b (W/n) hb₀ hb₁ hmL hmU hLog (div_nonneg hW hnPos.le) le_rfl
  have hF : (E.card : ℝ) = 3*b := by dsimp [b]; ring
  have hFne : E.Nonempty := by
    apply card_pos.mp
    have hh : (0 : ℝ) < E.card := by linarith
    exact_mod_cast hh
  have ht₀ : 0 < ⌊b⌋₊ := by
    have ht' : (1 : ℝ) ≤ b := by
      have hh := Nat.cast_nonneg (α := ℝ) t
      change 1 ≤ b-(t : ℝ) at hm
      linarith
    exact Nat.succ_le_iff.mp (Nat.le_floor (by exact_mod_cast ht'))
  have hInit (e : Sym2 V) (he : e ∈ E) :
      |(initialGreedyState E H w 1).relative e| ≤ 0 := by
    change |(initialGreedyState J.graph.edgeFinset (J.faces.image triEdges) w 1).relative e| ≤ 0
    rw [gibbs_initial_relative_zero J x w hx hwx e he,abs_zero]
  have hthree (T : Finset V) (hT : T ∈ J.faces) : T.card = 3 := (J.face_valid T hT).card_eq
  refine ⟨ht,ht₀,hγ₀,hγ₁,?_⟩
  refine quadratic_physical_good_history_probability (n := t) (γ := γ) (m₀ := b)
    (B := W/n) (a := 0) (lam := n^(-1/2+a+β)) (θ := γ) (ν := n^(3/4:ℝ)) (D := (D : ℝ))
    E hFne J.faces w hw hγ₀ hγ₁ (div_nonneg hW hnPos.le) ?_ hF hthree hm
    (le_refl (0 : ℝ)) hLam hν ?_ hγ₀ le_rfl ?_ ?_ ?_ ?_
  · intro T hT
    exact hwB T hT
  · intro e he
    exact hInit e he
  · have hm' : 0 < b-(t : ℝ) := lt_of_lt_of_le zero_lt_one hm
    have hden : 0 < 1-γ := sub_pos.mpr hγ₁
    have hγnonneg : 0 ≤ γ := hγ₀
    have hSub : 1-γ ≤ 1 := sub_le_self (1 : ℝ) hγnonneg
    have hden' : (1-γ)*(b-(t : ℝ)) ≤ b-(t : ℝ) :=
      (mul_le_mul_of_nonneg_right hSub hm'.le).trans_eq (one_mul _)
    have hcoef := div_le_div_of_nonneg_left
      (show 0 ≤ (1+1/(b-(t : ℝ)))^2*(1+γ)*(1+2*(1+γ)/(1-γ)) by positivity)
      (mul_pos hden hm') hden'
    simp only [zero_add]
    refine le_trans ?_ hEnv
    exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl hcoef) le_rfl) (Real.exp_nonneg _)
  · rw [hF]
    exact hTailL
  · exact hTailD
  · exact hDeg.trans (Nat.le_ceil _)

end
end DLP.R10

#print axioms DLP.R10.eventually_gibbs_good_histories
