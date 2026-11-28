module

public import R08GreedyGoodLoads
public import R08InversePowerBudget
public import R08ScaledJumpBudget

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

set_option maxHeartbeats 1200000 in
/-- Quantitative good-load event at the quadratic time scale. Each
budget in the Freedman and Gronwall comparison is supplied by the
initial and terminal masses and the maximum face weight. -/
theorem quadratic_good_load_probability (F : Finset E) (hFne : F.Nonempty)
    (H : Finset (Finset E)) (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T)
    {γ m₀ B a lam θ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hB : 0 ≤ B)
    (hwB : ∀ T ∈ H, w T ≤ B) (hF : (F.card : ℝ) = 3*m₀)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hlin : ∀ T ∈ H, ∀ T' ∈ H, T ≠ T' → (T ∩ T').card ≤ 1)
    (hm : 1 ≤ m₀-n) (ha : 0 ≤ a) (hlam : 0 < lam)
    (hinit : ∀ e ∈ F, |(initialGreedyState F H w 1).relative e| ≤ a)
    (hθ : θ ≤ γ) :
    let m := m₀-n
    let Rmax := (1+1/m)^2
    let c := 4*Rmax*(1+γ)/(1-γ)
    let b := (2*Rmax*(1+γ)*B*m₀^2/(1-γ))/m^2+
      (Rmax*(1+γ)*(1+2*(1+γ)/(1-γ)))/m
    let d := 2*(1+γ)+2*(1+γ)^2/(1-γ)
    let s := 1+2*Rmax*d*(Real.log m₀-Real.log m)
    let C := (Rmax/m)*(2*(1+γ)+d)+(Rmax/relativeScale m₀ n)*(3*B)
    let Y := frozenGreedyRun (n := n) F H w γ (relativeScale m₀)
    let P := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    (a+b+lam)*Real.exp (c*(Real.log m₀-Real.log m)) ≤ θ →
    1-((F.card : ℝ)*(n+1))*(2*Real.exp (-(lam^2/(2*C*(lam+s))))) ≤
      pProb P (fun ω => (Y n ω).running = true ∧
        ∀ i ≤ n, ∀ e ∈ F, |(Y i ω).relative e| ≤ θ) := by
  intro m Rmax c b d s C Y P henv
  have hpos : 0 < m₀-n := by linarith
  have hm' : 0 < m := hpos
  have hden : 0 < 1-γ := by linarith
  have hm₀ : 0 < m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hkn : 0 < relativeScale m₀ n := by unfold relativeScale; positivity
  have hRmax : 0 < Rmax := by dsimp only [Rmax]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨hk₀,hk⟩ := relativeScale_schedule hpos
  exact frozenGreedy_good_load_probability F hFne H w hw (relativeScale m₀) (fun i => relativeScaleRatio m₀ i)
    hγ₀ hγ hB hwB hF hthree hlin hm (fun i => (hk i).1) hRmax.le
    (fun i => ⟨(hk i).2.2.1,(hk i).2.2.2.1⟩)
    (fun i => (hk i).2.2.2.2.1) (fun i => (hk i).2.2.2.2.2)
    hc ha hb hlam hC (by rw [hk₀]; exact hinit) (fun i => by
      change 4*relativeScaleRatio m₀ i*(1+γ)/(1-γ) ≤ 4*Rmax*(1+γ)/(1-γ)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hk i).2.2.2.1 (by norm_num)) (by positivity)) hden.le)
    (fun j hj => relative_drift_budget _ hpos hB hγ₀ hγ hRmax.le (fun i => (hk i).2.2.2.1) j hj)
    (scaled_centered_jump_budget hpos hB hγ₀ hγ) henv hθ

end
end DLP.Round8

#print axioms DLP.Round8.quadratic_good_load_probability
