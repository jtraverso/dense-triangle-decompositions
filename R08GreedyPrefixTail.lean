module

public import R08GreedyMartingaleBounds
public import R08PrefixFreedman
public import R08Gronwall

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- Simultaneous concentration of the compensated physical rows over
the original trajectory law. Guard crossings freeze future steps and
the absolute compensator is logarithmic in the remaining mass ratio. -/
theorem frozenGreedyRows_prefix_tail (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T) {γ m₀ B Rmax C lam : ℝ}
    (k : ℕ → ℝ) (R : Fin n → ℝ)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hB : 0 ≤ B) (hwB : ∀ T ∈ H, w T ≤ B)
    (hF : (F.card : ℝ) = 3*m₀)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hlin : ∀ T ∈ H, ∀ U ∈ H, T ≠ U → (T ∩ U).card ≤ 1)
    (horizon : 0 < m₀-n) (hRmax : 0 ≤ Rmax) (hC : 0 < C) (hlam : 0 < lam)
    (hk : ∀ i : Fin n, 0 < k i) (hR : ∀ i, 1 ≤ R i ∧ R i ≤ Rmax)
    (hscale : ∀ i : Fin n, R i*(1-1/(m₀-(i.val : ℝ)))^2 = 1)
    (hkNext : ∀ i : Fin n, k (i+1) = k i/R i)
    (hjump : ∀ i : Fin n,
      2*R i*(1/(m₀-(i.val : ℝ)))*(1+γ)+R i/k i*(3*B)+
        (R i/(m₀-(i.val : ℝ)))*(2*(1+γ)+2*(1+γ)^2/(1-γ)) ≤ C) :
    let P := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    let M := fun e => compensatedScore (fun _ : Fin n => frozenGreedyKernel w)
      (frozenGreedyIndex w γ) (fun (i : Fin n) => frozenGreedyStep w γ (k (i+1)))
      (initialGreedyState F H w (k 0)) (fun _ x => x.relative e)
    let s := 1+2*Rmax*(2*(1+γ)+2*(1+γ)^2/(1-γ))*(Real.log m₀-Real.log (m₀-n))
    pProb P (fun ω => ∃ e ∈ F, ∃ j ≤ n, lam ≤ |M e j ω-M e 0 ω|) ≤
      ((F.card : ℝ)*(n+1))*(2*Real.exp (-(lam^2/(2*C*(lam+s))))) := by
  intro P M s
  let c := 2*(1+γ)+2*(1+γ)^2/(1-γ)
  have hc : 0 ≤ c := by
    have h : 0 < 1-γ := by linarith
    positivity
  have hrem (i : Fin n) : 0 < m₀-(i.val : ℝ) := by
    have h : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    linarith
  have hlog : 0 ≤ Real.log m₀-Real.log (m₀-n) := by
    apply sub_nonneg.mpr
    exact Real.log_le_log horizon (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs : 0 < s := by
    change 0 < 1+2*Rmax*c*(Real.log m₀-Real.log (m₀-n))
    positivity
  have hmoment (e : E) (i : Fin n) ω :
      condAbsInc P (M e) i ω ≤ 2*Rmax*c*(1/(m₀-(i.val : ℝ))) := by
    have hb := (frozenGreedyRow_centered_bounds F H w hw k R e hγ₀ hγ hB hwB hF hthree hlin
      i ω (hk i) (hR i).1 (hrem i) (hscale i) (hkNext i)).2
    change condAbsInc P (M e) i ω ≤ 2*(R i/(m₀-(i.val : ℝ))*c) at hb
    refine hb.trans ?_
    have hr := div_le_div_of_nonneg_right (hR i).2 (hrem i).le
    have hh := mul_le_mul_of_nonneg_right hr hc
    rw [show 2*Rmax*c*(1/(m₀-(i.val : ℝ))) = 2*(Rmax/(m₀-(i.val : ℝ))*c) by ring]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  apply freedman_all_rows_prefixes F M
    (decisionTable_isPMF _ (fun _ => frozenGreedyKernel_isPMF w hw))
    (fun e _ => frozenGreedyRow_martingale F H w hw γ k e) hC hs hlam
  · intro e _ i ω a ha
    exact ((frozenGreedyRow_centered_bounds F H w hw k R e hγ₀ hγ hB hwB hF hthree hlin
      i ω (hk i) (hR i).1 (hrem i) (hscale i) (hkNext i)).1 a ha).trans (hjump i)
  · intro e _ i ω
    calc
      _ ≤ ∑ j : Fin n with j ≤ i, 2*Rmax*c*(1/(m₀-(j.val : ℝ))) :=
        sum_le_sum (fun j _ => hmoment e j ω)
      _ ≤ ∑ j : Fin n, 2*Rmax*c*(1/(m₀-(j.val : ℝ))) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hRmax) hc)
            (one_div_nonneg.mpr (hrem j).le))
      _ ≤ 2*Rmax*c*(Real.log m₀-Real.log (m₀-n)) := by
        rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun q : ℕ => (1 : ℝ)/(m₀-(q : ℝ)))]
        exact mul_le_mul_of_nonneg_left (sum_inverse_remaining_mass m₀ n horizon) (by positivity)
      _ ≤ s := by dsimp only [s,c]; linarith

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedyRows_prefix_tail
