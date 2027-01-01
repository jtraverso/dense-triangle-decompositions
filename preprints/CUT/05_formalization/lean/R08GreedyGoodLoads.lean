module

public import R08GreedyEnvelope
public import R08GreedyPrefixTail
public import R08GreedyGuard

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

set_option maxHeartbeats 1600000 in
/-- A simultaneous event of bounded relative loads and no premature
stop in the original weighted greedy law. The three numerical budgets
for jumps, the drift coefficient, and the drift remainder are explicit. -/
theorem frozenGreedy_good_load_probability (F : Finset E) (hFne : F.Nonempty)
    (H : Finset (Finset E)) (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T)
    {γ m₀ B c a b lam Rmax C θ : ℝ} (k : ℕ → ℝ) (R : Fin n → ℝ)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hB : 0 ≤ B)
    (hwB : ∀ T ∈ H, w T ≤ B) (hF : (F.card : ℝ) = 3*m₀)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hlin : ∀ T ∈ H, ∀ T' ∈ H, T ≠ T' → (T ∩ T').card ≤ 1)
    (hm : 1 ≤ m₀-n) (hk : ∀ i : Fin n, 0 < k i) (hRmax : 0 ≤ Rmax)
    (hR : ∀ i, 1 ≤ R i ∧ R i ≤ Rmax)
    (hscale : ∀ i : Fin n, R i*(1-1/(m₀-(i.val : ℝ)))^2 = 1)
    (hkNext : ∀ i : Fin n, k (i+1) = k i/R i)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam) (hC : 0 < C)
    (hinit : ∀ e ∈ F, |(initialGreedyState F H w (k 0)).relative e| ≤ a)
    (hcoef : ∀ i : Fin n, 4*R i*(1+γ)/(1-γ) ≤ c)
    (hbudget : ∀ j ≤ n,
      (∑ i ∈ range j, if h : i < n then
        driftRemainder γ (R ⟨i,h⟩) (m₀-(i : ℝ)) (k i) B else 0) ≤ b)
    (hjump : ∀ i : Fin n,
      2*R i*(1/(m₀-(i.val : ℝ)))*(1+γ)+R i/k i*(3*B)+
        (R i/(m₀-(i.val : ℝ)))*(2*(1+γ)+2*(1+γ)^2/(1-γ)) ≤ C)
    (henv : (a+b+lam)*Real.exp (c*(Real.log m₀-Real.log (m₀-n))) ≤ θ)
    (hθ : θ ≤ γ) :
    let Y := frozenGreedyRun (n := n) F H w γ k
    let P := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    let s := 1+2*Rmax*(2*(1+γ)+2*(1+γ)^2/(1-γ))*(Real.log m₀-Real.log (m₀-n))
    1-((F.card : ℝ)*(n+1))*(2*Real.exp (-(lam^2/(2*C*(lam+s))))) ≤
      pProb P (fun ω => (Y n ω).running = true ∧
        ∀ i ≤ n, ∀ e ∈ F, |(Y i ω).relative e| ≤ θ) := by
  intro Y P s
  let M := fun e => compensatedScore (fun _ : Fin n => frozenGreedyKernel w)
    (frozenGreedyIndex w γ) (fun (i : Fin n) => frozenGreedyStep w γ (k (i+1)))
    (initialGreedyState F H w (k 0)) (fun _ x => x.relative e)
  let badM := fun ω => ∃ e ∈ F, ∃ j ≤ n, lam ≤ |M e j ω-M e 0 ω|
  let good := fun ω => (Y n ω).running = true ∧
    ∀ i ≤ n, ∀ e ∈ F, |(Y i ω).relative e| ≤ θ
  have hP : IsPMF P := decisionTable_isPMF _ (fun _ => frozenGreedyKernel_isPMF w hw)
  have hsize : 3*n ≤ F.card := by
    exact_mod_cast (show 3*(n : ℝ) ≤ (F.card : ℝ) by linarith)
  have hω (ω) (hω : 0 < pw P ω) (hM : ¬badM ω) : good ω := by
    have hmax (i : ℕ) (hi : i ≤ n) (e : E) (he : e ∈ F) :
        |(Y i ω).relative e| ≤ θ := by
      have h := frozenGreedy_relative_envelope F hFne H w hw k R hγ₀ hγ hB hwB hF hthree hlin
        hm hk (fun j => by linarith [(hR j).1]) hscale hkNext hc ha hb hlam.le hcoef hbudget ω
        hinit (fun e he j hj => (lt_of_not_ge (fun hh => hM ⟨e,he,j,hj,hh⟩)).le) i hi e he
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
      have hlog := Real.log_le_log (by linarith : 0 < m₀-n) (show m₀-n ≤ m₀-(i : ℝ) by linarith)
      exact h.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith) hc)) (by positivity)).trans henv)
    have hpos (i : Fin n) : P i (ω i) ≠ 0 := by
      intro hz
      exact hω.ne' (prod_eq_zero (mem_univ i) hz)
    refine ⟨frozenGreedyRun_of_relative_guard F H w hw hthree hγ k
      (fun i hi => hk ⟨i,hi⟩) hsize ω hpos ?_ n le_rfl,hmax⟩
    intro i hi e he
    exact (hmax i hi.le e (frozenGreedyRun_free_subset F H w γ k ω i he)).trans hθ
  have hbad : pProb P (fun ω => ¬good ω) ≤ pProb P badM := by
    unfold pProb
    apply pE_mono_supp hP
    intro ω hwpos
    by_cases h : good ω
    · simp [h]
      split_ifs <;> norm_num
    · have hh : badM ω := by by_contra hh; exact h (hω ω hwpos hh)
      simp [h,hh]
  have htail := frozenGreedyRows_prefix_tail F H w hw k R hγ₀ hγ hB hwB hF hthree hlin
    (by linarith) hRmax hC hlam hk hR hscale hkNext hjump
  change pProb P badM ≤ _ at htail
  rw [pProb_not hP] at hbad
  change _ ≤ pProb P good
  linarith only [hbad,htail]

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedy_good_load_probability
