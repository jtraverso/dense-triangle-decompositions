module

public import R08GreedyRunDrift
public import R08Gronwall

@[expose] public section

namespace DLP.Round8
open Finset

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

set_option maxHeartbeats 1300000 in
/-- The simultaneous bound for the compensated martingales controls
all relative rows by discrete Gronwall. The envelope includes frozen
rows so its estimate also holds on a first guard crossing. -/
theorem frozenGreedy_relative_envelope (F : Finset E) (hFne : F.Nonempty)
    (H : Finset (Finset E)) (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T)
    {γ m₀ B c a b lam : ℝ} (k : ℕ → ℝ) (R : Fin n → ℝ)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hB : 0 ≤ B)
    (hwB : ∀ T ∈ H, w T ≤ B) (hF : (F.card : ℝ) = 3*m₀)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hlin : ∀ T ∈ H, ∀ T' ∈ H, T ≠ T' → (T ∩ T').card ≤ 1)
    (hm : 1 ≤ m₀-n) (hk : ∀ i : Fin n, 0 < k i) (hR : ∀ i, 0 ≤ R i)
    (hscale : ∀ i : Fin n, R i*(1-1/(m₀-(i.val : ℝ)))^2 = 1)
    (hkNext : ∀ i : Fin n, k (i+1) = k i/R i)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 ≤ lam)
    (hcoef : ∀ i : Fin n, 4*R i*(1+γ)/(1-γ) ≤ c)
    (hbudget : ∀ j ≤ n,
      (∑ i ∈ range j, if h : i < n then
        driftRemainder γ (R ⟨i,h⟩) (m₀-(i : ℝ)) (k i) B else 0) ≤ b)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) :
    let Y := frozenGreedyRun F H w γ k
    let M := fun e => compensatedScore (fun _ : Fin n => frozenGreedyKernel w)
      (frozenGreedyIndex w γ) (fun (i : Fin n) => frozenGreedyStep w γ (k (i+1)))
      (initialGreedyState F H w (k 0)) (fun _ x => x.relative e)
    (∀ e ∈ F, |(Y 0 ω).relative e| ≤ a) →
    (∀ e ∈ F, ∀ j ≤ n, |M e j ω-M e 0 ω| ≤ lam) →
    ∀ j ≤ n, ∀ e ∈ F, |(Y j ω).relative e| ≤
      (a+b+lam)*Real.exp (c*(Real.log m₀-Real.log (m₀-j))) := by
  intro Y M hinit hM
  let U (j : ℕ) := F.sup' hFne (fun e => |(Y j ω).relative e|)
  have hU (j : ℕ) (e : E) (he : e ∈ F) : |(Y j ω).relative e| ≤ U j :=
    le_sup' (fun f => |(Y j ω).relative f|) he
  have hU₀ (j : ℕ) : 0 ≤ U j := by
    obtain ⟨e,he⟩ := hFne
    exact (abs_nonneg _).trans (hU j e he)
  let Δ (e : E) (i : Fin n) :=
    adaptiveDrift (fun _ => frozenGreedyKernel w) (frozenGreedyIndex w γ)
      (fun (j : Fin n) => frozenGreedyStep w γ (k (j+1))) (fun _ x => x.relative e) i (Y i ω)
  let budget (j : ℕ) :=
    ∑ i ∈ range j, if h : i < n then driftRemainder γ (R ⟨i,h⟩) (m₀-(i : ℝ)) (k i) B else 0
  have hdiff (e : E) (j : ℕ) :
      (Y j ω).relative e =
        (M e j ω-M e 0 ω)+(Y 0 ω).relative e+
          ∑ i ∈ range j, if h : i < n then Δ e ⟨i,h⟩ else 0 := by
    simp only [M,Δ,compensatedScore,Y,frozenGreedyRun,range_zero,sum_empty,sub_zero]
    ring
  have hrem (i : ℕ) (hi : i ≤ n) : 1 ≤ m₀-(i : ℝ) := by
    have : (i : ℝ) ≤ n := by exact_mod_cast hi
    linarith
  have hΔ (e : E) (i : Fin n) :
      |Δ e i| ≤ (c/(m₀-(i.val : ℝ)))*U i+
        driftRemainder γ (R i) (m₀-(i.val : ℝ)) (k i) B := by
    have hD := frozenGreedyRun_drift_le F H w hw k R e hγ₀ hγ hB hwB hF hthree hlin i ω
      (hk i) (hR i) (hrem i i.isLt.le) (hscale i) (hkNext i) (hU₀ i) (hU i)
    refine hD.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (hU₀ i)) le_rfl)
    exact div_le_div_of_nonneg_right (hcoef i) (by linarith [hrem i i.isLt.le])
  have hrec (j : ℕ) (hj : j ≤ n) :
      U j ≤ a+b+lam+∑ i ∈ range j, (c/(m₀-(i : ℝ)))*U i := by
    apply sup'_le _ _
    intro e he
    rw [hdiff]
    have hsum :
        |∑ i ∈ range j, if h : i < n then Δ e ⟨i,h⟩ else 0| ≤
          (∑ i ∈ range j, (c/(m₀-(i : ℝ)))*U i)+budget j := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      unfold budget
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i hi
      have hin := (mem_range.mp hi).trans_le hj
      rw [dite_eq_left hin,dite_eq_left hin]
      exact hΔ e ⟨i,hin⟩
    have hh := (abs_add_le ((M e j ω-M e 0 ω)+(Y 0 ω).relative e)
      (∑ i ∈ range j, if h : i < n then Δ e ⟨i,h⟩ else 0)).trans
        (add_le_add (abs_add_le _ _) hsum)
    have hjbudget : budget j ≤ b := hbudget j hj
    linarith only [hh,hM e he j hj,hinit e he,hjbudget]
  intro j hj e he
  exact (hU j e he).trans (relative_gronwall_horizon U m₀ j
    (by linarith [hrem j hj]) (by positivity) hc (fun i hi => hrec i (hi.trans hj)))

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedy_relative_envelope
