module

public import R08ResourceMonitorDrift
public import R08GreedyRunDrift
public import R08PrefixFreedman
public import R08Gronwall

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- Compensated resource count on the original stopped greedy law. -/
def resourceMonitorMartingale (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (γ : ℝ) (k : ℕ → ℝ) (S : Finset E) :
    ℕ → (Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) → ℝ :=
  compensatedScore (fun _ : Fin n => frozenGreedyKernel w) (frozenGreedyIndex w γ)
    (fun (i : Fin n) => frozenGreedyStep w γ (k (i+1)))
    (initialGreedyState F H w (k 0)) (fun _ => resourceCount S)

set_option maxHeartbeats 1500000 in
/-- Conditional absolute-moment and jump bounds for the count
martingale, including the inactive transitions. On an open state the
same drift satisfies the normalized degree estimate. -/
theorem resource_monitor_run_step (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T) {γ m₀ Dmax : ℝ} (k : ℕ → ℝ)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1)
    (hF : (F.card : ℝ) = 3*m₀) (hthree : ∀ T ∈ H, T.card = 3)
    (S : Finset E) (g : ℕ) (hg : ∀ T ∈ H, (T ∩ S).card ≤ g)
    (hDmax : (S.card : ℝ) ≤ Dmax)
    (i : Fin n) (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (hk : 0 < k i) (hm : 0 < m₀-(i.val : ℝ)) :
    let P := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    let M := resourceMonitorMartingale F H w γ k S
    let x := frozenGreedyRun F H w γ k i ω
    let m := m₀-(i.val : ℝ)
    let Δ := adaptiveDrift (fun _ : Fin n => frozenGreedyKernel w) (frozenGreedyIndex w γ)
      (fun (j : Fin n) => frozenGreedyStep w γ (k (j+1))) (fun _ => resourceCount S) i x
    (∀ a, P i a ≠ 0 → |M (i+1) (Function.update ω i a)-M i ω| ≤ 2*g) ∧
      condAbsInc P M i ω ≤ 2*Dmax*(1+γ)/(m*(1-γ)) ∧
      (frozenGreedyOpen w γ x → ∀ U : ℝ, (∀ e ∈ x.free, |x.relative e| ≤ U) →
        |Δ+resourceCount S x/m| ≤ 2*U*resourceCount S x/(m*(1-γ))) := by
  intro P M x m Δ
  let p := frozenGreedyKernel w (frozenGreedyIndex w γ x)
  let d := fun a => resourceCount S (frozenGreedyStep w γ (k (i+1)) x a)-resourceCount S x
  have hp : IsPMF (frozenGreedyKernel w) := frozenGreedyKernel_isPMF w hw
  have hLive : x.live = H.filter (fun T => T ⊆ x.free) :=
    frozenGreedyRun_live F H w γ k ω i
  have hsub (T : Finset E) (hT : T ∈ x.live) : T ∈ H ∧ T ⊆ x.free := by
    rwa [hLive,mem_filter] at hT
  obtain ⟨hjump,hmoment⟩ := resource_monitor_step_bounds w x S g
    (fun T hT => (hsub T hT).2) (fun T hT => hg T (hsub T hT).1)
  change (∀ a, p a ≠ 0 → |d a| ≤ g) at hjump
  change (∑ a, p a*|d a|) = -Δ at hmoment
  have hmax : (∑ a, p a*|d a|) ≤ (g : ℝ) := calc
    _ ≤ ∑ a, p a*(g : ℝ) := by
      apply sum_le_sum
      intro a _
      by_cases h : p a = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hjump a h) (hp.1 _ _)
    _ = _ := by rw [← sum_mul,hp.2,one_mul]
  have hactive (hx : frozenGreedyOpen w γ x) (U : ℝ) (hU : ∀ e ∈ x.free, |x.relative e| ≤ U) :
      |Δ+resourceCount S x/m| ≤ 2*U*resourceCount S x/(m*(1-γ)) ∧
      -Δ ≤ resourceCount S x*(1+γ)/(m*(1-γ)) := by
    obtain ⟨hc,hload⟩ := frozenGreedyRun_running F H w hthree γ k ω i i.isLt.le hx.1
    have hcount : (x.free.card : ℝ) = 3*m := by
      have hc' : (x.free.card : ℝ)+3*i.val = F.card := by exact_mod_cast hc
      dsimp only [m]
      linarith
    have hload' (e : E) (he : e ∈ x.free) :
        availableLoad x.live w e = k i*(1+x.relative e) := by
      have hq := hload e he
      change x.relative e = availableLoad x.live w e/k i-1 at hq
      rw [hq]
      field_simp [hk.ne']
      ring
    exact active_resource_relative_drift w x S hx hγ hk hm hcount
      (fun T hT => ⟨(hsub T hT).2,hthree T (hsub T hT).1⟩) hload' hU
  have hmoment' : (∑ a, p a*|d a|) ≤ Dmax*(1+γ)/(m*(1-γ)) := by
    by_cases hx : frozenGreedyOpen w γ x
    · rw [hmoment]
      have hcard : resourceCount S x ≤ Dmax := by
        unfold resourceCount
        have hle : ((x.free ∩ S).card : ℝ) ≤ S.card := by
          exact_mod_cast card_le_card (inter_subset_right : x.free ∩ S ⊆ S)
        exact hle.trans hDmax
      have hden : 0 < m*(1-γ) := mul_pos hm (by linarith)
      exact (hactive hx γ hx.2.2).2.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) hden.le)
    · have hzero (a) : d a = 0 := sub_eq_zero.mpr (frozen_resource_increment w x S a hx)
      simp only [hzero,abs_zero,mul_zero,sum_const_zero]
      have hD : 0 ≤ Dmax := (by positivity : 0 ≤ (S.card : ℝ)).trans hDmax
      have hden : 0 < 1-γ := by linarith
      positivity
  have hBound {M0 : ℝ} (hM0 : (∑ a, p a*|d a|) ≤ M0) :
      (∀ a, P i a ≠ 0 → |M (i+1) (Function.update ω i a)-M i ω| ≤ g+M0) ∧
        condAbsInc P M i ω ≤ 2*M0 :=
    compensatedScore_step_bounds _ (fun _ => hp) (frozenGreedyIndex w γ)
      (fun (j : Fin n) => frozenGreedyStep w γ (k (j+1)))
      (initialGreedyState F H w (k 0)) (fun _ => resourceCount S) i ω hjump hM0
  refine ⟨?_,?_,fun hx U hU => (hactive hx U hU).1⟩
  · simpa only [two_mul] using (hBound hmax).1
  · have heq : 2*(Dmax*(1+γ)/(m*(1-γ))) = 2*Dmax*(1+γ)/(m*(1-γ)) := by ring
    rw [← heq]
    exact (hBound hmoment').2

end
end DLP.Round8

#print axioms DLP.Round8.resource_monitor_run_step
