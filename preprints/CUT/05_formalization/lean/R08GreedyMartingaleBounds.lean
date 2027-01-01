module

public import R08GreedyStepBounds

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- The conditional absolute moments and pointwise bounds on the
compensated physical trajectory. The remaining triple count comes
from the exact free-edge count, also when the bound is used after a
historical row death. -/
theorem frozenGreedyRow_centered_bounds (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T) {γ m₀ B : ℝ}
    (k : ℕ → ℝ) (R : Fin n → ℝ) (e : E)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hB : 0 ≤ B)
    (hwB : ∀ T ∈ H, w T ≤ B)
    (hF : (F.card : ℝ) = 3*m₀)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hlin : ∀ T ∈ H, ∀ C ∈ H, T ≠ C → (T ∩ C).card ≤ 1)
    (i : Fin n) (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (hk : 0 < k i) (hR : 1 ≤ R i) (hm : 0 < m₀-(i.val : ℝ))
    (hscale : R i*(1-1/(m₀-(i.val : ℝ)))^2 = 1)
    (hkNext : k (i+1) = k i/R i) :
    let P := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    let M := compensatedScore (fun _ : Fin n => frozenGreedyKernel w)
      (frozenGreedyIndex w γ) (fun (j : Fin n) => frozenGreedyStep w γ (k (j+1)))
      (initialGreedyState F H w (k 0)) (fun _ x => x.relative e)
    let J := 2*R i*(1/(m₀-(i.val : ℝ)))*(1+γ)+R i/k i*(3*B)
    let A := (R i/(m₀-(i.val : ℝ)))*(2*(1+γ)+2*(1+γ)^2/(1-γ))
    (∀ row, P i row ≠ 0 → |M (i+1) (Function.update ω i row)-M i ω| ≤ J+A) ∧
      condAbsInc P M i ω ≤ 2*A := by
  intro P M J A
  let x := frozenGreedyRun F H w γ k i ω
  have hlive : x.live = H.filter (fun T => T ⊆ x.free) := frozenGreedyRun_live F H w γ k ω i
  have hsub (T : Finset E) (hT : T ∈ x.live) : T ∈ H ∧ T ⊆ x.free := by
    rwa [hlive,mem_filter] at hT
  have hcount (hx : frozenGreedyOpen w γ x) :
      (x.free.card : ℝ) = 3*(m₀-(i.val : ℝ)) := by
    have hrun := (frozenGreedyRun_running F H w hthree γ k ω i i.isLt.le hx.1).1
    change x.free.card+3*i.val = F.card at hrun
    have hrun' : (x.free.card : ℝ)+3*i.val = F.card := by exact_mod_cast hrun
    linarith
  have hload (hx : frozenGreedyOpen w γ x) (f : E) (hf : f ∈ x.free) :
      availableLoad x.live w f = k i*(1+x.relative f) := by
    have heq := (frozenGreedyRun_running F H w hthree γ k ω i i.isLt.le hx.1).2 f hf
    change x.relative f = availableLoad x.live w f/k i-1 at heq
    rw [heq]
    field_simp [hk.ne']
    ring
  have ⟨hpoint,hmean⟩ := frozenGreedyStep_bounds w x e hγ₀ hγ hk hR hm hscale hB
    (fun T hT => ⟨hw T,hwB T (hsub T hT).1⟩) hcount hload
    (fun T hT => ⟨(hsub T hT).2,hthree T (hsub T hT).1⟩)
    (fun T hT C hC => hlin T (hsub T hT).1 C (hsub C hC).1)
  apply compensatedScore_step_bounds (fun _ => frozenGreedyKernel w)
    (fun _ => frozenGreedyKernel_isPMF w hw) (frozenGreedyIndex w γ)
    (fun (j : Fin n) => frozenGreedyStep w γ (k (j+1)))
    (initialGreedyState F H w (k 0)) (fun _ x => x.relative e) i ω
  · change ∀ a, frozenGreedyKernel w (frozenGreedyIndex w γ x) a ≠ 0 →
      |(frozenGreedyStep w γ (k (i+1)) x a).relative e-x.relative e| ≤ J
    rw [hkNext]
    exact hpoint
  · change (∑ a, frozenGreedyKernel w (frozenGreedyIndex w γ x) a*
      |(frozenGreedyStep w γ (k (i+1)) x a).relative e-x.relative e|) ≤ A
    rw [hkNext]
    exact hmean

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedyRow_centered_bounds
