module

public import R08GreedyStepBounds

@[expose] public section

namespace DLP.Round8
open Finset

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Quantitative drift of a surviving row of the actual transition.
The average in this bound is the kernel used by the exposure martingale. -/
theorem frozenGreedyStep_drift_le (w : Finset E → ℝ) {γ k R m B U : ℝ}
    (x : FrozenGreedyState E) {e : E}
    (hx : frozenGreedyOpen w γ x) (he : e ∈ x.free)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hk : 0 < k) (hR : 0 ≤ R) (hm : 1 ≤ m)
    (hscale : R*(1-1/m)^2 = 1) (hw : ∀ T ∈ x.live, 0 ≤ w T ∧ w T ≤ B)
    (hF : (x.free.card : ℝ) = 3*m)
    (hload : ∀ f ∈ x.free, availableLoad x.live w f = k*(1+x.relative f))
    (hH : ∀ T ∈ x.live, T ⊆ x.free ∧ T.card = 3)
    (hlin : ∀ T ∈ x.live, ∀ T' ∈ x.live, T ≠ T' → (T ∩ T').card ≤ 1)
    (hU : ∀ f ∈ x.free, |x.relative f| ≤ U) :
    let p := frozenGreedyKernel w (frozenGreedyIndex w γ x)
    let Δ := fun a => (frozenGreedyStep w γ (k/R) x a).relative e-x.relative e
    let h : ℝ := 1/m
    |∑ a, p a*Δ a| ≤ R*(1+γ)*(4*h*U/(1-γ)+2*h*B/(k*(1-γ))+
      h^2*(1+2*(1+γ)/(1-γ))) := by
  intro p Δ h
  have hR' : R ≠ 0 := by
    rintro rfl
    simp at hscale
  change |∑ a, frozenGreedyKernel w (frozenGreedyIndex w γ x) a*Δ a| ≤ _
  rw [frozenGreedyKernel_sum w hx]
  calc
    _ = |∑ T ∈ x.live, (w T/(∑ U ∈ x.live, w U))*
        (if e ∈ T then 0 else (R-1)*(1+x.relative e)-R/k*liveLoadLoss x.live w e T)| := by
      apply congrArg abs
      apply sum_congr rfl
      intro T hT
      unfold Δ
      rw [frozenGreedyStep_relative_increment w hx he hT hk.ne' hR' (hload e he)]
    _ ≤ _ := physical_weighted_drift_le x.free x.live w e x.relative he hk hm hR hscale
      hγ₀ hγ hF hH hlin hload hx.2.2 hU hw

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedyStep_drift_le
