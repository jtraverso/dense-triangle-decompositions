module

public import R08GreedyDriftBound
public import R08GreedyRun

@[expose] public section

namespace DLP.Round8
open Finset

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- Frozen and active steps both preserve the inclusion of the
current free rows in the original free set. -/
theorem frozenGreedyRun_free_subset (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) (i : ℕ) :
    (frozenGreedyRun F H w γ k i ω).free ⊆ F := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih =>
    dsimp only [frozenGreedyRun] at ih ⊢
    simp only [adaptiveState]
    split
    · generalize adaptiveState _ _ _ i ω = x at *
      generalize ω _ _ = a
      by_cases h : frozenGreedyOpen w γ x
      · cases a with
        | none => simpa [frozenGreedyStep,h] using ih
        | some T =>
          by_cases hT : T ∈ x.live
          · simp only [frozenGreedyStep,ite_eq_left h,ite_eq_left hT]
            exact sdiff_subset.trans ih
          · simpa [frozenGreedyStep,h,hT] using ih
      · simpa [frozenGreedyStep,h] using ih
    · exact ih

def driftGrowth (γ R m : ℝ) : ℝ := 4*R*(1+γ)/(1-γ)/m

def driftRemainder (γ R m k B : ℝ) : ℝ :=
  R*(1+γ)*(2*(1/m)*B/(k*(1-γ))+(1/m)^2*(1+2*(1+γ)/(1-γ)))

/-- The actual compensator uses the explicit drift coefficient and
remainder, including histories that have stopped and rows that died. -/
theorem frozenGreedyRun_drift_le (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T) {γ m₀ B : ℝ}
    (k : ℕ → ℝ) (R : Fin n → ℝ) (e : E)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hB : 0 ≤ B)
    (hwB : ∀ T ∈ H, w T ≤ B) (hF : (F.card : ℝ) = 3*m₀)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hlin : ∀ T ∈ H, ∀ C ∈ H, T ≠ C → (T ∩ C).card ≤ 1)
    (i : Fin n) (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (hk : 0 < k i) (hR : 0 ≤ R i) (hm : 1 ≤ m₀-(i.val : ℝ))
    (hscale : R i*(1-1/(m₀-(i.val : ℝ)))^2 = 1)
    (hkNext : k (i+1) = k i/R i) {U : ℝ} (hU₀ : 0 ≤ U)
    (hU : ∀ f ∈ F, |(frozenGreedyRun F H w γ k i ω).relative f| ≤ U) :
    let x := frozenGreedyRun F H w γ k i ω
    let m := m₀-(i.val : ℝ)
    |adaptiveDrift (fun _ => frozenGreedyKernel w) (frozenGreedyIndex w γ)
      (fun j : Fin n => frozenGreedyStep w γ (k (j+1))) (fun _ y => y.relative e) i x| ≤
      driftGrowth γ (R i) m*U+driftRemainder γ (R i) m (k i) B := by
  intro x m
  by_cases h : frozenGreedyOpen w γ x ∧ e ∈ x.free
  · obtain ⟨hx,he⟩ := h
    obtain ⟨hc,hload⟩ := frozenGreedyRun_running F H w hthree γ k ω i i.isLt.le hx.1
    have hcount : (x.free.card : ℝ) = 3*m := by
      have hc' : (x.free.card : ℝ)+3*i.val = F.card := by exact_mod_cast hc
      dsimp only [m]
      linarith
    have hload' (j : E) (hj : j ∈ x.free) :
        availableLoad x.live w j = k i*(1+x.relative j) := by
      have hq := hload j hj
      change x.relative j = availableLoad x.live w j/k i-1 at hq
      rw [hq]
      field_simp [hk.ne']
      ring
    have hl : x.live = H.filter (fun T => T ⊆ x.free) := frozenGreedyRun_live F H w γ k ω i
    have hsub (T : Finset E) (hT : T ∈ x.live) : T ∈ H ∧ T ⊆ x.free := by
      rwa [hl,mem_filter] at hT
    have hbound := frozenGreedyStep_drift_le w x hx he hγ₀ hγ hk hR hm hscale
      (fun T hT => ⟨hw T,hwB T (hsub T hT).1⟩) hcount hload'
      (fun T hT => ⟨(hsub T hT).2,hthree T (hsub T hT).1⟩)
      (fun T hT C hC => hlin T (hsub T hT).1 C (hsub C hC).1)
      (fun f hf => hU f (frozenGreedyRun_free_subset F H w γ k ω i hf))
    have hEq : R i*(1+γ)*(4*(1/m)*U/(1-γ)+2*(1/m)*B/(k i*(1-γ))+
        (1/m)^2*(1+2*(1+γ)/(1-γ))) =
        driftGrowth γ (R i) m*U+driftRemainder γ (R i) m (k i) B := by
      unfold driftGrowth driftRemainder
      ring
    rw [← hEq]
    change |∑ a, frozenGreedyKernel w (frozenGreedyIndex w γ x) a*
      ((frozenGreedyStep w γ (k (i+1)) x a).relative e-x.relative e)| ≤ _
    rw [hkNext]
    exact hbound
  · have hf : ¬frozenGreedyOpen w γ x ∨ e ∉ x.free := not_and_or.mp h
    have hd : adaptiveDrift (fun _ => frozenGreedyKernel w) (frozenGreedyIndex w γ)
        (fun j : Fin n => frozenGreedyStep w γ (k (j+1))) (fun _ y => y.relative e) i x = 0 := by
      unfold adaptiveDrift
      apply sum_eq_zero
      intro a _
      change frozenGreedyKernel w (frozenGreedyIndex w γ x) a*
        ((frozenGreedyStep w γ (k (i+1)) x a).relative e-x.relative e) = 0
      rw [frozenGreedyStep_relative_of_frozen w hf a,sub_self,mul_zero]
    rw [hd,abs_zero]
    have hm' : 0 < m := by change 1 ≤ m at hm; linarith
    have hγ' : 0 < 1-γ := by linarith
    unfold driftGrowth driftRemainder
    positivity

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedyRun_free_subset
#print axioms DLP.Round8.frozenGreedyRun_drift_le
