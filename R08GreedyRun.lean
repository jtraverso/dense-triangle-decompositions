module

public import R08FrozenGreedy

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

def initialGreedyState (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (k : ℝ) : FrozenGreedyState E :=
  let P := H.filter (fun T => T ⊆ F)
  ⟨F,P,(fun e => if e ∈ F then availableLoad P w e/k-1 else 0),true⟩

def frozenGreedyRun (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (γ : ℝ) (k : ℕ → ℝ) :
    ℕ → (Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) → FrozenGreedyState E :=
  adaptiveState (frozenGreedyIndex w γ)
    (fun (i : Fin n) => frozenGreedyStep w γ (k (i+1)))
    (initialGreedyState F H w (k 0))

/-- At every history, including frozen histories, the live family is
the original family restricted to the remaining free resources. -/
theorem frozenGreedyRun_live (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) (i : ℕ) :
    let x := frozenGreedyRun F H w γ k i ω
    x.live = H.filter (fun T => T ⊆ x.free) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    dsimp only [frozenGreedyRun] at ih ⊢
    simp only [adaptiveState]
    split
    · apply frozenGreedyStep_preserves_live
      exact ih
    · exact ih

/-- Along a running history, the free rows agree with their current
relative loads, and exactly three resources were removed at each step. -/
theorem frozenGreedyRun_running (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (hH : ∀ T ∈ H, T.card = 3) (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) (i : ℕ) (hi : i ≤ n) :
    let x := frozenGreedyRun F H w γ k i ω
    x.running = true →
      x.free.card+3*i = F.card ∧
      ∀ e ∈ x.free, x.relative e = availableLoad x.live w e/k i-1 := by
  induction i with
  | zero =>
    dsimp only [frozenGreedyRun,adaptiveState,initialGreedyState]
    intro _
    exact ⟨by omega,fun _ he => ite_eq_left he⟩
  | succ i ih =>
    have hi' : i < n := by omega
    let x := frozenGreedyRun F H w γ k i ω
    let a := ω ⟨i,hi'⟩ (frozenGreedyIndex w γ x)
    have hnext : frozenGreedyRun F H w γ k (i+1) ω =
        frozenGreedyStep w γ (k (i+1)) x a := by
      simp only [frozenGreedyRun,adaptiveState,dite_eq_left hi',x,a]
    dsimp only
    rw [hnext]
    by_cases hopen : frozenGreedyOpen w γ x
    · cases a with
      | none => simp [frozenGreedyStep,hopen]
      | some C =>
        by_cases hC : C ∈ x.live
        · have hl : x.live = H.filter (fun T => T ⊆ x.free) := frozenGreedyRun_live F H w γ k ω i
          have hCf : C ∈ H.filter (fun T => T ⊆ x.free) := hl ▸ hC
          obtain ⟨hCH,hsub⟩ := mem_filter.mp hCf
          have hC₃ := hH C hCH
          have hc := (frozenGreedyStep_active w (kNext := k (i+1)) hopen hC hsub hC₃).1
          have hprev := (ih hi'.le hopen.1).1
          change x.free.card+3*i = F.card at hprev
          intro _
          refine ⟨by omega,?_⟩
          intro e he
          simp only [frozenGreedyStep,ite_eq_left hopen,ite_eq_left hC] at he ⊢
          rw [ite_eq_left he]
        · simp [frozenGreedyStep,hopen,hC]
    · simp [frozenGreedyStep,hopen]

theorem frozenGreedyRun_conditional (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T) (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) (i : Fin n)
    (f : FrozenGreedyState E → ℝ) :
    let x := frozenGreedyRun F H w γ k i ω
    (∑ row, decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w) i row *
      f (frozenGreedyRun F H w γ k (i+1) (Function.update ω i row))) =
      ∑ a, frozenGreedyKernel w (frozenGreedyIndex w γ x) a *
        f (frozenGreedyStep w γ (k (i+1)) x a) :=
  adaptiveState_conditional (fun _ => frozenGreedyKernel w)
    (fun _ => frozenGreedyKernel_isPMF w hw) (frozenGreedyIndex w γ)
    (fun (i : Fin n) => frozenGreedyStep w γ (k (i+1)))
    (initialGreedyState F H w (k 0)) i ω f

/-- Each frozen relative row, after compensation, is an exposure
martingale on the same table space that realizes the physical greedy. -/
theorem frozenGreedyRow_martingale (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T) (γ : ℝ) (k : ℕ → ℝ) (e : E) :
    IsExposureMartingale (decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w))
      (compensatedScore (fun _ : Fin n => frozenGreedyKernel w) (frozenGreedyIndex w γ)
        (fun (i : Fin n) => frozenGreedyStep w γ (k (i+1)))
        (initialGreedyState F H w (k 0)) (fun _ x => x.relative e)) :=
  compensatedScore_martingale (fun _ => frozenGreedyKernel w)
    (fun _ => frozenGreedyKernel_isPMF w hw) (frozenGreedyIndex w γ)
    (fun (i : Fin n) => frozenGreedyStep w γ (k (i+1)))
    (initialGreedyState F H w (k 0)) (fun _ x => x.relative e)

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedyRun_live
#print axioms DLP.Round8.frozenGreedyRun_running
#print axioms DLP.Round8.frozenGreedyRun_conditional
#print axioms DLP.Round8.frozenGreedyRow_martingale
