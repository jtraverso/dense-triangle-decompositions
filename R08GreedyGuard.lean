module

public import R08GreedyRun

@[expose] public section

namespace DLP.Round8
open Finset

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- On a sample of positive weight the relative guard alone ensures
that the planned trajectory runs to its horizon. Exact free-edge
accounting and positive load rule out stopping for lack of a face. -/
theorem frozenGreedyRun_of_relative_guard (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T) (hthree : ∀ T ∈ H, T.card = 3)
    {γ : ℝ} (hγ : γ < 1) (k : ℕ → ℝ) (hk : ∀ i < n, 0 < k i)
    (hsize : 3*n ≤ F.card)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (hpos : ∀ i, decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w) i (ω i) ≠ 0)
    (hguard : ∀ i < n, ∀ e ∈ (frozenGreedyRun F H w γ k i ω).free,
      |(frozenGreedyRun F H w γ k i ω).relative e| ≤ γ) :
    ∀ i ≤ n, (frozenGreedyRun F H w γ k i ω).running = true := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hin : i < n := by omega
    let j : Fin n := ⟨i,hin⟩
    let x := frozenGreedyRun F H w γ k i ω
    have hx : x.running = true := ih hin.le
    obtain ⟨hc,hload⟩ := frozenGreedyRun_running F H w hthree γ k ω i hin.le hx
    have hfree : 0 < x.free.card := by
      change x.free.card+3*i = F.card at hc
      omega
    obtain ⟨e,he⟩ := card_pos.mp hfree
    have huy : 0 < 1+x.relative e := by linarith [(abs_le.mp (hguard i hin e he)).1]
    have heq : availableLoad x.live w e/k i = 1+x.relative e := by
      have heq := hload e he
      change x.relative e = availableLoad x.live w e/k i-1 at heq
      linarith
    have hZ : 0 < ∑ T ∈ x.live, w T := by
      have hp : 0 < availableLoad x.live w e :=
        (div_pos_iff_of_pos_right (hk i hin)).mp (heq.symm ▸ huy)
      exact hp.trans_le (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ => hw T))
    have hopen : frozenGreedyOpen w γ x := ⟨hx,hZ,hguard i hin⟩
    let s := frozenGreedyIndex w γ x
    let a := ω j s
    have hsupport : frozenGreedyKernel w s a ≠ 0 := by
      intro hzero
      exact hpos j (prod_eq_zero (mem_univ s) hzero)
    have hnext : frozenGreedyRun F H w γ k (i+1) ω =
        frozenGreedyStep w γ (k (i+1)) x a := by
      simp only [frozenGreedyRun,adaptiveState,dite_eq_left hin,x,a,j,s]
    rw [hnext]
    cases ha : a with
    | none =>
      exfalso
      exact hsupport (by simp [ha,s,frozenGreedyKernel,frozenGreedyIndex,hopen,hZ])
    | some T =>
      have hT : T ∈ x.live := by
        by_contra hT
        exact hsupport (by simp [ha,s,frozenGreedyKernel_active w hopen,hT])
      simp [frozenGreedyStep,hopen,hT]

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedyRun_of_relative_guard
