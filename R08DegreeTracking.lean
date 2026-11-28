module

public import R08ResourceMonitorRun
public import R08ContractiveMonitor

@[expose] public section

namespace DLP.Round8
open Finset

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

private theorem running_successor_open (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (i : ℕ) (hi : i < n)
    (hrun : (frozenGreedyRun F H w γ k (i+1) ω).running = true) :
    frozenGreedyOpen w γ (frozenGreedyRun F H w γ k i ω) := by
  by_contra h
  simp only [frozenGreedyRun,adaptiveState,dite_eq_left hi] at hrun
  change ¬frozenGreedyOpen w γ
    (adaptiveState (frozenGreedyIndex w γ) (fun j : Fin n => frozenGreedyStep w γ (k (j+1)))
      (initialGreedyState F H w (k 0)) i ω) at h
  simp [frozenGreedyStep,h] at hrun

theorem running_prefix_of_terminal (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    {j : ℕ} (hj : j ≤ n)
    (hrun : (frozenGreedyRun F H w γ k j ω).running = true) :
    ∀ i ≤ j, (frozenGreedyRun F H w γ k i ω).running = true := by
  induction j with
  | zero =>
    intro i hi
    have heq : i = 0 := by omega
    simpa only [heq] using hrun
  | succ j ih =>
    have hj' : j < n := by omega
    have hprev := (running_successor_open F H w γ k ω j hj' hrun).1
    intro i hi
    by_cases hh : i = j+1
    · subst i
      exact hrun
    · exact ih hj'.le hprev i (by omega)

set_option maxHeartbeats 1300000 in
/-- Track a monitor on trajectories that reach the chosen horizon and
obey the stronger relative guard. The count differs from its linear
mass profile by twice the maximum compensated fluctuation plus the
summed drift error. -/
theorem resource_degree_tracking (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T) {γ m₀ U Dmax lam : ℝ}
    (k : ℕ → ℝ) (hγ₀ : 0 ≤ γ) (hγ : γ < 1)
    (hF : (F.card : ℝ) = 3*m₀) (hthree : ∀ T ∈ H, T.card = 3)
    (S : Finset E) (g : ℕ) (hg : ∀ T ∈ H, (T ∩ S).card ≤ g)
    (hDmax : (S.card : ℝ) ≤ Dmax)
    (hm : 1 ≤ m₀-n) (hk : ∀ i : Fin n, 0 < k i)
    (hU₀ : 0 ≤ U) (hlam : 0 ≤ lam)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) :
    let Y := frozenGreedyRun F H w γ k
    let M := resourceMonitorMartingale (n := n) F H w γ k S
    (Y n ω).running = true →
    (∀ i < n, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ U) →
    (∀ i ≤ n, |M i ω-M 0 ω| ≤ lam) →
    ∀ j ≤ n,
      |resourceCount S (Y j ω)-resourceCount S (Y 0 ω)*((m₀-(j : ℝ))/m₀)| ≤
        2*lam+(2*U*Dmax/(1-γ))*(Real.log m₀-Real.log (m₀-(j : ℝ))) := by
  intro Y M hr hU hM
  let D (i : ℕ) := resourceCount S (Y i ω)
  let ref (i : ℕ) := D 0*((m₀-(i : ℝ))/m₀)
  let Δ (i : Fin n) := adaptiveDrift (fun _ : Fin n => frozenGreedyKernel w) (frozenGreedyIndex w γ)
    (fun j : Fin n => frozenGreedyStep w γ (k (j+1))) (fun _ => resourceCount S) i (Y i ω)
  let err (i : ℕ) := if h : i < n then Δ ⟨i,h⟩+D i/(m₀-(i : ℝ)) else 0
  let ρ (i : ℕ) := 1-1/(m₀-(i : ℝ))
  have hm₀ : 0 < m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrem (i : ℕ) (hi : i ≤ n) : 1 ≤ m₀-(i : ℝ) := by
    have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
    linarith
  have href₀ : ref 0 = D 0 := by simp [ref,hm₀.ne']
  have href (i : ℕ) (hi : i < n) : ref (i+1) = ρ i*ref i := by
    have hi' : 0 < m₀-(i : ℝ) := by linarith [hrem i hi.le]
    dsimp only [ref,ρ]
    rw [Nat.cast_add,Nat.cast_one]
    field_simp [hm₀.ne',hi'.ne']
    ring
  have hΔeq (i : ℕ) (hi : i < n) :
      D (i+1)-D i = M (i+1) ω-M i ω+Δ ⟨i,hi⟩ := by
    simp only [D,M,Δ,Y,frozenGreedyRun,resourceMonitorMartingale,compensatedScore,
      sum_range_succ,dite_eq_left hi]
    ring
  have hstep (i : ℕ) (hi : i < n) :
      (D (i+1)-ref (i+1)) =
        ρ i*(D i-ref i)+(M (i+1) ω-M 0 ω)-(M i ω-M 0 ω)+err i := by
    rw [href i hi]
    simp only [err,dite_eq_left hi,mul_sub]
    have hh := hΔeq i hi
    have hρD : ρ i*D i+D i/(m₀-(i : ℝ)) = D i := by dsimp only [ρ]; ring
    linarith only [hh,hρD]
  have hρ (i : ℕ) (hi : i < n) : 0 ≤ ρ i ∧ ρ i ≤ 1 := by
    dsimp only [ρ]
    have hh := hrem i hi.le
    have hp : 0 < m₀-(i : ℝ) := by linarith
    have hh' : 1/(m₀-(i : ℝ)) ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hh)
    exact ⟨by linarith,by linarith [one_div_nonneg.mpr hp.le]⟩
  have hD (i : ℕ) : D i ≤ Dmax := by
    have h : ((Y i ω).free ∩ S).card ≤ S.card := card_le_card inter_subset_right
    have hle : ((Y i ω).free ∩ S).card ≤ S.card := h
    have hreal : (((Y i ω).free ∩ S).card : ℝ) ≤ S.card := by exact_mod_cast hle
    exact hreal.trans hDmax
  have hErr (i : ℕ) (hi : i < n) :
      |err i| ≤ (2*U*Dmax/(1-γ))*(1/(m₀-(i : ℝ))) := by
    have hm' : 0 < m₀-(i : ℝ) := by linarith [hrem i hi.le]
    have hγ' : 0 < 1-γ := by linarith
    have hiRun := running_prefix_of_terminal F H w γ k ω (le_rfl : n ≤ n) hr (i+1) (by omega)
    have hiOpen := running_successor_open F H w γ k ω i hi hiRun
    have hh := (resource_monitor_run_step F H w hw k hγ₀ hγ hF hthree S g hg hDmax
      ⟨i,hi⟩ ω (hk ⟨i,hi⟩) hm').2.2 hiOpen U (hU i hi)
    change |Δ ⟨i,hi⟩+D i/(m₀-(i : ℝ))| ≤ 2*U*D i/((m₀-(i : ℝ))*(1-γ)) at hh
    simp only [err,dite_eq_left hi]
    refine hh.trans ?_
    rw [show (2*U*Dmax/(1-γ))*(1/(m₀-(i : ℝ))) =
        2*U*Dmax/((m₀-(i : ℝ))*(1-γ)) by field_simp [hm'.ne',hγ'.ne'] <;> ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hD i) (by positivity))
      (mul_nonneg hm'.le hγ'.le)
  intro j hj
  have hf := contractive_monitor_error (fun i => D i-ref i) (fun i => M i ω-M 0 ω) err ρ n
    hlam (by rw [href₀,sub_self]) (by simp) hρ hM hstep j hj
  refine hf.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ i ∈ range j, (2*U*Dmax/(1-γ))*(1/(m₀-(i : ℝ))) :=
      sum_le_sum (fun i hi => hErr i ((mem_range.mp hi).trans_le hj))
    _ = _ := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_inverse_remaining_mass m₀ j (by linarith [hrem j hj]))
      (by
        have hD₀ : 0 ≤ Dmax := (Nat.cast_nonneg (α := ℝ) S.card).trans hDmax
        have hγ' : 0 < 1-γ := by linarith
        positivity)

end
end DLP.Round8

#print axioms DLP.Round8.running_prefix_of_terminal
#print axioms DLP.Round8.resource_degree_tracking
