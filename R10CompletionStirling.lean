module

public import R10CompletionLowerBound
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle ComplexIncidence Round8 Pseudorandom

/-- After accounting for prefix orders, the quadratic reference
product gives the linear entropy correction and a residual-mass loss. -/
theorem quadratic_count_factorial (m t : ℕ) (hm : 0 < m) (ht : t ≤ m) :
    Real.log (t.factorial : ℝ) -
      (3*(Real.log (m.factorial : ℝ)-Real.log ((m-t).factorial : ℝ)) - 2*t*Real.log m) ≤
      2*(m : ℝ)+((m-t : ℕ) : ℝ)*Real.log m := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl := Stirling.le_log_factorial_stirling hm.ne'
  have hl' : (m : ℝ)*Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
    have hπ : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith only [hl,hπ,Real.log_nonneg hm₁]
  have ht' : Real.log (t.factorial : ℝ) ≤ Real.log (m.factorial : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le ht)
  have hr : (m-t).factorial ≤ m^(m-t) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hr' : Real.log ((m-t).factorial : ℝ) ≤ ((m-t : ℕ) : ℝ)*Real.log m := by
    have h := Real.log_le_log (x := ((m-t).factorial : ℝ)) (y := (m : ℝ)^(m-t))
      (by positivity) (by exact_mod_cast hr)
    simpa only [Real.log_pow] using h
  rw [Nat.cast_sub ht] at hr' ⊢
  linarith only [hl',ht',hr']

/-- Convert the finite completion-count bound into a logarithmic
lower bound when the good trajectories have probability at least one half. -/
theorem completion_log_lower (m t D : ℕ) (hm : 0 < m) (ht : t ≤ m)
    (b N S err prob : ℝ) (hp : (1/2 : ℝ) ≤ prob)
    (hcount : prob ≤ (D : ℝ)*(t.factorial : ℝ)*Real.exp ((b-t)*Real.log N - S -
      (3*(Real.log (m.factorial : ℝ)-Real.log ((m-t).factorial : ℝ)) - 2*t*Real.log m) + err)) :
    S-2*(m : ℝ) - ((b-t)*Real.log N + ((m-t : ℕ) : ℝ)*Real.log m + err + Real.log 2) ≤ Real.log D := by
  have hp' : 0 < prob := by linarith
  have hD : 0 < (D : ℝ) := by
    by_contra! h
    have hD₀ : (D : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg D)
    rw [hD₀,zero_mul,zero_mul] at hcount
    exact hp'.not_ge hcount
  have hlog := Real.log_le_log hp' hcount
  rw [Real.log_mul (mul_ne_zero hD.ne' (by positivity)) (Real.exp_pos _).ne',
    Real.log_mul hD.ne' (by positivity),Real.log_exp] at hlog
  have hhalf := Real.log_le_log (x := (1/2 : ℝ)) (by norm_num) hp
  rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,zero_sub] at hhalf
  linarith only [hlog,hhalf,quadratic_count_factorial m t hm ht]

noncomputable section
open Classical

set_option maxHeartbeats 1900000 in
/-- Finite Gibbs-entropy lower bound for the number of exact completions.
The completion hypothesis supplies the construction and its literal readback. -/
theorem gibbs_completion_log_lower {V : Type*} [Fintype V] [DecidableEq V] {n t m : ℕ}
    (C : Complex V) (x : Face C → ℝ) (q : UnorderedEdge C → ℝ)
    {B γ : ℝ} (hN : 0 < C.order) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hx : ∀ u, 0 < x u) (hxLoad : ∀ e, ∑ u, unorderedMatrix C e u*x u = 1)
    (hg : ∀ u, Real.log (C.order*x u) = ∑ e, unorderedMatrix C e u*q e) (hB : ∀ e, |q e| ≤ B)
    (w : Finset (Sym2 V) → ℝ) (hw : ∀ T, 0 ≤ w T) (hwx : ∀ u : Face C, w (triEdges u.val) = x u)
    (ht : t ≤ n) (hm : t ≤ m) (hmpos : 0 < m) (hbm : (m : ℝ) ≤ (C.graph.edgeFinset.card : ℝ)/3)
    (hbm' : (C.graph.edgeFinset.card : ℝ)/3 ≤ (m : ℝ)+1)
    (completions : Finset (Finset (Finset (Sym2 V))))
    (good : (Fin n → (Finset (Finset (Sym2 V)) × Bool) → Option (Finset (Sym2 V))) → Prop) :
    let E := C.graph.edgeFinset
    let H := C.faces.image triEdges
    let b := (E.card : ℝ)/3
    let k := relativeScale b
    let Y := frozenGreedyRun E H w γ k
    let p := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    (∀ ω, good ω → (Y t ω).running = true) →
    (∀ ω, good ω → ∀ i : Fin t, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ γ) →
    (∀ ω, good ω → ∃ D ∈ completions, D.filter (· ⊆ E) = frozenGreedyPrefix E H w γ k ω t) →
    (1/2 : ℝ) ≤ pProb p good →
    let err := (t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t)+((E.card-3*t : ℕ) : ℝ)*B
    (∑ u, Real.negMulLog (x u))-2*b -
      ((b-t)*Real.log C.order+((m-t : ℕ) : ℝ)*Real.log m+err+Real.log 2) ≤ Real.log completions.card := by
  intro E H b k Y p hrun hguard hcomplete hp err
  have hcount := gibbs_completion_count_lower C x q hN hγ hγ₁ hx hxLoad hg hB w hw hwx
    ht hm hbm hbm' completions good hrun hguard hcomplete
  have hlog := completion_log_lower m t completions.card hmpos hm b C.order
    (∑ u, Real.negMulLog (x u)) err (pProb p good) hp hcount
  change (m : ℝ) ≤ b at hbm
  linarith only [hlog,hbm]

end

end DLP.R10

#print axioms DLP.R10.quadratic_count_factorial
#print axioms DLP.R10.completion_log_lower
#print axioms DLP.R10.gibbs_completion_log_lower
