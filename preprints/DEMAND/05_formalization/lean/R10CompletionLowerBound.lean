module

public import R10GreedyPrefixEntropyLaw
public import R08CompletionCounting

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle ComplexIncidence Round8 Pseudorandom

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {n t m : ℕ}

set_option maxHeartbeats 2200000 in
/-- Quantitative lower bound on a family of completions with literal
readback in the greedy subhost. The good-event probability appears on
the original trajectory space. -/
theorem gibbs_completion_count_lower (C : Complex V) (x : Face C → ℝ) (q : UnorderedEdge C → ℝ)
    {B γ : ℝ} (hN : 0 < C.order) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hx : ∀ u, 0 < x u) (hxLoad : ∀ e, ∑ u, unorderedMatrix C e u*x u = 1)
    (hg : ∀ u, Real.log (C.order*x u) = ∑ e, unorderedMatrix C e u*q e) (hB : ∀ e, |q e| ≤ B)
    (w : Finset (Sym2 V) → ℝ) (hw : ∀ T, 0 ≤ w T) (hwx : ∀ u : Face C, w (triEdges u.val) = x u)
    (ht : t ≤ n) (hm : t ≤ m) (hbm : (m : ℝ) ≤ (C.graph.edgeFinset.card : ℝ)/3)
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
    let K := 3*(Real.log (m.factorial : ℝ)-Real.log ((m-t).factorial : ℝ)) - 2*t*Real.log m
    let err := (t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t)+((E.card-3*t : ℕ) : ℝ)*B
    pProb p good ≤ (completions.card : ℝ) * (t.factorial : ℝ) *
      Real.exp ((b-t)*Real.log C.order - (∑ u, Real.negMulLog (x u)) - K + err) := by
  intro E H b k Y p hrun hguard hcomplete K err
  have hsize : ∀ T ∈ H, T.card = 3 :=
    (physical_live_triangle_system C.faces (fun S hS => (C.face_valid S hS).card_eq)).1
  let M := Real.exp ((b-t)*Real.log C.order - (∑ u, Real.negMulLog (x u)) - K + err)
  refine greedy_readback_count E H w hw hsize γ k ht completions good hrun hcomplete M (Real.exp_pos _).le ?_
  intro T hT
  obtain ⟨ω₀,hω,he⟩ := hT
  have hT' (i : Fin t) : frozenGreedyChoice E H w γ k ω₀ (Fin.castLE ht i) = some (T i) := by
    let j := Fin.castLE ht i
    have hi : j.val < t := i.isLt
    have hr := running_prefix_of_terminal E H w γ k ω₀ ht (hrun ω₀ hω) (j+1) (by omega)
    obtain ⟨S,_,hS,_,_⟩ := runningGreedy_choice E H w γ k ω₀ j hr
    have hi' := congrFun he i
    change (frozenGreedyChoice E H w γ k ω₀ j).getD ∅ = T i at hi'
    rw [hS,Option.getD_some] at hi'
    exact hS.trans (congrArg some hi')
  let U := (univ : Finset (UnorderedEdge C)).filter (fun e => e.val ∈ (Y t ω₀).free)
  have hfree : (Y t ω₀).free.card + 3*t = E.card :=
    (frozenGreedyRun_running E H w hsize γ k ω₀ t ht (hrun ω₀ hω)).1
  have himage : U.image Subtype.val = (Y t ω₀).free := by
    ext e
    constructor
    · intro he'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he'
      exact (mem_filter.mp hu).2
    · intro he'
      exact mem_image.mpr ⟨⟨e,frozenGreedyRun_free_subset E H w γ k ω₀ t he'⟩,
        mem_filter.mpr ⟨mem_univ _,he'⟩,rfl⟩
  have hUc : U.card = E.card-3*t := by
    rw [← card_image_of_injective U Subtype.val_injective,himage]
    omega
  have h := physical_greedy_prefix_entropy_law C x q hN hγ hγ₁ hx hxLoad hg hB w hw hwx ω₀
    ht hm hbm hbm' T (hrun ω₀ hω) hT' (hguard ω₀ hω)
  let P := pProb p (fun ω => ∀ i : Fin t, frozenGreedyChoice E H w γ k ω (Fin.castLE ht i) = some (T i))
  change |Real.log P-((b-t)*Real.log C.order - (∑ u, Real.negMulLog (x u)) - K)| ≤
      (t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t)+(U.card : ℝ)*B at h
  rw [hUc] at h
  exact Real.le_exp_of_log_le (by linarith only [(abs_le.mp h).2])

end
end DLP.R10

#print axioms DLP.R10.gibbs_completion_count_lower
