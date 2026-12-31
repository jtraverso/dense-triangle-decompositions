module

public import R10GreedyGibbsPrefix
public import R08GreedyQuadraticLikelihood
public import R08OrderedPrefixPacking
public import R08GreedyMassDeviation

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle ComplexIncidence Round8 Pseudorandom

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {n t m : ℕ}

set_option maxHeartbeats 2100000 in
/-- Relate the log probability of the ordered physical prefix to the
Gibbs entropy of its own host. The error includes the live-mass
deviations and the potentials on the free physical edges. -/
theorem physical_greedy_prefix_entropy_law (C : Complex V) (x : Face C → ℝ)
    (q : UnorderedEdge C → ℝ) {B γ : ℝ} (hN : 0 < C.order) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hx : ∀ u, 0 < x u) (hxLoad : ∀ e, ∑ u, unorderedMatrix C e u*x u = 1)
    (hg : ∀ u, Real.log (C.order*x u) = ∑ e, unorderedMatrix C e u*q e) (hB : ∀ e, |q e| ≤ B)
    (w : Finset (Sym2 V) → ℝ) (hw : ∀ T, 0 ≤ w T) (hwx : ∀ u : Face C, w (triEdges u.val) = x u)
    (ω₀ : Fin n → (Finset (Finset (Sym2 V)) × Bool) → Option (Finset (Sym2 V)))
    (ht : t ≤ n) (hm : t ≤ m) (hbm : (m : ℝ) ≤ (C.graph.edgeFinset.card : ℝ)/3)
    (hbm' : (C.graph.edgeFinset.card : ℝ)/3 ≤ (m : ℝ)+1)
    (T : Fin t → Finset (Sym2 V)) :
    let E := C.graph.edgeFinset
    let H := C.faces.image triEdges
    let b := (E.card : ℝ)/3
    let k := relativeScale b
    let Y := frozenGreedyRun E H w γ k
    let U := (univ : Finset (UnorderedEdge C)).filter (fun e => e.val ∈ (Y t ω₀).free)
    let P := pProb (decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)) (fun ω => ∀ i : Fin t,
      frozenGreedyChoice E H w γ k ω (Fin.castLE ht i) = some (T i))
    (Y t ω₀).running = true →
    (∀ i, frozenGreedyChoice E H w γ k ω₀ (Fin.castLE ht i) = some (T i)) →
    (∀ i : Fin t, ∀ e ∈ (Y i ω₀).free, |(Y i ω₀).relative e| ≤ γ) →
    |Real.log P - ((b-t)*Real.log C.order - (∑ u, Real.negMulLog (x u)) -
      (3*(Real.log (m.factorial : ℝ)-Real.log ((m-t).factorial : ℝ)) - 2*t*Real.log m))| ≤
      (t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t)+(U.card : ℝ)*B := by
  intro E H b k Y U P hrun hT hguard
  have hsize : ∀ T ∈ H, T.card = 3 :=
    (physical_live_triangle_system C.faces (fun S hS => (C.face_valid S hS).card_eq)).1
  have hwT (i : Fin t) : 0 < w (T i) := by
    let j := Fin.castLE ht i
    have hi : j.val < t := i.isLt
    have hr := running_prefix_of_terminal E H w γ k ω₀ ht hrun (j+1) (by omega)
    obtain ⟨S,hS,hchoice,_,_⟩ := runningGreedy_choice E H w γ k ω₀ j hr
    have heq : S = T i := Option.some.inj (hchoice.symm.trans (hT i))
    obtain ⟨R,hR,hRS⟩ := mem_image.mp (show S ∈ C.faces.image triEdges from hS)
    rw [← heq,← hRS,hwx ⟨R,hR⟩]
    exact hx ⟨R,hR⟩
  have hM : (E.card : ℝ) = 3*b := by dsimp only [b]; ring
  have htb : (t : ℝ) ≤ b := (by exact_mod_cast hm : (t : ℝ) ≤ m).trans hbm
  obtain ⟨d,hd,hZ⟩ := runningGreedy_quadratic_mass_deviations E H hM hsize w γ ω₀ ht htb hrun hguard
  have hl := runningGreedy_quadratic_log_probability E H w hw hN hγ hγ₁ ω₀ ht hm hbm hbm' hrun T hT hwT d hd hZ
  let D := frozenGreedyPrefix E H w γ k ω₀ t
  obtain ⟨⟨e,he⟩,_⟩ := runningGreedy_prefix_order E H w hsize γ k ω₀ t ht hrun T hT
  let f (S : Finset (Sym2 V)) := Real.log (C.order*w S)
  have hsum : (∑ i, f (T i)) = ∑ S ∈ D, f S := by
    calc
      _ = ∑ i, f (e i).val := sum_congr rfl (fun i _ => by rw [he])
      _ = ∑ u : ↥D, f u.val := Equiv.sum_comp e (fun u : ↥D => f u.val)
      _ = _ := sum_attach D f
  have hgibbs := (physical_greedy_prefix_gibbs_score C x q (γ := γ) hN hx hxLoad hg hB w hwx k ω₀ t ht hrun).2
  let K := 3*(Real.log (m.factorial : ℝ)-Real.log ((m-t).factorial : ℝ)) - 2*t*Real.log m
  let g := b*Real.log C.order - ∑ u, Real.negMulLog (x u)
  let a := ∑ i, f (T i)
  have h₁ : |Real.log P - (a - t*Real.log C.order - K)| ≤ t*(γ/(1-γ))+5*t/((m : ℝ)+1-t) := hl
  have h₂ : |a-g| ≤ (U.card : ℝ)*B := by
    dsimp only [a,g]
    rw [hsum]
    have hn : (Fintype.card (UnorderedEdge C) : ℝ)/3 = b := by rw [Fintype.card_coe]
    rw [hn] at hgibbs
    exact hgibbs
  have heq : Real.log P-((b-t)*Real.log C.order - (∑ u, Real.negMulLog (x u)) - K) =
      (Real.log P - (a-t*Real.log C.order-K)) + (a-g) := by
    dsimp only [g]
    ring
  change |Real.log P-((b-t)*Real.log C.order - (∑ u, Real.negMulLog (x u)) - K)| ≤ _
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end
end DLP.R10

#print axioms DLP.R10.physical_greedy_prefix_entropy_law
