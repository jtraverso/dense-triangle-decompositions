module

public import R08QuadraticGoodLoads
public import R08ResidualDegreeProbability

@[expose] public section

namespace DLP.Round8
open Finset TypedTriangle Pseudorandom

noncomputable section
open Classical

variable {V : Type*} [Fintype V] {n : ℕ}

set_option maxHeartbeats 1500000 in
/-- At the quadratic time scale, a load failure budget of one quarter
and a degree failure budget of one quarter give the combined good
histories in the original table law with probability at least one half. -/
theorem quadratic_physical_good_history_probability
    (F : Finset (Sym2 V)) (hFne : F.Nonempty) (H : Finset (Finset V))
    (w : Finset (Sym2 V) → ℝ) (hw : ∀ T, 0 ≤ w T)
    {γ m₀ B a lam θ ν D : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hB : 0 ≤ B)
    (hwB : ∀ T ∈ H.image triEdges, w T ≤ B) (hF : (F.card : ℝ) = 3*m₀)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hm : 1 ≤ m₀-n) (ha : 0 ≤ a) (hlam : 0 < lam) (hν : 0 < ν)
    (hinit : ∀ e ∈ F, |(initialGreedyState F (H.image triEdges) w 1).relative e| ≤ a)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ γ) :
    let m := m₀-n
    let b₀ := (Fintype.card V : ℝ)
    let r := (1+1/m)^2
    let c := 4*r*(1+γ)/(1-γ)
    let b := (2*r*(1+γ)*B*m₀^2/(1-γ))/m^2+(r*(1+γ)*(1+2*(1+γ)/(1-γ)))/m
    let d := 2*(1+γ)+2*(1+γ)^2/(1-γ)
    let s := 1+2*r*d*(Real.log m₀-Real.log m)
    let C := (r/m)*(2*(1+γ)+d)+(r/relativeScale m₀ n)*(3*B)
    let sD := 1+(2*b₀*(1+γ)/(1-γ))*(Real.log m₀-Real.log m)
    let dD := b₀*(m/m₀)+2*ν+(2*θ*b₀/(1-γ))*(Real.log m₀-Real.log m)
    let Y := frozenGreedyRun (n := n) F (H.image triEdges) w γ (relativeScale m₀)
    let P := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    (a+b+lam)*Real.exp (c*(Real.log m₀-Real.log m)) ≤ θ →
    ((F.card : ℝ)*(n+1))*(2*Real.exp (-(lam^2/(2*C*(lam+s))))) ≤ 1/4 →
    (b₀*(n+1))*(2*Real.exp (-(ν^2/(2*4*(ν+sD))))) ≤ 1/4 →
    dD ≤ D →
    (1/2 : ℝ) ≤ pProb P (fun ω => (Y n ω).running = true ∧
      (∀ i < n, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ θ) ∧
      ∀ v : V, resourceCount (physicalVertexStar v) (Y n ω) ≤ D) := by
  intro m b₀ r c b d s C sD dD Y P hEnv hTailL hTailD hDeg
  let loadEvent := fun ω => (Y n ω).running = true ∧
    ∀ i ≤ n, ∀ e ∈ F, |(Y i ω).relative e| ≤ θ
  let liveEvent := fun ω => (Y n ω).running = true ∧
    ∀ i < n, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ θ
  have hP : IsPMF P := decisionTable_isPMF _ (fun _ => frozenGreedyKernel_isPMF w hw)
  obtain ⟨hSize,hLinear⟩ := physical_live_triangle_system H hthree
  have hLoad := quadratic_good_load_probability F hFne (H.image triEdges) w hw hγ₀ hγ
    hB hwB hF hSize hLinear hm ha hlam hinit hθ hEnv
  change 1 - _ ≤ pProb P loadEvent at hLoad
  have hLive : pProb P loadEvent ≤ pProb P liveEvent := by
    apply pProb_mono hP
    intro ω hω
    refine ⟨hω.1,fun i hi e he => ?_⟩
    exact hω.2 i hi.le e (frozenGreedyRun_free_subset F (H.image triEdges) w γ (relativeScale m₀) ω i he)
  have hBad : pProb P (fun ω => ¬liveEvent ω) ≤ (1/4 : ℝ) := by
    rw [pProb_not hP]
    linarith only [hLoad,hLive,hTailL]
  have hm' : 0 < m₀-(n : ℝ) := by linarith
  have hScale := (relativeScale_schedule hm').2
  have hBoth := physical_residual_degree_probability F H w hw (relativeScale m₀) hγ₀ hγ hF hthree
    hm (fun i => (hScale i).1) hθ₀ hν hBad
  change 1-1/4-_ ≤ pProb P (fun ω => liveEvent ω ∧
    ∀ v : V, resourceCount (physicalVertexStar v) (Y n ω) ≤ dD) at hBoth
  have hMono : pProb P (fun ω => liveEvent ω ∧
      ∀ v : V, resourceCount (physicalVertexStar v) (Y n ω) ≤ dD) ≤
      pProb P (fun ω => (Y n ω).running = true ∧
        (∀ i < n, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ θ) ∧
        ∀ v : V, resourceCount (physicalVertexStar v) (Y n ω) ≤ D) := by
    apply pProb_mono hP
    intro ω hω
    exact ⟨hω.1.1,hω.1.2,fun v => (hω.2 v).trans hDeg⟩
  linarith only [hBoth,hMono,hTailD]

end
end DLP.Round8

#print axioms DLP.Round8.quadratic_physical_good_history_probability
