module

public import R08DegreeTracking
public import R08DegreeMonitorTail

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V] {n : ℕ}

set_option maxHeartbeats 1400000 in
/-- Transfer the good relative-load event to the maximum uncovered
degree needed by cover-down. The degree failure probability is added
under the original trajectory law, without conditioning the dynamics. -/
theorem physical_residual_degree_probability (F : Finset (Sym2 V)) (H : Finset (Finset V))
    (w : Finset (Sym2 V) → ℝ) (hw : ∀ T, 0 ≤ w T)
    {γ m₀ U lam δ : ℝ} (k : ℕ → ℝ) (hγ₀ : 0 ≤ γ) (hγ : γ < 1)
    (hF : (F.card : ℝ) = 3*m₀) (hthree : ∀ T ∈ H, T.card = 3)
    (hm : 1 ≤ m₀-n) (hk : ∀ i : Fin n, 0 < k i)
    (hU : 0 ≤ U) (hlam : 0 < lam) :
    let P := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    let Y := frozenGreedyRun (n := n) F (H.image triEdges) w γ k
    let good := fun ω => (Y n ω).running = true ∧
      ∀ i < n, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ U
    let A := (Fintype.card V : ℝ)
    let s := 1+(2*A*(1+γ)/(1-γ))*(Real.log m₀-Real.log (m₀-n))
    let d := A*((m₀-(n : ℝ))/m₀)+2*lam+
      (2*U*A/(1-γ))*(Real.log m₀-Real.log (m₀-n))
    pProb P (fun ω => ¬good ω) ≤ δ →
    1-δ-(A*(n+1))*(2*Real.exp (-(lam^2/(2*4*(lam+s))))) ≤
      pProb P (fun ω => good ω ∧ ∀ v : V, resourceCount (physicalVertexStar v) (Y n ω) ≤ d) := by
  intro P Y good A s d hbadLoad
  let M v := resourceMonitorMartingale (n := n) F (H.image triEdges) w γ k (physicalVertexStar v)
  let bad := fun ω => ∃ v : V, ∃ j ≤ n, lam ≤ |M v j ω-M v 0 ω|
  let goodDegree := fun ω => good ω ∧ ∀ v : V, resourceCount (physicalVertexStar v) (Y n ω) ≤ d
  have hP : IsPMF P := decisionTable_isPMF _ (fun _ => frozenGreedyKernel_isPMF w hw)
  have hsize (v : V) : ∀ T ∈ H.image triEdges, (T ∩ physicalVertexStar v).card ≤ 2 := by
    intro T hT
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    rw [physical_triangle_star_card v (hthree U hU)]
    split_ifs <;> decide
  have htrack (ω) (hg : good ω) (hb : ¬bad ω) : goodDegree ω := by
    refine ⟨hg,fun v => ?_⟩
    have hM (j : ℕ) (hj : j ≤ n) : |M v j ω-M v 0 ω| ≤ lam :=
      (lt_of_not_ge (fun h => hb ⟨v,j,hj,h⟩)).le
    have hcard : ((physicalVertexStar v).card : ℝ) ≤ A := by
      change ((physicalVertexStar v).card : ℝ) ≤ (Fintype.card V : ℝ)
      exact_mod_cast physicalVertexStar_card_le v
    have hr := resource_degree_tracking F (H.image triEdges) w hw k hγ₀ hγ hF
      (physical_live_triangle_system H hthree).1 (physicalVertexStar v) 2 (hsize v)
      hcard hm hk hU hlam.le ω hg.1 hg.2 hM n le_rfl
    have hD : resourceCount (physicalVertexStar v) (Y 0 ω) ≤ A := by
      have hh : (((Y 0 ω).free ∩ physicalVertexStar v).card : ℝ) ≤ (physicalVertexStar v).card :=
        by exact_mod_cast card_le_card inter_subset_right
      exact hh.trans hcard
    have hm₀ : 0 < m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hphase : 0 ≤ (m₀-(n : ℝ))/m₀ := div_nonneg (by linarith) hm₀.le
    have hh := (le_abs_self _).trans hr
    have hinit := mul_le_mul_of_nonneg_right hD hphase
    change resourceCount (physicalVertexStar v) (Y n ω) ≤
      A*((m₀-(n : ℝ))/m₀)+2*lam+(2*U*A/(1-γ))*(Real.log m₀-Real.log (m₀-(n : ℝ)))
    linarith only [hh,hinit]
  have hcomp : pProb P (fun ω => ¬goodDegree ω) ≤ pProb P (fun ω => ¬good ω ∨ bad ω) := by
    apply pProb_mono hP
    intro ω hn
    by_cases h : good ω
    · exact Or.inr (by by_contra hb; exact hn (htrack ω h hb))
    · exact Or.inl h
  have htail := physical_degree_prefix_tail F H w hw k hγ₀ hγ hF hthree (by linarith) hk hlam
  change pProb P bad ≤ (A*(n+1))*(2*Real.exp (-(lam^2/(2*4*(lam+s))))) at htail
  have htotal := hcomp.trans (pProb_or_le hP (fun ω => ¬good ω) bad)
  rw [pProb_not hP] at htotal
  change _ ≤ pProb P goodDegree
  linarith only [htotal,htail,hbadLoad]

end
end DLP.Round8

#print axioms DLP.Round8.physical_residual_degree_probability
