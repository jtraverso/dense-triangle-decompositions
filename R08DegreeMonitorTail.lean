module

public import R08PhysicalDegreeMonitor
public import R08ResourceMonitorRun

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V] {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- Simultaneous Freedman bound for the compensated vertex degrees of
the physical greedy. The jumps are bounded by four and the absolute
compensator is at most a constant times the order times the logarithmic
initial-to-terminal mass ratio. -/
theorem physical_degree_prefix_tail (F : Finset (Sym2 V)) (H : Finset (Finset V))
    (w : Finset (Sym2 V) → ℝ) (hw : ∀ T, 0 ≤ w T)
    {γ m₀ lam : ℝ} (k : ℕ → ℝ) (hγ₀ : 0 ≤ γ) (hγ : γ < 1)
    (hF : (F.card : ℝ) = 3*m₀) (hthree : ∀ T ∈ H, T.card = 3)
    (hm : 0 < m₀-n) (hk : ∀ i : Fin n, 0 < k i) (hlam : 0 < lam) :
    let P := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    let M := fun v => resourceMonitorMartingale F (H.image triEdges) w γ k (physicalVertexStar v)
    let s := 1+(2*(Fintype.card V : ℝ)*(1+γ)/(1-γ))*(Real.log m₀-Real.log (m₀-n))
    pProb P (fun ω => ∃ v : V, ∃ j ≤ n, lam ≤ |M v j ω-M v 0 ω|) ≤
      ((Fintype.card V : ℝ)*(n+1))*(2*Real.exp (-(lam^2/(2*4*(lam+s))))) := by
  intro P M s
  let C := 2*(Fintype.card V : ℝ)*(1+γ)/(1-γ)
  have hden : 0 < 1-γ := by linarith
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hlog : 0 ≤ Real.log m₀-Real.log (m₀-n) := by
    apply sub_nonneg.mpr
    exact Real.log_le_log hm (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs : 0 < s := by change 0 < 1+C*(Real.log m₀-Real.log (m₀-n)); positivity
  have hrem (i : Fin n) : 0 < m₀-(i.val : ℝ) := by
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    linarith
  have hsize (v : V) (T : Finset (Sym2 V)) (hT : T ∈ H.image triEdges) :
      (T ∩ physicalVertexStar v).card ≤ 2 := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    rw [physical_triangle_star_card v (hthree U hU)]
    split_ifs <;> decide
  have hstep (v : V) (i : Fin n) ω :=
    resource_monitor_run_step (Dmax := Fintype.card V) F (H.image triEdges) w hw k hγ₀ hγ hF
      (physical_live_triangle_system H hthree).1 (physicalVertexStar v) 2 (hsize v)
      (by exact_mod_cast physicalVertexStar_card_le v) i ω (hk i) (hrem i)
  have ht := freedman_all_rows_prefixes (univ : Finset V) M
    (decisionTable_isPMF _ (fun _ => frozenGreedyKernel_isPMF w hw))
    (fun v _ => compensatedScore_martingale _ (fun _ => frozenGreedyKernel_isPMF w hw)
      (frozenGreedyIndex w γ) (fun (i : Fin n) => frozenGreedyStep w γ (k (i+1)))
      (initialGreedyState F (H.image triEdges) w (k 0)) (fun _ => resourceCount (physicalVertexStar v)))
    (by norm_num : (0 : ℝ) < 4) hs hlam
    (fun v _ i ω a ha => by
      have hh := (hstep v i ω).1 a ha
      change |M v (i+1) (Function.update ω i a)-M v i ω| ≤ 2*(2 : ℝ) at hh
      norm_num at hh
      exact hh)
    (fun v _ i ω => by
      calc
        _ ≤ ∑ j : Fin n with j ≤ i, C*(1/(m₀-(j.val : ℝ))) := by
          apply sum_le_sum
          intro j _
          have hh := (hstep v j ω).2.1
          change condAbsInc P (M v) j ω ≤
            2*(Fintype.card V : ℝ)*(1+γ)/((m₀-(j.val : ℝ))*(1-γ)) at hh
          refine hh.trans (le_of_eq ?_)
          dsimp only [C]
          field_simp [(hrem j).ne',hden.ne']
        _ ≤ ∑ j : Fin n, C*(1/(m₀-(j.val : ℝ))) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ =>
            mul_nonneg hC (one_div_nonneg.mpr (hrem j).le))
        _ ≤ C*(Real.log m₀-Real.log (m₀-n)) := by
          rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun q : ℕ => (1 : ℝ)/(m₀-(q : ℝ)))]
          exact mul_le_mul_of_nonneg_left (sum_inverse_remaining_mass m₀ n hm) hC
        _ ≤ s := by dsimp only [s,C]; linarith)
  simpa only [mem_univ,true_and,card_univ] using ht

end
end DLP.Round8

#print axioms DLP.Round8.physical_degree_prefix_tail
