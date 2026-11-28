module

public import DLP.CompleteSeedSharp
public import DLP.Packing

@[expose] public section

/-! R16 candidate: direct use of the two already audited source theorems.
No entropy martingale, absorber or lattice membership is assumed here. -/
namespace DLP.IntegralAudit
open Finset Classical
noncomputable section

theorem near_packing_optimized (σ η : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hη : 0 < η) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
      N ≤ Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      ∃ P : Finset (Finset V), P ⊆ C.faces ∧
        (P : Set (Finset V)).PairwiseDisjoint TypedTriangle.triEdges ∧
        ∀ v, (((Packing.residualEdges C P).filter (fun e => v ∈ e)).card : ℝ) ≤ η*C.order := by
  obtain ⟨N₀,hN₀⟩ := Packing.signed_packing_of_diffuse_weights (9/σ) η 0 (by positivity) hη
  refine ⟨max 1 N₀, ?_⟩
  intro V _ C d₁ d₂ hn hd h₁ h₂ hreg
  have hn₀ := (le_max_right 1 N₀).trans hn
  have hnpos : 0 < Fintype.card V := by have := (le_max_left 1 N₀).trans hn; omega
  obtain ⟨μ, _, _, hb, hl⟩ := Optimized.exists_diffuse_fractional_weights C hd h₁ h₂ hσ hσ1 hnpos hreg
  have hd₁ : d₁ ≤ 1/4 := by
    unfold OptimizedAnalytic.alpha OptimizedAnalytic.beta at hreg
    linarith
  have hdegree : ∀ v, (3/4 : ℝ)*C.order ≤ C.degree v := by
    intro v
    exact (mul_le_mul_of_nonneg_right (by linarith : (3/4 : ℝ) ≤ 1-d₁) C.order_nonneg).trans (hd.degree v)
  obtain ⟨P,hP,hdis,hleft,_⟩ := hN₀ C μ hn₀ hb hl hdegree Unit (fun _ _ => 0)
    (by simp) (by simp)
  exact ⟨P,hP,hdis,hleft⟩

end
end DLP.IntegralAudit
