import Pieces

/- Independent consumer of the compiled result. The two margins in (N)
   are fixed before the error exponent. No supply hypotheses occur here. -/
noncomputable section
open Classical
namespace DLP.PaperD.Below
open Finset TypedTriangle ComplexIncidence R10 Round8 Round16 NashWilliams18

theorem candidate_II :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ ξ η : ℝ, 0 < ξ ∧ 0 < η ∧ ∀ s : ℝ, 0 < s → s < 1/24 →
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)), N ≤ n →
      (∀ u, (3/4-ξ)*C.order ≤ C.degree u) →
      (∀ S, (cutSize C.graph S : ℝ) ≤ (1-ρ)*C.order^2/4) →
      (∀ u v, C.graph.Adj u v → ((C.missing u v).card : ℝ) ≤ η*C.order) →
      Div3 (edges (TypedEncoding.host C)) →
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        (exactDesigns C).Nonempty ∧
        |Real.log (exactDesigns C).card -
          ((∑ T, Real.negMulLog (x T)) - (2/3:ℝ)*C.graph.edgeFinset.card)| ≤ K*C.order^(2-s) := by
  obtain ⟨ρ₀,h₀,main⟩ := enumeration_below_three_quarters
  refine ⟨ρ₀,h₀,?_⟩
  intro ρ hr hr'
  obtain ⟨σ,hσ,hs⟩ := main ρ hr hr'
  refine ⟨σ,σ,hσ,hσ,?_⟩
  intro s hs₀ hs₁
  obtain ⟨K,hK,N,hN⟩ := hs s hs₀ hs₁
  refine ⟨K,hK,N,?_⟩
  intro n C hn hd hc hm hdiv
  have hdense : C.Dense (1/4+σ) σ :=
    ⟨by rw [show 1-(1/4+σ) = 3/4-σ by ring]; exact hd,hm⟩
  obtain ⟨x,hx,hl,ho,_,hcount⟩ := hN n C hn hdense (by positivity) hσ.le le_rfl le_rfl hc
  exact ⟨x,hx,hl,ho,hcount hdiv⟩

#print axioms candidate_II
#print axioms enumeration_below_three_quarters
#print axioms cut_installation
end DLP.PaperD.Below
end
-- END CHECK
