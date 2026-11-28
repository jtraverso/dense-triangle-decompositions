module

public import R14UniformReserveSupply
public import R14ModFourIndex

@[expose] public section

namespace DLP
open Finset SimpleGraph TypedTriangle Round14 Round15 Round16

noncomputable section
open Classical

/-- Paper A. For fixed DLP slack and sufficiently large order, integral
triangle decomposition is equivalent to permitted-lattice membership.
The index is at most two, with its nonzero bit detected modulo four. -/
theorem paperA_integral_triangle_decomposition (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ}, N ≤ n →
      C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      (Finite (LatticeQuotient C) ∧ Nat.card (LatticeQuotient C) ≤ 2) ∧
      (Nontrivial (LatticeQuotient C) →
        ∃ p : (↥C.graph.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4,
          ∀ f : Sym2 (Fin n) → ℤ, OrdinaryArithmetic C.graph f →
            let b := p (fun e => f e.val)
            (b = 0 ↔ f ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C)) ∧ (b = 0 ∨ b = 2)) ∧
      ((∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) F) ↔
        ind (edges (TypedEncoding.host C)) ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C)) := by
  let slack := min σ 1
  have hslack : 0 < slack := lt_min hσ zero_lt_one
  have hslack₁ : slack ≤ 1 := min_le_right _ _
  have hτ : 0 < slack * OptimizedAnalytic.alpha / 2 := by unfold OptimizedAnalytic.alpha; positivity
  obtain ⟨N,hNfloor,hN⟩ := integral_endpoint_of_uniform_supply slack hslack hslack₁ (uniform_physical_reserve_supply _ hτ)
  refine ⟨N,?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hreg
  have hregSlack : d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - slack :=
    hreg.trans (sub_le_sub_left (min_le_left _ _) 1)
  obtain ⟨hIndex,hDecompose⟩ := hN n C hn hd h₁ h₂ hregSlack
  refine ⟨hIndex,?_,hDecompose⟩
  intro hnt
  have hc : 637*d₁+500*d₂ ≤ 137 := by
    norm_num [OptimizedAnalytic.alpha,OptimizedAnalytic.beta] at hreg
    linarith
  have ht : 54*10^9 ≤ n := hNfloor.trans hn
  have hn' : (54*10^9 : ℝ) ≤ C.order := by
    unfold Complex.order
    simpa only [Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (show ((54*10^9 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast ht)
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hinst ▸ hd
  obtain ⟨p,hp,_⟩ := lattice_index_modFour_character C hd' h₁ h₂ hc hn' hnt
  exact ⟨p,hp⟩

end
end DLP

#print axioms DLP.paperA_integral_triangle_decomposition
