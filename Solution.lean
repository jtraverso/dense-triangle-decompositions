module

public import PaperBEntropyEnumeration

@[expose] public section
noncomputable section
namespace DLP.Palomar
open Classical Finset TypedTriangle SimpleGraph Round14 Round15 ComplexIncidence OptimizedAnalytic R10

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
        ind (edges (TypedEncoding.host C)) ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C)) :=
  DLP.paperA_integral_triangle_decomposition σ hσ

theorem paperB_entropy_enumeration (σ s : ℝ) (hσ : 0 < σ)
    (hs : 0 < s) (hs₁ : s < 1/24) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁/alpha+d₂/beta ≤ 1-σ →
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        let S := ∑ T, Real.negMulLog (x T)
        let m := (C.graph.edgeFinset.card : ℝ)
        ((exactDesigns C).card : ℝ) ≤ Real.exp (S-(2/3:ℝ)*m+K*C.order^(3/2 : ℝ)) ∧
        (ind (edges (TypedEncoding.host C)) ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C) →
          (exactDesigns C).Nonempty ∧
          |Real.log (exactDesigns C).card-(S-(2/3:ℝ)*m)| ≤ K*C.order^(2-s)) :=
  DLP.paperB_entropy_enumeration σ s hσ hs hs₁

end DLP.Palomar
