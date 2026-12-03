import ThreeBlockScaleSeed
import ThreeBlockReserveCompletion
import Mathlib.Tactic.Positivity

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

variable {I J : Type} [Fintype I]

noncomputable local instance (priority := 2000) (p : Prop) : Decidable p := Classical.propDecidable p
noncomputable local instance (priority := 2000) {X : I → Type} : DecidableEq (Sigma X) :=
  fun a b => Classical.propDecidable (a = b)

/-- The residual lift and the typed absorption theorem complete a
supplied reserve on one scale. One clone parameter supplies both
geometry bounds, and the threshold is fixed before the cell sizes. -/
theorem reserve_scale_exact_completion (F : Set (Multiset J)) (η γ θ c : ℝ)
    (hη : 0 < η) (hγ : 0 < γ) (hθ : 0 < θ) (hc : 0 < c) (hc₁ : c ≤ 1) :
    ∃ (ζ : ℝ) (n₀ : ℕ), 0 < ζ ∧
      ∀ (X : I → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
        (G H : Host (Sigma X) J) (P : I → I → I → Bool)
        (m : ℕ) (w : Finset (Sigma X) → ℝ),
        0 < Fintype.card (Sigma X) → n₀ ≤ Fintype.card (Sigma X) →
        (∀ i, η * Fintype.card (Sigma X) ≤ (Fintype.card (X i) : ℝ)) →
        (∀ x y z, P y x z = P x y z) → (∀ x y z, P x z y = P x y z) →
        (∀ x y z (a : X x) (b : X y) (d : X z),
          IsAllowed G F {⟨x,a⟩,⟨y,b⟩,⟨z,d⟩} ↔ P x y z) →
        H.G ≤ G.G → H.lab = G.lab → IsPhysical G F (edges H) →
        ReserveCloneSupply H F m → 0 < m → c * Fintype.card (Sigma X) ≤ (m : ℝ) →
        (∀ T, IsAllowed H F T →
          θ / Fintype.card (Sigma X) ≤ w T ∧
            w T ≤ (1 / (η^3 * γ^3)) / Fintype.card (Sigma X)) →
        (∀ e ∈ H.G.edgeSet,
          |(∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T) - 1| ≤ ζ / γ^2) →
        ∃ D, IsDecomposition H F (edges H) D := by
  obtain ⟨ζ,C,hζ,hC,hSeed⟩ := reserve_scale_diffuse_seed (I := I) (J := J) η γ θ c hη hγ hθ hc hc₁
  obtain ⟨n₀,hFinish⟩ := reserve_decomposition_of_full_physical_seed F (c^2) C (by positivity) hC
  refine ⟨ζ,n₀,hζ,?_⟩
  intro X _ _ G H P m w hn hn₀ hSize hSym₁ hSym₂ hTemplate hSub hLab hPhysical
    hClone hm hScale hw hLoad
  have hLinear : c^2 * (Fintype.card (Sigma X) : ℝ) ≤ (m : ℝ) := by
    have hh : c^2 ≤ c := by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hc₁ hc.le
    exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans hScale
  have hSquare : c^2 * (Fintype.card (Sigma X) : ℝ)^2 ≤ (m : ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hScale 2
  apply hFinish G H m hn₀ hSub hLab.symm hClone hm hLinear hSquare hPhysical
  exact hSeed X G H F P m w hn hSize hSym₁ hSym₂ hTemplate hSub hLab hPhysical
    hClone hm hScale hw hLoad

#print axioms reserve_scale_exact_completion

end DLP.PaperC
