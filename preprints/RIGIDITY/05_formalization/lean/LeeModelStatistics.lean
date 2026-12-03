import LeeModelLattice
import LeeModelSeed
import RequestProject.TypedTriangle.MainPaperIIIPasch

namespace DLP.PaperC

open Finset TypedTriangle
open scoped BigOperators Classical

noncomputable section

/-- Balanced Lee models admit one decomposition simultaneously tracking the
statistics of the same diffuse seed and its Pasch target. -/
theorem paperC_lee_prescribed_statistics (t : ℕ) (ht : 5 ≤ t)
    (η : ℝ) (hη : 0 < η) (q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ r₀ : ℕ,
      ∀ {V : Type} [Fintype V] (L : LeeBlockLabels V t) (r : ℕ),
        r₀ ≤ r → L.Balanced r → 3 ∣ r^2*t*(t-1) →
        ∃ μ : Finset V → ℝ, IsDiffuseSeed L.typedHost leeModelTypes C μ ∧
          ∀ (J : Type) [Fintype J] (w : J → Finset V → ℝ),
            (Fintype.card J : ℝ) ≤ (Fintype.card V : ℝ)^q →
            (∀ j T, T ∈ L.complex.faces → |w j T| ≤ 1) →
            ∃ D : Finset (Finset V),
              IsDecomposition L.typedHost leeModelTypes (edges L.typedHost) D ∧
              (∀ j, |(∑ T ∈ D, w j T)-(∑ T ∈ L.complex.faces, μ T*w j T)| ≤
                η*(Fintype.card V : ℝ)^2) ∧
              |(Pasch.count D : ℝ)-Pasch.target μ L.complex.faces| ≤
                η*(Fintype.card V : ℝ)^2 := by
  obtain ⟨C,hC,hseed⟩ := LeeBlockLabels.exists_seed_constant t ht
  let α : ℝ := 1/(64*(t : ℝ)^2)
  have hα : 0 < α := by
    have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    dsimp [α]
    positivity
  obtain ⟨N,hmain⟩ := Vortex.main_theorem_T_with_triangle_monitors_and_pasch
    leeModelTypes α C η 6 q hα hC le_rfl hη
  refine ⟨C,hC,max 10 N,?_⟩
  intro V _ L r hr h hthree
  have hr₁ : 10 ≤ r := (le_max_left _ _).trans hr
  have hr₂ : N ≤ r := (le_max_right _ _).trans hr
  have hN : N ≤ Fintype.card V := by
    rw [L.order_card h]
    have he : r ≤ t*r := Nat.le_mul_of_pos_left r (by omega)
    omega
  obtain ⟨μ,hμ⟩ := hseed L h (by omega)
  refine ⟨μ,hμ,?_⟩
  intro J _ w hcount hw
  have hfaces : allowed L.typedHost leeModelTypes = L.complex.faces := by
    ext T
    simp only [allowed,mem_filter,mem_univ,true_and,L.allowed_iff_mem_model]
  simpa only [hfaces] using hmain L.typedHost μ hN hμ
    (L.isPhysical_of_three_dvd h ht (by omega) hthree)
    (L.commonNbrCond_of_balanced h ht) (L.hingeCond_of_balanced h ht hr₁)
    J w hcount (fun j T hT => hw j T ((L.allowed_iff_mem_model T).mp hT))

#print axioms paperC_lee_prescribed_statistics

end
end DLP.PaperC
