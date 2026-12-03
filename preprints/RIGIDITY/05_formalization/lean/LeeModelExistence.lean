import LeeModelLattice
import LeeModelSeed
import RequestProject.TypedTriangle.MainPaperIII

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle
open scoped Classical

noncomputable section

/-- For each fixed number of blocks at least five, balanced Lee models
with sufficiently large block size decompose exactly when the edge count
is divisible by three. The relative alignments of their blocks are arbitrary. -/
theorem paperC_nonaligned_lee_existence (t : ℕ) (ht : 5 ≤ t) :
    ∃ r₀ : ℕ, ∀ {V : Type} [Fintype V] (L : LeeBlockLabels V t) (r : ℕ),
      r₀ ≤ r → L.Balanced r →
      ((∃ D : Finset (Finset V), D ⊆ L.complex.faces ∧
        (D : Set (Finset V)).PairwiseDisjoint triEdges ∧ D.biUnion triEdges = L.graph.edgeFinset) ↔
        3 ∣ r^2*t*(t-1)) := by
  obtain ⟨C,hC,hseed⟩ := LeeBlockLabels.exists_seed_constant t ht
  let α : ℝ := 1/(64*(t : ℝ)^2)
  have hα : 0 < α := by
    have ht' : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    dsimp [α]
    positivity
  obtain ⟨N,hmain⟩ := Vortex.main_theorem_T leeModelTypes α C 6 hα hC le_rfl
  refine ⟨max 10 N,?_⟩
  intro V _ L r hr h
  have hr₁ : 10 ≤ r := (le_max_left _ _).trans hr
  have hr₂ : N ≤ r := (le_max_right _ _).trans hr
  constructor
  · rintro ⟨D,hD,hdisj,hcover⟩
    exact L.three_dvd_of_decomposition h (by omega)
      (show IsDecomposition L.typedHost leeModelTypes (edges L.typedHost) D from
        ⟨fun T hT => (L.allowed_iff_mem_model T).mpr (hD hT),hdisj,hcover.trans L.typed_edges_eq.symm⟩)
  · intro hthree
    have hN : N ≤ Fintype.card V := by
      rw [L.order_card h]
      have he : r ≤ t*r := Nat.le_mul_of_pos_left r (by omega)
      omega
    obtain ⟨D,hD⟩ := hmain L.typedHost hN (hseed L h (by omega))
      (L.isPhysical_of_three_dvd h ht (by omega) hthree)
      (L.commonNbrCond_of_balanced h ht) (L.hingeCond_of_balanced h ht hr₁)
    exact ⟨D,fun T hT => (L.allowed_iff_mem_model T).mp (hD.1 T hT),hD.2.1,
      hD.2.2.trans L.typed_edges_eq⟩

#print axioms paperC_nonaligned_lee_existence

end
end DLP.PaperC
