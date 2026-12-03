import ThreeBlockReserveMatrixAssembly
import ThreeBlockReserveCompletion

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

/-- The constructed matrix corrects the reserve weights once a bounded
signed lift of their residual is supplied on the full host. -/
theorem reserve_diffuseSeed_of_physical_schedule {G H : Host V I} {F : Set (Multiset I)}
    {m : ℕ} {c C lower upper A : ℝ} (hLab : G.lab = H.lab)
    (hSupply : ReserveCloneSupply H F m) (hm : 0 < m) (hn : 0 < Fintype.card V)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hScale : c * Fintype.card V ≤ (m : ℝ))
    (full : Finset (Fin 3 → V)) (hFull : ∀ t ∈ full, IsAllowed G F (univ.image t))
    (w : Finset V → ℝ) (source : (Fin 3 → V) → ℝ)
    (hC : 1 ≤ C) (hLower : 2 / C ≤ lower) (hUpper : upper + lower / 2 ≤ C)
    (hA : 0 ≤ A) (hSlack : A * (150 * (1 / c)^3) ≤ (lower / 2) / Fintype.card V)
    (hStart : ∀ T, IsAllowed H F T →
      lower / Fintype.card V ≤ w T ∧ w T ≤ upper / Fintype.card V)
    (hBound : ∀ t ∈ full, |source t| ≤ A)
    (hLoad : ∀ e, (∑ t ∈ full, source t * reserveRealFaceInc (univ.image t) e) =
      if e ∈ H.G.edgeSet then
        1 - ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T else 0) :
    ∃ ψ, IsDiffuseSeed H F C ψ := by
  obtain ⟨matrix,hColumn,hReplace⟩ :=
    reserve_physical_replacement_matrix hLab hSupply hm hn hc hc₁ hScale full hFull
  refine ⟨fun T => w T + reserveCorrection full source matrix T, ?_⟩
  apply reserve_diffuseSeed_of_transport H F full (edges G \ edges H) w source matrix
    (fun t => reserveRealFaceInc (univ.image t)) (reserveCanonicalMean H F) hn hC
    hLower hUpper hSlack hA hBound hColumn hStart hReplace hLoad
  intro i hi he
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i,he⟩)

#print axioms reserve_diffuseSeed_of_physical_schedule

end

end DLP.PaperC
