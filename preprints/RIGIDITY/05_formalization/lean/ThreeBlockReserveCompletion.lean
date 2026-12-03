import ThreeBlockReserveGeometry
import ThreeBlockReserveTransfer
import ThreeBlockReserveCloneTransfer
import RequestProject.TypedTriangle.MainPaperIII

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V]

/-- An exact signed load correction below half the lower starting weight
produces the positive diffuse seed required by typed absorption. -/
theorem reserve_diffuseSeed_of_correction
    (H : Host V I) (F : Set (Multiset I)) (w correction : Finset V → ℝ)
    {C lower upper : ℝ} (hn : 0 < Fintype.card V) (hC : 1 ≤ C)
    (hLower : 2 / C ≤ lower) (hUpper : upper + lower / 2 ≤ C)
    (hWeight : ∀ T, IsAllowed H F T →
      lower / Fintype.card V ≤ w T ∧ w T ≤ upper / Fintype.card V)
    (hCorrection : ∀ T, IsAllowed H F T →
      |correction T| ≤ (lower / 2) / Fintype.card V)
    (hLoad : ∀ e ∈ H.G.edgeSet,
      ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), correction T =
        1 - ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T) :
    IsDiffuseSeed H F C (fun T => w T + correction T) := by
  have hnR : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hC0 : 0 < C := by linarith
  refine ⟨?_,?_⟩
  · intro T hT
    obtain ⟨hl, hu⟩ := hWeight T hT
    obtain ⟨hneg, hpos⟩ := abs_le.mp (hCorrection T hT)
    have hL : 1 / C ≤ lower / 2 := by
      calc
        1 / C = (2 / C) / 2 := by ring
        _ ≤ lower / 2 := div_le_div_of_nonneg_right hLower (by norm_num)
    have hL' := (div_le_div_iff_of_pos_right hnR).2 hL
    have hU' := (div_le_div_iff_of_pos_right hnR).2 hUpper
    rw [add_div] at hU'
    have hsplit : lower / (Fintype.card V : ℝ) = 2 * ((lower / 2) / Fintype.card V) := by
      ring
    rw [hsplit] at hl
    constructor
    · calc
        1 / (C * (Fintype.card V : ℝ)) =
            (1 / C) / (Fintype.card V : ℝ) := (div_div _ _ _).symm
        _ ≤ w T + correction T := by linarith
    · linarith
  · intro e he
    rw [sum_add_distrib, hLoad e he]
    ring

/-- Realize the signed seed correction by transporting weights from the full
template. Only the full-template lift and the localized replacement matrix
are needed as inputs. -/
theorem reserve_diffuseSeed_of_transport {T : Type*}
    (H : Host V I) (F : Set (Multiset I)) (full : Finset T)
    (missing : Finset (Sym2 V)) (w : Finset V → ℝ) (source : T → ℝ)
    (replacement : T → Finset V → ℝ) (fullInc : T → Sym2 V → ℝ)
    (canonical : Sym2 V → Sym2 V → ℝ)
    {C lower upper A B : ℝ} (hn : 0 < Fintype.card V) (hC : 1 ≤ C)
    (hLower : 2 / C ≤ lower) (hUpper : upper + lower / 2 ≤ C)
    (hScale : A * B ≤ (lower / 2) / Fintype.card V)
    (hA : 0 ≤ A) (hSourceWeight : ∀ t ∈ full, |source t| ≤ A)
    (hColumn : ∀ s, ∑ t ∈ full, |replacement t s| ≤ B)
    (hWeight : ∀ S, IsAllowed H F S →
      lower / Fintype.card V ≤ w S ∧ w S ≤ upper / Fintype.card V)
    (hReplace : ∀ t ∈ full, ∀ e,
      ∑ S ∈ (allowed H F).filter (fun S => e ∈ triEdges S), replacement t S =
        fullInc t e - ∑ i ∈ missing, fullInc t i * canonical i e)
    (hSource : ∀ e, ∑ t ∈ full, source t * fullInc t e =
      if e ∈ H.G.edgeSet then
        1 - ∑ S ∈ (allowed H F).filter (fun S => e ∈ triEdges S), w S else 0)
    (hMissing : ∀ i ∈ missing, i ∉ H.G.edgeSet) :
    IsDiffuseSeed H F C (fun S => w S + reserveCorrection full source replacement S) := by
  let inc (S : Finset V) (e : Sym2 V) : ℝ := if e ∈ triEdges S then 1 else 0
  let target (e : Sym2 V) : ℝ := if e ∈ H.G.edgeSet then
    1 - ∑ S ∈ (allowed H F).filter (fun S => e ∈ triEdges S), w S else 0
  have hRestrict (g : Finset V → ℝ) (e : Sym2 V) :
      ∑ S ∈ allowed H F, g S * inc S e =
        ∑ S ∈ (allowed H F).filter (fun S => e ∈ triEdges S), g S := by
    rw [sum_filter]
    apply sum_congr rfl
    intro S _
    by_cases h : e ∈ triEdges S <;> simp [inc, h]
  obtain ⟨hLoad, hBound⟩ := reserveCorrection_spec full (allowed H F) missing source
    replacement fullInc inc canonical target hA
    (fun t ht e => (hRestrict (replacement t) e).trans (hReplace t ht e))
    hSource (fun i hi => by simp [target,hMissing i hi]) hSourceWeight hColumn
  apply reserve_diffuseSeed_of_correction H F w (reserveCorrection full source replacement) hn hC
    hLower hUpper hWeight (fun S _ => (hBound S).trans hScale)
  intro e he
  rw [← hRestrict (reserveCorrection full source replacement) e, hLoad]
  simp [target, he]

/-- The typed absorption endpoint for the geometry and signed seed correction
of a reserve. This theorem takes the construction of the reserve and the
existence of the signed correction as inputs. -/
theorem reserve_decomposition_of_correction {I : Type} (F : Set (Multiset I))
    (α C : ℝ) (hα : 0 < α) (hC : 1 ≤ C) :
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] (H : Host V I) (m : ℕ)
      (w correction : Finset V → ℝ) (lower upper : ℝ),
      n₀ ≤ Fintype.card V → 0 < Fintype.card V →
      ReserveCloneSupply H F m →
      α * Fintype.card V ≤ (m : ℝ) →
      α * (Fintype.card V : ℝ)^2 ≤ (m : ℝ)^2 →
      IsPhysical H F (edges H) →
      2 / C ≤ lower → upper + lower / 2 ≤ C →
      (∀ T, IsAllowed H F T →
        lower / Fintype.card V ≤ w T ∧ w T ≤ upper / Fintype.card V) →
      (∀ T, IsAllowed H F T → |correction T| ≤ (lower / 2) / Fintype.card V) →
      (∀ e ∈ H.G.edgeSet,
        ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), correction T =
          1 - ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T) →
      ∃ D, IsDecomposition H F (edges H) D := by
  obtain ⟨n₀, hmain⟩ := Vortex.main_theorem_T F α C 6 hα hC le_rfl
  refine ⟨n₀, ?_⟩
  intro V _ H m w correction lower upper hn₀ hn hclones hcommon hhinges hp hl hu hw hc he
  have hseed := reserve_diffuseSeed_of_correction H F w correction hn hC hl hu hw hc he
  exact hmain H hn₀ ⟨_,hseed⟩ hp
    (commonNbrCond_of_reserveCloneSupply hclones hcommon)
    (hingeCond_of_reserveCloneSupply hclones hhinges)

/-- Positive clone supply transfers the lattice condition from the full
host and supplies both geometry hypotheses of typed absorption. -/
theorem reserve_decomposition_of_full_physical_seed {I : Type} (F : Set (Multiset I))
    (α C : ℝ) (hα : 0 < α) (hC : 1 ≤ C) :
    ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] (G H : Host V I) (m : ℕ),
      n₀ ≤ Fintype.card V →
      H.G ≤ G.G → G.lab = H.lab →
      ReserveCloneSupply H F m → 0 < m →
      α * Fintype.card V ≤ (m : ℝ) →
      α * (Fintype.card V : ℝ)^2 ≤ (m : ℝ)^2 →
      IsPhysical G F (edges H) →
      (∃ w, IsDiffuseSeed H F C w) →
      ∃ D, IsDecomposition H F (edges H) D := by
  obtain ⟨n₀, hmain⟩ := Vortex.main_theorem_T F α C 6 hα hC le_rfl
  refine ⟨n₀, ?_⟩
  intro V _ G H m hn hSub hLab hclones hm hcommon hhinges hp hseed
  exact hmain H hn hseed
    (reserve_isPhysical_of_clone_supply hSub hLab hclones hm hp Subset.rfl)
    (commonNbrCond_of_reserveCloneSupply hclones hcommon)
    (hingeCond_of_reserveCloneSupply hclones hhinges)

omit [Fintype V] in
/-- Assemble the finished edge pieces of the scale induction. Their individual
decompositions may use different constructions, with the same allowed types. -/
theorem decomposition_of_disjoint_pieces {J : Type*} (H : Host V I)
    (F : Set (Multiset I)) (pieces : Finset J) (piece : J → Finset (Sym2 V))
    (hDisjoint : (pieces : Set J).PairwiseDisjoint piece)
    (hPieces : ∀ j ∈ pieces, ∃ D, IsDecomposition H F (piece j) D) :
    ∃ D, IsDecomposition H F (pieces.biUnion piece) D := by
  induction pieces using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp [IsDecomposition]⟩
  | @insert j pieces hj ih =>
    obtain ⟨Dj, hDj⟩ := hPieces j (mem_insert_self _ _)
    obtain ⟨D, hD⟩ := ih (hDisjoint.subset (by
      intro i hi
      exact mem_insert_of_mem (show i ∈ pieces from hi)))
      (fun i hi => hPieces i (mem_insert_of_mem hi))
    have hsep : Disjoint (piece j) (pieces.biUnion piece) := by
      rw [disjoint_biUnion_right]
      intro i hi
      exact hDisjoint (mem_insert_self _ _) (mem_insert_of_mem hi)
        (fun he => hj (he ▸ hi))
    rw [biUnion_insert]
    exact ⟨Dj ∪ D, hDj.union hD hsep⟩

#print axioms reserve_diffuseSeed_of_correction
#print axioms reserve_diffuseSeed_of_transport
#print axioms reserve_decomposition_of_correction
#print axioms reserve_decomposition_of_full_physical_seed
#print axioms decomposition_of_disjoint_pieces

end

end DLP.PaperC
