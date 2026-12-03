import ThreeBlockRecordGenerators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi

namespace DLP.PaperC

open Finset
open scoped Classical

variable {J : Type*} [Fintype J]

/-- A bounded conformal summand can reduce a sufficiently large
discrepancy without touching a frozen coordinate. -/
theorem record_bounded_frozen_step (L : Submodule ℤ (J → ℤ)) :
    ∃ B : ℕ, ∀ d ∈ L, ∀ (frozen : Finset J) i,
      ((∑ j ∈ frozen, (d j).natAbs) + 1) * B < (d i).natAbs →
      ∃ δ ∈ L, (∀ j ∈ frozen, δ j = 0) ∧
        (∀ j, if d j < 0 then d j ≤ δ j ∧ δ j ≤ 0 else 0 ≤ δ j ∧ δ j ≤ d j) ∧
        0 < (δ i).natAbs ∧ (δ i).natAbs < (d i).natAbs := by
  obtain ⟨B,hB⟩ := record_conformal_generator_bound L
  refine ⟨B,?_⟩
  intro d hd frozen i hLarge
  let negative (j : J) := decide (d j < 0)
  let a (j : J) := (d j).natAbs
  have hSigned : recordSignedNat negative a = d := by
    funext j
    by_cases h : d j < 0
    · simp [recordSignedNat,negative,a,h,Int.ofNat_natAbs_of_nonpos h.le]
    · simp [recordSignedNat,negative,a,h,Int.ofNat_natAbs_of_nonneg (le_of_not_gt h)]
  obtain ⟨s,hs,hSum⟩ := record_conformal_decomposition L negative a (hSigned.symm ▸ hd)
  let g (k : Fin s.length) := s.get k
  have hSum' : (∑ k : Fin s.length, g k) = a := by
    rw [← List.sum_ofFn, show List.ofFn g = s from List.ofFn_get s]
    exact hSum
  have hSumAt (j : J) : (∑ k : Fin s.length, g k j) = a j := by
    simpa only [Finset.sum_apply] using congrFun hSum' j
  obtain ⟨k,_,hFrozen,hPos,hStrict⟩ :=
    record_exists_unfrozen_move (univ : Finset (Fin s.length)) g frozen i B
      (fun k _ => hB negative (g k) (hs (g k) (List.get_mem s k)) i)
      (by simpa only [hSumAt] using hLarge)
  let δ := recordSignedNat negative (g k)
  have hAbs (j : J) : (δ j).natAbs = g k j := by
    by_cases h : d j < 0 <;> simp [δ,recordSignedNat,negative,h]
  refine ⟨δ,(hs (g k) (List.get_mem s k)).1.2,?_,?_,?_,?_⟩
  · intro j hj
    simp [δ,recordSignedNat,hFrozen j hj]
  · intro j
    have hLe : g k j ≤ a j := by
      rw [← hSumAt]
      exact single_le_sum (fun l _ => Nat.zero_le (g l j)) (mem_univ k)
    have hCast : (g k j : ℤ) ≤ (a j : ℤ) := by exact_mod_cast hLe
    by_cases h : d j < 0
    · have hA : (a j : ℤ) = -(d j) := Int.ofNat_natAbs_of_nonpos h.le
      simp [h,δ,recordSignedNat,negative]
      omega
    · have hA : (a j : ℤ) = d j := Int.ofNat_natAbs_of_nonneg (le_of_not_gt h)
      simp [h,δ,recordSignedNat,negative]
      omega
  · simpa only [hAbs] using hPos
  · simpa only [hAbs,hSumAt] using hStrict

#print axioms record_bounded_frozen_step

end DLP.PaperC
