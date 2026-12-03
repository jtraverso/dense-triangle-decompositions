import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import FiveLayerCertificates

namespace DLP.PaperC

open Finset
open scoped BigOperators

namespace FiveLayers

private def certificateAt (i : Fin certificates.length) : List ℕ × List (List ℕ) :=
  certificates.get i

private def countAt (i : Fin certificates.length) (x y z : Fin 5) : ℕ :=
  ((certificateAt i).2.filter fun D => D.contains (25*x.val+5*y.val+z.val)).length

/-- The finite verification in physical role coordinates. Each certificate
is summed before normalization, so the role-edge load is its number of covers. -/
private def CountsCorrect (i : Fin certificates.length) : Prop :=
  let s := (certificateAt i).1
  let k := (certificateAt i).2.length
  let a := countAt i
  0 < k ∧ k ≤ 7 ∧
  (∀ x y z, a x y z ≤ k) ∧
  (∀ x y z, 0 < a x y z ↔ x ≠ y ∧ x ≠ z ∧ s[y.val]! ≠ z.val) ∧
  (∀ x y, ∑ z, a x y z = if x = y then 0 else k) ∧
  (∀ x z, ∑ y, a x y z = if x = z then 0 else k) ∧
  (∀ y z, ∑ x, a x y z = if s[y.val]! = z.val then 0 else k)

private instance (i : Fin certificates.length) : Decidable (CountsCorrect i) := by
  unfold CountsCorrect
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_counts_correct : ∀ i, CountsCorrect i := by
  decide

private def HasRepresentative (σ : Equiv.Perm (Fin 5)) : Prop :=
  ∃ (i : Fin certificates.length) (g : Equiv.Perm (Fin 5)), ∀ y : Fin 5,
    (certificateAt i).1[(g y).val]! = (g (σ y)).val

private def layerPermutations : List (Equiv.Perm (Fin 5)) :=
  permsOfList (List.finRange 5)

local instance : NeZero certificates.length := ⟨by decide⟩
local instance : NeZero layerPermutations.length := ⟨by decide⟩

-- For each enumerated permutation, the certificate and conjugating permutation.
private def representatives : List (Fin certificates.length × Fin layerPermutations.length) := [
  (6,0), (5,64), (5,60), (3,90), (5,61), (3,91), (5,48), (4,100),
  (3,72), (1,96), (3,73), (1,97), (5,50), (3,77), (3,74), (1,101),
  (4,97), (1,98), (5,51), (3,76), (4,96), (1,99), (3,75), (1,100),
  (5,0), (4,4), (4,0), (2,90), (4,1), (2,91), (3,0), (2,0),
  (1,0), (0,0), (1,1), (0,1), (3,2), (1,5), (1,2), (0,5),
  (2,2), (0,2), (3,3), (1,4), (2,3), (0,3), (1,3), (0,4),
  (5,6), (4,22), (3,14), (1,23), (3,15), (1,22), (3,6), (2,6),
  (1,14), (0,23), (1,15), (0,22), (4,6), (2,77), (1,6), (0,6),
  (2,15), (0,15), (4,7), (2,76), (2,14), (0,14), (1,7), (0,7),
  (5,8), (3,16), (3,12), (1,21), (4,19), (1,19), (4,8), (2,16),
  (1,8), (0,16), (2,73), (0,8), (3,8), (1,16), (1,12), (0,21),
  (2,8), (0,19), (4,11), (1,11), (2,12), (0,11), (2,75), (0,12),
  (5,9), (3,17), (4,18), (1,18), (3,13), (1,20), (4,9), (2,17),
  (2,72), (0,9), (1,9), (0,17), (4,10), (1,10), (2,74), (0,13),
  (2,13), (0,10), (3,9), (1,17), (2,9), (0,18), (1,13), (0,20)]

private def representative (a : Fin layerPermutations.length) :
    Fin certificates.length × Fin layerPermutations.length :=
  representatives.getD a.val (⟨0,by decide⟩,⟨0,by decide⟩)

private def RepresentativeCorrect (a : Fin layerPermutations.length) : Prop :=
  let g := layerPermutations.get (representative a).2
  let σ := layerPermutations.get a
  ∀ y : Fin 5, (certificateAt (representative a).1).1[(g y).val]! = (g (σ y)).val

private instance (a : Fin layerPermutations.length) : Decidable (RepresentativeCorrect a) := by
  unfold RepresentativeCorrect
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem representatives_correct : ∀ a, RepresentativeCorrect a := by
  decide

private theorem every_permutation_has_representative (σ : Equiv.Perm (Fin 5)) :
    HasRepresentative σ := by
  have hm : σ ∈ layerPermutations :=
    mem_permsOfList_of_mem (fun x _ => List.mem_finRange x)
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp hm
  rw [← ha]
  exact ⟨(representative a).1,layerPermutations.get (representative a).2,
    representatives_correct a⟩

noncomputable section

/-- On five vertices per role, complete tripartite edges minus the
three normalized perfect matchings admit positive triangle weights. -/
theorem normalized_five_layer_weights (σ : Equiv.Perm (Fin 5)) :
    ∃ w : Fin 5 → Fin 5 → Fin 5 → ℝ,
      (∀ x y z, 0 ≤ w x y z ∧ w x y z ≤ 1) ∧
      (∀ x y z, x ≠ y ∧ x ≠ z ∧ σ y ≠ z → 1/7 ≤ w x y z) ∧
      (∀ x y z, ¬(x ≠ y ∧ x ≠ z ∧ σ y ≠ z) → w x y z = 0) ∧
      (∀ x y, x ≠ y → ∑ z, w x y z = 1) ∧
      (∀ x z, x ≠ z → ∑ y, w x y z = 1) ∧
      (∀ y z, σ y ≠ z → ∑ x, w x y z = 1) := by
  obtain ⟨i,g,hg⟩ := every_permutation_has_representative σ
  obtain ⟨hpos,hle,hmax,hsupport,hXY,hXZ,hYZ⟩ := certificate_counts_correct i
  let k := (certificateAt i).2.length
  let s := (certificateAt i).1
  let w (x y z : Fin 5) := (countAt i (g x) (g y) (g z) : ℝ)/k
  have hk : (0 : ℝ) < k := by exact_mod_cast hpos
  have h7 : (k : ℝ) ≤ 7 := by exact_mod_cast hle
  have he (y z : Fin 5) : s[(g y).val]! = (g z).val ↔ σ y = z := by
    rw [hg y]
    exact ⟨fun h => g.injective (Fin.ext h),fun h => by rw [h]⟩
  have hallow (x y z : Fin 5) :
      0 < countAt i (g x) (g y) (g z) ↔ x ≠ y ∧ x ≠ z ∧ σ y ≠ z := by
    rw [hsupport]
    exact and_congr g.injective.ne_iff (and_congr g.injective.ne_iff (he y z).not)
  refine ⟨w,?_,?_,?_,?_,?_,?_⟩
  · intro x y z
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hk.le
    · exact (div_le_one hk).mpr (Nat.cast_le.mpr (hmax (g x) (g y) (g z)))
  · intro x y z h
    apply (le_div_iff₀ hk).mpr
    have hw : (1 : ℝ) ≤ countAt i (g x) (g y) (g z) := by
      exact_mod_cast (hallow x y z).mpr h
    linarith
  · intro x y z hn
    have he := Nat.eq_zero_of_not_pos (fun hp => hn ((hallow x y z).mp hp))
    simp [w,he]
  · intro x y hxy
    simp only [w]
    rw [← sum_div,Equiv.sum_comp g (fun z => (countAt i (g x) (g y) z : ℝ)),
      ← Nat.cast_sum,hXY,ite_eq_right (g.injective.ne hxy)]
    exact div_self hk.ne'
  · intro x z hxz
    simp only [w]
    rw [← sum_div,Equiv.sum_comp g (fun y => (countAt i (g x) y (g z) : ℝ)),
      ← Nat.cast_sum,hXZ,ite_eq_right (g.injective.ne hxz)]
    exact div_self hk.ne'
  · intro y z hyz
    simp only [w]
    rw [← sum_div,Equiv.sum_comp g (fun x => (countAt i x (g y) (g z) : ℝ)),
      ← Nat.cast_sum,hYZ,ite_eq_right (fun h => hyz ((he y z).mp h))]
    exact div_self hk.ne'

theorem five_layer_weights (p q r : Equiv.Perm (Fin 5)) :
    ∃ w : Fin 5 → Fin 5 → Fin 5 → ℝ,
      (∀ x y z, 0 ≤ w x y z ∧ w x y z ≤ 1) ∧
      (∀ x y z, p x ≠ y ∧ q x ≠ z ∧ r y ≠ z → 1/7 ≤ w x y z) ∧
      (∀ x y z, ¬(p x ≠ y ∧ q x ≠ z ∧ r y ≠ z) → w x y z = 0) ∧
      (∀ x y, p x ≠ y → ∑ z, w x y z = 1) ∧
      (∀ x z, q x ≠ z → ∑ y, w x y z = 1) ∧
      (∀ y z, r y ≠ z → ∑ x, w x y z = 1) := by
  let σ := (p.trans r).trans q.symm
  obtain ⟨v,hv,hpos,hzero,hXY,hXZ,hYZ⟩ := normalized_five_layer_weights σ
  let w x y z := v x (p.symm y) (q.symm z)
  have hxy (x y : Fin 5) : x = p.symm y ↔ p x = y := by
    exact ⟨fun h => by rw [h,p.apply_symm_apply],fun h => by rw [← h,p.symm_apply_apply]⟩
  have hxz (x z : Fin 5) : x = q.symm z ↔ q x = z := by
    exact ⟨fun h => by rw [h,q.apply_symm_apply],fun h => by rw [← h,q.symm_apply_apply]⟩
  have hyz (y z : Fin 5) : σ (p.symm y) = q.symm z ↔ r y = z := by
    dsimp [σ]
    rw [p.apply_symm_apply]
    exact q.symm.injective.eq_iff
  have he (x y z : Fin 5) :
      x ≠ p.symm y ∧ x ≠ q.symm z ∧ σ (p.symm y) ≠ q.symm z ↔
      p x ≠ y ∧ q x ≠ z ∧ r y ≠ z :=
    and_congr (hxy x y).not (and_congr (hxz x z).not (hyz y z).not)
  refine ⟨w,fun x y z => hv _ _ _,fun x y z h => hpos _ _ _ ((he x y z).mpr h),
    fun x y z h => hzero _ _ _ ((he x y z).not.mpr h),?_,?_,?_⟩
  · intro x y h
    change (∑ z, v x (p.symm y) (q.symm z)) = 1
    rw [Equiv.sum_comp q.symm (v x (p.symm y))]
    exact hXY _ _ ((hxy x y).not.mpr h)
  · intro x z h
    change (∑ y, v x (p.symm y) (q.symm z)) = 1
    rw [Equiv.sum_comp p.symm (fun y => v x y (q.symm z))]
    exact hXZ _ _ ((hxz x z).not.mpr h)
  · intro y z h
    exact hYZ _ _ ((hyz y z).not.mpr h)

#print axioms normalized_five_layer_weights
#print axioms five_layer_weights

end
end FiveLayers
end DLP.PaperC
