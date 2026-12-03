import ThreeBlockReserveRepairBudget
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace DLP.PaperC

open Finset
open scoped Classical

/-- A per-root change cap transfers a common-neighbor error bound
from the preliminary sample to the corrected reserve. -/
theorem reserve_common_error_after_repair {Q V : Type*} (pool : Finset V) (roots : Finset Q)
    (raw repaired : Q → Finset V) (target ε : ℝ) (cap : ℕ)
    (hRaw : |((reserveCommonIn pool roots raw).card : ℝ) - target| ≤ ε)
    (hCap : ∀ q ∈ roots, ((raw q \ repaired q) ∪ (repaired q \ raw q)).card ≤ cap) :
    |((reserveCommonIn pool roots repaired).card : ℝ) - target| ≤ ε + (roots.card : ℝ) * cap := by
  let a := (reserveCommonIn pool roots raw).card
  let b := (reserveCommonIn pool roots repaired).card
  have hChanges : ((a : ℤ) - b).natAbs ≤ roots.card * cap := by
    refine (reserve_common_change pool roots raw repaired).trans ?_
    calc
      _ ≤ ∑ _q ∈ roots, cap := sum_le_sum hCap
      _ = _ := by simp [Nat.mul_comm]
  have h₁ : (a : ℝ) ≤ b + (roots.card : ℝ) * cap := by
    exact_mod_cast (show a ≤ b + roots.card*cap by omega)
  have h₂ : (b : ℝ) ≤ a + (roots.card : ℝ) * cap := by
    exact_mod_cast (show b ≤ a + roots.card*cap by omega)
  have hChangesR : |(a : ℝ) - b| ≤ (roots.card : ℝ) * cap :=
    abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  change |(b : ℝ) - target| ≤ _
  have he : (b : ℝ) - target = ((b : ℝ) - a) + ((a : ℝ) - target) := by linarith
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm (b : ℝ) a]
  linarith only [hChangesR,hRaw]

/-- For a group of order n and a target cell of order at least eta n,
the sampling margin and the two repair caps imply prescribed accuracy
for every common neighborhood of order at most eight. -/
theorem reserve_common_error_at_scale {Q V : Type*} (pool : Finset V) (roots : Finset Q)
    (raw repaired : Q → Finset V) (target ε η ζ : ℝ) (n M : ℕ)
    (hζ : 0 < ζ) (hM : 0 < M) (hRoots : roots.card ≤ 8)
    (hPool : η*n ≤ (pool.card : ℝ))
    (hSmall : 17*ε ≤ ζ*η/2) (hLarge : 64 ≤ ζ*η*(M : ℝ))
    (hRaw : |((reserveCommonIn pool roots raw).card : ℝ) - target| ≤ 17*ε*n)
    (hCap : ∀ q ∈ roots, ((raw q \ repaired q) ∪ (repaired q \ raw q)).card ≤ 2*(n/M)) :
    |((reserveCommonIn pool roots repaired).card : ℝ) - target| ≤ ζ*(pool.card : ℝ) := by
  have hBound := reserve_common_error_after_repair pool roots raw repaired target (17*ε*n) (2*(n/M)) hRaw hCap
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hDiv : (↑(n/M : ℕ) : ℝ) * (M : ℝ) ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n M
  have hCaps : (16 : ℝ) * (↑(n/M : ℕ) : ℝ) ≤ ζ*η*n/4 := by
    apply le_of_mul_le_mul_right _ hM'
    have h₁ := mul_le_mul_of_nonneg_left hDiv (show (0 : ℝ) ≤ 16 by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right hLarge hn
    nlinarith only [h₁,h₂]
  have hRoots' : (roots.card : ℝ) ≤ 8 := by exact_mod_cast hRoots
  have hChanges : (roots.card : ℝ) * ((2*(n/M) : ℕ) : ℝ) ≤ ζ*η*n/4 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_right hRoots' (show 0 ≤ (2 : ℝ) * (↑(n/M : ℕ) : ℝ) by positivity)
    linarith only [h,hCaps]
  have hSample := mul_le_mul_of_nonneg_right hSmall hn
  have hTarget := mul_le_mul_of_nonneg_left hPool hζ.le
  have hZ : 0 ≤ ζ*η*n := by
    have h := mul_le_mul_of_nonneg_right hLarge hn
    by_contra! hneg
    have := mul_neg_of_neg_of_pos hneg hM'
    nlinarith only [this,h,hn]
  linarith only [hBound,hChanges,hSample,hTarget,hZ]

#print axioms reserve_common_error_at_scale

#print axioms reserve_common_error_after_repair

end DLP.PaperC
