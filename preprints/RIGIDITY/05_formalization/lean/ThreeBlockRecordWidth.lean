import ThreeBlockRecordGenerators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Lattice

namespace DLP.PaperC

open Finset
open scoped Classical

theorem record_conformal_pair_decreases {R : Type*} [Fintype R] (x y δ : R → ℤ)
    (hShape : ∀ j, if x j - y j < 0 then x j - y j ≤ δ j ∧ δ j ≤ 0
      else 0 ≤ δ j ∧ δ j ≤ x j - y j)
    (i : R) (hPos : 0 < (δ i).natAbs) (hStrict : (δ i).natAbs < (x i - y i).natAbs) :
    (∑ j : R, ((x j - δ j)^2 + (y j + δ j)^2)) <
      ∑ j : R, ((x j)^2 + (y j)^2) := by
  apply record_conformal_move_decreases
  · intro j
    have h := hShape j
    split_ifs at h with hNeg
    · exact mul_nonneg_of_nonpos_of_nonpos h.2 (sub_nonpos.mpr h.1)
    · exact mul_nonneg h.1 (sub_nonneg.mpr h.2)
  · refine ⟨i,?_⟩
    have h := hShape i
    have ha : (0 : ℤ) < ((δ i).natAbs : ℤ) := by exact_mod_cast hPos
    have hb : ((δ i).natAbs : ℤ) < ((x i - y i).natAbs : ℤ) := by exact_mod_cast hStrict
    split_ifs at h with hNeg
    · rw [Int.ofNat_natAbs_of_nonpos h.2] at ha hb
      rw [Int.ofNat_natAbs_of_nonpos hNeg.le] at hb
      exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · rw [Int.ofNat_natAbs_of_nonneg h.1] at ha hb
      rw [Int.ofNat_natAbs_of_nonneg (le_of_not_gt hNeg)] at hb
      exact mul_pos ha (by omega)

/-- Uniform pairwise control yields the same bound around the exact
record mean in the cell, including for cells of bounded order. -/
theorem record_width_from_pairwise {V : Type*} (cell : Finset V)
    (x : V → ℤ) (u : V) (W : ℕ) (hu : u ∈ cell)
    (hPair : ∀ v ∈ cell, (x u - x v).natAbs ≤ W) :
    |(x u : ℝ) - (∑ v ∈ cell, (x v : ℝ)) / (cell.card : ℝ)| ≤ W := by
  have hn : (0 : ℝ) < cell.card := by
    exact_mod_cast card_pos.mpr ⟨u,hu⟩
  have hd (v : V) (hv : v ∈ cell) : |(x u : ℝ) - (x v : ℝ)| ≤ W := by
    exact_mod_cast (show |x u - x v| ≤ (W : ℤ) from by
      simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr (hPair v hv)))
  have hSum : (∑ v ∈ cell, ((x u : ℝ) - (x v : ℝ))) =
      (cell.card : ℝ) * x u - ∑ v ∈ cell, (x v : ℝ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  have hDiv : (x u : ℝ) - (∑ v ∈ cell, (x v : ℝ)) / (cell.card : ℝ) =
      (∑ v ∈ cell, ((x u : ℝ) - (x v : ℝ))) / (cell.card : ℝ) := by
    rw [hSum,sub_div,mul_comm (cell.card : ℝ),mul_div_cancel_right₀ _ hn.ne']
  rw [hDiv,abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).2
  calc
    _ ≤ ∑ v ∈ cell, |(x u : ℝ) - (x v : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ cell, (W : ℝ) := sum_le_sum hd
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

/-- A minimum in the finite set of feasible labelings gives one
balanced labeling simultaneously in all cells and record coordinates. -/
theorem record_balanced_of_descent {S V C R : Type*} (states : Finset S)
    (hs : states.Nonempty) (cell : C → Finset V) (d : S → V → R → ℤ)
    (energy : S → ℤ) (W : ℕ)
    (hImprove : ∀ s ∈ states, ∀ c u v, u ∈ cell c → v ∈ cell c → ∀ j,
      W < (d s u j - d s v j).natAbs → ∃ s' ∈ states, energy s' < energy s) :
    ∃ s ∈ states, ∀ c u, u ∈ cell c → ∀ j,
      |(d s u j : ℝ) - (∑ v ∈ cell c, (d s v j : ℝ)) / ((cell c).card : ℝ)| ≤ W := by
  obtain ⟨s,hs,hMin⟩ := exists_min_image states energy hs
  refine ⟨s,hs,?_⟩
  intro c u hu j
  apply record_width_from_pairwise (cell c) (fun v => d s v j) u W hu
  intro v hv
  by_contra! hLarge
  obtain ⟨s',hs',hBetter⟩ := hImprove s hs c u v hu hv j hLarge
  exact (not_lt_of_ge (hMin s' hs')) hBetter

#print axioms record_balanced_of_descent


#print axioms record_conformal_pair_decreases
#print axioms record_width_from_pairwise

end DLP.PaperC
