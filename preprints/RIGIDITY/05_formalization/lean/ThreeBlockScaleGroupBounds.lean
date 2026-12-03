import ThreeBlockScaleGroups
import ThreeBlockReserveDensityGaps
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DLP.PaperC

open Finset

/-- Only the number of adjacent ratios bounds the index of a usable
gap in the preselected list of tolerances. -/
theorem scale_choose_ratio_cut (size : ℕ → ℝ) (n : ℕ) (threshold : ℕ → ℝ)
    (hThreshold : StrictAnti threshold) :
    ∃ i < n+1, ∀ k < n, size k/size (k+1) < threshold (i+1) ∨
      threshold i ≤ size k/size (k+1) := by
  simpa only [card_range,mem_range] using
    reserve_classify_pair_rates (range n) (fun k => size k/size (k+1)) threshold hThreshold

/-- Bound the total of any collection of cells in groups strictly
earlier than the chosen cell. This applies both to the whole prefix
and to a single preceding group. -/
theorem scale_earlier_cells_mass {size : ℕ → ℝ} {cut : ℝ}
    (hCut : 0 ≤ cut) (hOrder : Monotone size) (hPositive : ∀ k, 0 < size k)
    (earlier : Finset ℕ) (j : ℕ)
    (hEarly : ∀ i ∈ earlier, scaleGroupIndex size cut i < scaleGroupIndex size cut j) :
    ∑ i ∈ earlier, size i ≤ (earlier.card : ℝ)*cut*size j := by
  calc
    _ ≤ ∑ _i ∈ earlier, cut*size j := by
      apply sum_le_sum
      intro i hi
      have hij := hEarly i hi
      have hOrder' : i ≤ j := by
        by_contra! h
        exact (not_le_of_gt hij) (scale_group_index_monotone size cut h.le)
      exact (scale_groups_separated size cut hCut hOrder hPositive hOrder' hij.ne).le
    _ = _ := by simp [sum_const,nsmul_eq_mul,mul_assoc]

/-- Include the bounded number of named vertices in the old-vertex
bound of (6). -/
theorem scale_earlier_mass_with_names {size : ℕ → ℝ} {cut ε K H : ℝ}
    (hCut : 0 ≤ cut) (hOrder : Monotone size) (hPositive : ∀ k, 0 < size k)
    (earlier : Finset ℕ) (j : ℕ)
    (hEarly : ∀ i ∈ earlier, scaleGroupIndex size cut i < scaleGroupIndex size cut j)
    (hCount : (earlier.card : ℝ) ≤ K)
    (hCutBudget : K*cut ≤ ε/2) (hNamed : H ≤ ε*size j/2) :
    H + ∑ i ∈ earlier, size i ≤ ε*size j := by
  have hMass := scale_earlier_cells_mass hCut hOrder hPositive earlier j hEarly
  have hK := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCount hCut)
    (hPositive j).le
  have hBudget := mul_le_mul_of_nonneg_right hCutBudget (hPositive j).le
  linarith only [hMass,hK,hBudget,hNamed]

/-- A common exponent bound replaces the number of adjacent steps
in each group. Applied to the top group, this bounds its smallest
cell by a fixed fraction of the host order. -/
theorem scale_group_top_fraction {size : ℕ → ℝ} {cut β n K : ℝ}
    (hβ : 0 ≤ β ∧ β ≤ 1) {i j steps : ℕ} (hij : i ≤ j) (hSteps : j-i ≤ steps)
    (hSize : ∀ k ≤ j, 0 < size k)
    (hGap : ∀ k < j, size k/size (k+1) < cut ∨ β ≤ size k/size (k+1))
    (hGroup : scaleGroupIndex size cut i = scaleGroupIndex size cut j)
    (hTop : n/K ≤ size j) :
    β^steps*(n/K) ≤ size i := by
  have hGroupSize := scale_group_compare size cut β hβ.1 hij hSize hGap hGroup
  have hPow := pow_le_pow_of_le_one hβ.1 hβ.2 hSteps
  calc
    _ ≤ β^steps*size j := mul_le_mul_of_nonneg_left hTop (pow_nonneg hβ.1 _)
    _ ≤ β^(j-i)*size j := mul_le_mul_of_nonneg_right hPow (hSize j le_rfl).le
    _ ≤ _ := hGroupSize

#print axioms scale_choose_ratio_cut
#print axioms scale_earlier_cells_mass
#print axioms scale_earlier_mass_with_names
#print axioms scale_group_top_fraction

end DLP.PaperC
