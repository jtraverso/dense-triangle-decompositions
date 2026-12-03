import ThreeBlockScaleGaps
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Count the size cuts preceding this cell in the ordered list. -/
def scaleGroupIndex (size : ℕ → ℝ) (cut : ℝ) (i : ℕ) : ℕ :=
  ((range i).filter (fun k => size k/size (k+1) < cut)).card

private theorem scale_group_index_step (size : ℕ → ℝ) (cut : ℝ) (i : ℕ) :
    scaleGroupIndex size cut (i+1) =
      scaleGroupIndex size cut i + if size i/size (i+1) < cut then 1 else 0 := by
  unfold scaleGroupIndex
  rw [range_add_one]
  by_cases h : size i/size (i+1) < cut
  · rw [filter_insert,ite_eq_left h,ite_eq_left h,card_insert_of_notMem]
    simp
  · rw [filter_insert,ite_eq_right h,ite_eq_right h,Nat.add_zero]

theorem scale_group_index_monotone (size : ℕ → ℝ) (cut : ℝ) :
    Monotone (scaleGroupIndex size cut) := by
  intro i j hij
  exact card_le_card (filter_subset_filter _ (range_mono hij))

private theorem scale_group_index_same_of_no_cut (size : ℕ → ℝ) (cut : ℝ)
    {i j : ℕ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → ¬ size k/size (k+1) < cut) :
    scaleGroupIndex size cut i = scaleGroupIndex size cut j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with he | hlt
    · rw [he]
    · rw [scale_group_index_step,ite_eq_right (h j (by omega) (by omega)),Nat.add_zero]
      exact ih (by omega) (fun k hik hkj => h k hik (by omega))

/-- If the gap search excludes ratios between the cut and the
retained ratio, cells within a group differ only by the bounded
product of the retained ratios. -/
theorem scale_group_compare (size : ℕ → ℝ) (cut β : ℝ) (hβ : 0 ≤ β)
    {i j : ℕ} (hij : i ≤ j)
    (hSize : ∀ k ≤ j, 0 < size k)
    (hGap : ∀ k < j, size k/size (k+1) < cut ∨ β ≤ size k/size (k+1))
    (hGroup : scaleGroupIndex size cut i = scaleGroupIndex size cut j) :
    β^(j-i)*size j ≤ size i := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero hij]; simp
  | succ j ih =>
    rcases eq_or_lt_of_le hij with he | hlt
    · rw [he]; simp
    · have hj : i ≤ j := by omega
      have hMono := scale_group_index_monotone size cut
      have hPrev := hMono hj
      have hNext := hMono (show j ≤ j+1 by omega)
      have heq : scaleGroupIndex size cut i = scaleGroupIndex size cut j := by omega
      have hNo : ¬ size j/size (j+1) < cut := by
        intro h
        rw [scale_group_index_step,ite_eq_left h] at hGroup
        omega
      have hRatio := (le_div_iff₀ (hSize (j+1) le_rfl)).1
        ((hGap j (by omega)).resolve_left hNo)
      calc
        _ = β^(j-i)*(β*size (j+1)) := by
          rw [show j+1-i=j-i+1 by omega,pow_succ]
          ring
        _ ≤ β^(j-i)*size j := mul_le_mul_of_nonneg_left hRatio (pow_nonneg hβ _)
        _ ≤ size i := ih hj (fun k hk => hSize k (by omega))
          (fun k hk => hGap k (by omega)) heq

/-- Any two cells in different groups are separated by a cut.
Monotonicity of the ordered sizes transfers that cut to the two cells. -/
theorem scale_groups_separated (size : ℕ → ℝ) (cut : ℝ) (hCut : 0 ≤ cut)
    (hOrder : Monotone size) (hPositive : ∀ k, 0 < size k)
    {i j : ℕ} (hij : i ≤ j)
    (hGroup : scaleGroupIndex size cut i ≠ scaleGroupIndex size cut j) :
    size i < cut*size j := by
  have hHas : ∃ k, i ≤ k ∧ k < j ∧ size k/size (k+1) < cut := by
    by_contra! h
    exact hGroup (scale_group_index_same_of_no_cut size cut hij
      (fun k hik hkj => not_lt_of_ge (h k hik hkj)))
  obtain ⟨k,hik,hkj,hRatio⟩ := hHas
  calc
    _ ≤ size k := hOrder hik
    _ < cut*size (k+1) := (div_lt_iff₀ (hPositive _)).1 hRatio
    _ ≤ cut*size j := mul_le_mul_of_nonneg_left (hOrder (by omega)) hCut

#print axioms scale_group_compare
#print axioms scale_groups_separated

end

end DLP.PaperC
