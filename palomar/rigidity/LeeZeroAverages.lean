module

public import S2EqualityAverages

@[expose] public section


namespace DLP.PaperC

open Finset DLP.Structural
open scoped BigOperators

/-- The near-equality part of S2 needed by the zero class. Only the
zero row and column require reciprocity. -/
theorem lee_zero_average_profile (a : Fin 4 → ℝ) (x : Fin 4 → Fin 4 → ℝ)
    (n D M : ℝ) (hn : 0 < n) (hD : 0 ≤ D) (hsmall : 8 * D ≤ n)
    (ha : ∀ i, 0 ≤ a i) (hmass : ∑ i, a i = n)
    (hrow : ∀ i, (∑ k, x i k) ≤ D)
    (hrec : ∀ i, a i * x i 0 = a 0 * x 0 i)
    (hcomp : ∀ i j, a (leeCompletion i j) - M ≤
      x i (leeCompletion i j) + x j (leeCompletion i j)) :
    let s := 2 * D + 4 * M - n
    let center := (a 0 - M) / 2
    0 ≤ s ∧ |a 0 - n / 4| ≤ 6 * s ∧ |center - D / 4| ≤ 3 * s ∧
      0 ≤ x 0 0 - center ∧ x 0 0 - center ≤ 2 * s := by
  intro s center
  let row (i : Fin 4) := D - ∑ k, x i k
  let col (i : Fin 4) := x i 0 - center
  have hrow₀ (i : Fin 4) : 0 ≤ row i := sub_nonneg.mpr (hrow i)
  have hcol₀ (i : Fin 4) : 0 ≤ col i := by
    have h := hcomp i i
    have hi : leeCompletion i i = 0 := by simp [leeCompletion]
    rw [hi] at h
    dsimp [col, center]
    linarith only [h]
  have htotal : (∑ i, row i) + ∑ i, col i ≤ 2 * s := by
    have h01 := hcomp 0 1
    have h02 := hcomp 0 2
    have h03 := hcomp 0 3
    have h12 := hcomp 1 2
    have h13 := hcomp 1 3
    have h23 := hcomp 2 3
    norm_num [Fin.sum_univ_succ, leeCompletion] at hmass h01 h02 h03 h12 h13 h23
    dsimp [row, col, center, s]
    norm_num [Fin.sum_univ_succ]
    linarith only [hmass, h01, h02, h03, h12, h13, h23]
  have hrcol : row 0 + ∑ i, col i ≤ 2 * s := by
    have hr : row 0 ≤ ∑ i, row i :=
      single_le_sum (fun i _ => hrow₀ i) (mem_univ 0)
    linarith only [hr, htotal]
  have hsum₀ : 0 ≤ ∑ i, col i := sum_nonneg (fun i _ => hcol₀ i)
  have hs : 0 ≤ s := by linarith only [hrcol, hrow₀ 0, hsum₀]
  have hcol0 : col 0 ≤ 2 * s := by
    have hh : col 0 ≤ ∑ i, col i :=
      single_le_sum (fun i _ => hcol₀ i) (mem_univ 0)
    linarith only [hh, hrcol, hrow₀ 0]
  let loss := a 0 * row 0 + ∑ i, a i * col i
  have ha_le (i : Fin 4) : a i ≤ n := by
    rw [← hmass]
    exact single_le_sum (fun j _ => ha j) (mem_univ i)
  have hloss₀ : 0 ≤ loss :=
    add_nonneg (mul_nonneg (ha 0) (hrow₀ 0)) (sum_nonneg (fun i _ => mul_nonneg (ha i) (hcol₀ i)))
  have hloss : loss ≤ 2 * n * s := by
    calc
      _ ≤ n * row 0 + ∑ i, n * col i :=
        add_le_add (mul_le_mul_of_nonneg_right (ha_le 0) (hrow₀ 0))
          (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (ha_le i) (hcol₀ i)))
      _ = n * (row 0 + ∑ i, col i) := by rw [mul_add, mul_sum]
      _ ≤ n * (2 * s) := mul_le_mul_of_nonneg_left hrcol hn.le
      _ = _ := by ring
  have hweight : n * center + ∑ i, a i * col i = a 0 * (D - row 0) := by
    calc
      _ = (∑ i, a i * center) + ∑ i, a i * col i := by rw [← sum_mul, hmass]
      _ = ∑ i, a i * x i 0 := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        dsimp [col]
        ring
      _ = ∑ i, a 0 * x 0 i := sum_congr rfl (fun i _ => hrec i)
      _ = _ := by rw [← mul_sum]; dsimp [row]; ring
  have hcenter : n * center = a 0 * D - loss := by
    dsimp [loss]
    linarith only [hweight]
  have hp : 0 < n - 2 * D := by linarith only [hn, hsmall]
  have hslope : (n - 2 * D) * (6 * s) ≥ 4 * n * s := by
    have h := mul_le_mul_of_nonneg_right hsmall hs
    have h' := mul_nonneg hn.le hs
    nlinarith only [h, h']
  have hid : (n - 2 * D) * (a 0 - n / 4) = n * s / 4 - 2 * loss := by
    dsimp [center, s] at hcenter ⊢
    linarith only [hcenter]
  have hns := mul_nonneg hn.le hs
  have haerr : |a 0 - n / 4| ≤ 6 * s := by
    refine abs_le.mpr ⟨(le_of_mul_le_mul_left ?_ hp), (le_of_mul_le_mul_left ?_ hp)⟩
    · rw [hid]
      have hneg : (n - 2 * D) * (-(6 * s)) = -((n - 2 * D) * (6 * s)) := by ring
      rw [hneg]
      linarith only [hloss, hslope, hns]
    · rw [hid]
      linarith only [hloss₀, hslope, hns]
  have hj : n * (center - D / 4) = D * (a 0 - n / 4) - loss := by
    linarith only [hcenter]
  have hjerr : |center - D / 4| ≤ 3 * s := by
    obtain ⟨hl, hu⟩ := abs_le.mp haerr
    have hl' := mul_le_mul_of_nonneg_left hl hD
    have hu' := mul_le_mul_of_nonneg_left hu hD
    have ht := mul_le_mul_of_nonneg_right hsmall hs
    refine abs_le.mpr ⟨(le_of_mul_le_mul_left ?_ hn), (le_of_mul_le_mul_left ?_ hn)⟩
    · rw [hj]
      linarith only [hl', ht, hloss, hns]
    · rw [hj]
      linarith only [hu', ht, hloss₀, hns]
  exact ⟨hs, haerr, hjerr, hcol₀ 0, hcol0⟩

#print axioms lee_zero_average_profile

end DLP.PaperC
