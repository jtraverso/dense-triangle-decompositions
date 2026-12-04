module

public import LeeZeroAverages

@[expose] public section


namespace DLP.PaperC

open Finset DLP.Structural
open scoped Classical BigOperators

set_option maxHeartbeats 2000000 in
/-- Every row deficit and each independent completion deficit is part of
the same nonnegative budget. Diagonal completions use half of their slack. -/
theorem lee_mean_deficit_bounds (a : Fin 4 → ℝ) (x : Fin 4 → Fin 4 → ℝ) (n D M : ℝ)
    (hmass : ∑ i, a i = n) (hrow : ∀ i, (∑ j, x i j) ≤ D)
    (hcomp : ∀ i j, a (leeCompletion i j) - M ≤
      x i (leeCompletion i j) + x j (leeCompletion i j)) :
    let s := 2 * D + 4 * M - n
    0 ≤ s ∧ (∀ i, D - (∑ j, x i j) ≤ 2 * s) ∧
      (∀ i, x i 0 - (a 0 - M) / 2 ≤ 2 * s) ∧
      (∀ i j, x i (leeCompletion i j) + x j (leeCompletion i j) -
        (a (leeCompletion i j) - M) ≤ if i = j then 4 * s else 2 * s) := by
  intro s
  let r (i : Fin 4) := D - ∑ j, x i j
  let e (i : Fin 4) := x i 0 - (a 0 - M) / 2
  let g (i j : Fin 4) := x i (leeCompletion i j) + x j (leeCompletion i j) -
    (a (leeCompletion i j) - M)
  have hr (i : Fin 4) : 0 ≤ r i := sub_nonneg.mpr (hrow i)
  have hg (i j : Fin 4) : 0 ≤ g i j := sub_nonneg.mpr (hcomp i j)
  have hd (i : Fin 4) : g i i = 2 * e i := by
    have h : leeCompletion i i = 0 := by simp [leeCompletion]
    simp only [g, e, h]
    ring
  have he (i : Fin 4) : 0 ≤ e i := by linarith only [hg i i, hd i]
  have hsum : (∑ i, r i) + (∑ i, e i) +
      (g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3) = 2 * s := by
    dsimp [r, e, g, s]
    norm_num [Fin.sum_univ_succ, leeCompletion] at hmass ⊢
    linarith only [hmass]
  have hr₀ : 0 ≤ ∑ i, r i := sum_nonneg fun i _ => hr i
  have he₀ : 0 ≤ ∑ i, e i := sum_nonneg fun i _ => he i
  have hp₀ : 0 ≤ g 0 1 + g 0 2 + g 0 3 + g 1 2 + g 1 3 + g 2 3 := by
    linarith only [hg 0 1, hg 0 2, hg 0 3, hg 1 2, hg 1 3, hg 2 3]
  have hs : 0 ≤ s := by linarith only [hsum, hr₀, he₀, hp₀]
  have hr' (i : Fin 4) : r i ≤ 2 * s := by
    have h := single_le_sum (fun j _ => hr j) (mem_univ i)
    linarith only [h, hsum, he₀, hp₀]
  have he' (i : Fin 4) : e i ≤ 2 * s := by
    have h := single_le_sum (fun j _ => he j) (mem_univ i)
    linarith only [h, hsum, hr₀, hp₀]
  have hsym (i j : Fin 4) : g i j = g j i := by
    unfold g
    rw [leeCompletion_symm j i, add_comm]
  have hoff : g 0 1 ≤ 2*s ∧ g 0 2 ≤ 2*s ∧ g 0 3 ≤ 2*s ∧
      g 1 2 ≤ 2*s ∧ g 1 3 ≤ 2*s ∧ g 2 3 ≤ 2*s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hsum, hr₀, he₀, hg 0 1, hg 0 2, hg 0 3, hg 1 2, hg 1 3, hg 2 3]
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := hoff
  have hg' (i j : Fin 4) : g i j ≤ if i = j then 4 * s else 2 * s := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, hd]
      linarith only [he' i]
    · rw [ite_eq_right hij]
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim
        | exact h01
        | exact h02
        | exact h03
        | exact h12
        | exact h13
        | exact h23
        | exact (hsym 1 0).trans_le h01
        | exact (hsym 2 0).trans_le h02
        | exact (hsym 3 0).trans_le h03
        | exact (hsym 2 1).trans_le h12
        | exact (hsym 3 1).trans_le h13
        | exact (hsym 3 2).trans_le h23
  exact ⟨hs, hr', he', hg'⟩

set_option maxHeartbeats 2000000 in
/-- Quantitative stability of the four finite class averages. The stronger
class margin used by the physical transport bounds each ratio by one quarter. -/
theorem lee_simultaneous_mean_profile (a : Fin 4 → ℝ) (x : Fin 4 → Fin 4 → ℝ)
    (n D M : ℝ) (hn : 0 < n) (hD : 0 ≤ D)
    (ha : ∀ i, 0 < a i) (hlarge : ∀ i, 4 * D ≤ a i)
    (hmass : ∑ i, a i = n) (hx : ∀ i j, 0 ≤ x i j)
    (hrow : ∀ i, (∑ j, x i j) ≤ D)
    (hrec : ∀ i j, a i * x i j = a j * x j i)
    (hcomp : ∀ i j, a (leeCompletion i j) - M ≤
      x i (leeCompletion i j) + x j (leeCompletion i j)) :
    let s := 2 * D + 4 * M - n
    0 ≤ s ∧ (∀ i, |a i - n / 4| ≤ 70 * s) ∧
      (∀ i j, |x i j - D / 4| ≤ 260 * s) := by
  intro s
  obtain ⟨hs, hr, he, hg⟩ := lee_mean_deficit_bounds a x n D M hmass hrow hcomp
  have h8 : 8 * D ≤ n := by
    have h := hmass
    norm_num [Fin.sum_univ_succ] at h
    linarith only [h, hlarge 0, hlarge 1, hlarge 2, hlarge 3, hD]
  have hcount (i : Fin 4) : a i ≤ n := by
    rw [← hmass]
    exact single_le_sum (fun j _ => (ha j).le) (mem_univ i)
  have hxD (i j : Fin 4) : x i j ≤ D :=
    (single_le_sum (fun k _ => hx i k) (mem_univ j)).trans (hrow i)
  by_cases hsmall : s ≤ n / 48
  · obtain ⟨_, hzero, hcenter, _, _⟩ := lee_zero_average_profile a x n D M hn hD h8
      (fun i => (ha i).le) hmass hrow (fun i => hrec i 0) hcomp
    let p := D / n
    let y (i : Fin 4) := a i - n / 4
    let r (i : Fin 4) := D - ∑ j, x i j
    let g (i j : Fin 4) := x i (leeCompletion i j) + x j (leeCompletion i j) -
      (a (leeCompletion i j) - M)
    have hp : p * n = D := div_mul_cancel₀ _ hn.ne'
    have hp₀ : 0 ≤ p := div_nonneg hD hn.le
    have hp₈ : p ≤ 1 / 8 := (div_le_iff₀ hn).2 (by linarith only [h8])
    have ha₀ : n / 8 ≤ a 0 := by linarith only [(abs_le.mp hzero).1, hsmall]
    have hcol (i : Fin 4) : |x i 0 - D / 4| ≤ 5 * s := by
      have h := hcomp i i
      rw [show leeCompletion i i = 0 by simp [leeCompletion]] at h
      exact abs_le.mpr ⟨by linarith only [h, (abs_le.mp hcenter).1, hs],
        by linarith only [he i, (abs_le.mp hcenter).2]⟩
    have hrowzero (i : Fin 4) : |x 0 i - p * a i| ≤ 48 * s := by
      have hshift : |x i 0 - p * a 0| ≤ 6 * s := by
        have hmul := mul_le_mul (show p ≤ 1 / 8 from hp₈) hzero (abs_nonneg _) (by norm_num)
        have hpa : |D / 4 - p * a 0| ≤ 6 * s / 8 := by
          rw [show D / 4 - p * a 0 = -(p * y 0) by dsimp [y]; linarith only [hp],
            abs_neg, abs_mul, abs_of_nonneg hp₀]
          linarith only [hmul]
        linarith only [(abs_sub_le (x i 0) (D / 4) (p * a 0)).trans (add_le_add (hcol i) hpa), hs]
      have hratio : a i / a 0 ≤ 8 := (div_le_iff₀ (ha 0)).2 (by linarith only [hcount i, ha₀])
      have hid : x 0 i - p * a i = (a i / a 0) * (x i 0 - p * a 0) := by
        apply (mul_left_cancel₀ (ha 0).ne')
        have h := hrec 0 i
        have hcancel : a 0 * (a i / a 0) = a i := by
          rw [mul_comm, div_mul_cancel₀ _ (ha 0).ne']
        rw [← mul_assoc, hcancel]
        nlinarith only [h]
      rw [hid, abs_mul, abs_of_nonneg (div_nonneg (ha i).le (ha 0).le)]
      have h := mul_le_mul hratio hshift (abs_nonneg _) (by norm_num)
      linarith only [h]
    have hpair (i j : Fin 4) : |x j i - x i j| ≤ (|y i| + |y j|) / 4 := by
      let w := x i j / a j
      have hw₀ : 0 ≤ w := div_nonneg (hx i j) (ha j).le
      have hw : w ≤ 1 / 4 := (div_le_iff₀ (ha j)).2 (by linarith only [hxD i j, hlarge j])
      have hwi : w * a i = x j i := by
        calc
          _ = (a i * x i j) / a j := by dsimp [w]; ring
          _ = _ := by rw [hrec i j, mul_div_cancel_left₀ _ (ha j).ne']
      have hwj : w * a j = x i j := div_mul_cancel₀ _ (ha j).ne'
      have hh : w * (y i - y j) = x j i - x i j := by
        rw [show y i - y j = a i - a j by dsimp [y]; ring, mul_sub, hwi, hwj]
      rw [← hh, abs_mul, abs_of_nonneg hw₀]
      have hab : |y i - y j| ≤ |y i| + |y j| := by simpa using abs_sub_le (y i) 0 (y j)
      have h := mul_le_mul hw hab (abs_nonneg _) (by norm_num)
      linarith only [h]
    have hrg (i : Fin 4) : 0 ≤ r i ∧ r i ≤ 2 * s := ⟨sub_nonneg.mpr (hrow i), hr i⟩
    have hgg (i j : Fin 4) (hij : i ≠ j) : 0 ≤ g i j ∧ g i j ≤ 2 * s := by
      exact ⟨sub_nonneg.mpr (hcomp i j), by simpa only [ite_eq_right hij] using hg i j⟩
    have hlin (i j k : Fin 4) (hi : i ≠ 0) (hjk : j ≠ k)
        (h0i : leeCompletion 0 i = i) (hjki : leeCompletion j k = i)
        (hri : (∑ l, x i l) = x i 0 + x i i + x i j + x i k) :
        |(2 - p) * y i - (x j i - x i j) - (x k i - x i k)| ≤ 60 * s := by
      have hd : g 0 i = x 0 i + x i i - (a i - M) := by simp only [g, h0i]
      have hc : g j k = x j i + x k i - (a i - M) := by simp only [g, hjki]
      have hR : r i = D - (x i 0 + x i i + x i j + x i k) := by simp only [r, hri]
      have h0 := hgg 0 i hi.symm
      have hj := hgg j k hjk
      have hcol' := abs_le.mp (hcol i)
      have hrow' := abs_le.mp (hrowzero i)
      dsimp [y, s] at *
      exact abs_le.mpr ⟨by linarith only [hd, hc, hR, hp, hs, (hrg i).1, (hrg i).2,
        h0.1, h0.2, hj.1, hj.2, hcol'.1, hcol'.2, hrow'.1, hrow'.2],
        by linarith only [hd, hc, hR, hp, hs, (hrg i).1, (hrg i).2,
          h0.1, h0.2, hj.1, hj.2, hcol'.1, hcol'.2, hrow'.1, hrow'.2]⟩
    obtain ⟨i, _, hmax⟩ := exists_max_image (univ : Finset (Fin 4)) (fun i => |y i|) univ_nonempty
    let Y := |y i|
    have hY (j : Fin 4) : |y j| ≤ Y := hmax j (mem_univ _)
    have hdiff (j k : Fin 4) : |x k j - x j k| ≤ Y / 2 :=
      (hpair j k).trans (by linarith only [hY j, hY k])
    have hYbound : Y ≤ 70 * s := by
      have hbound (j k l : Fin 4)
          (heq : |(2 - p) * y j - (x k j - x j k) - (x l j - x j l)| ≤ 60 * s) :
          |(2 - p) * y j| ≤ Y + 60 * s := by
        obtain ⟨h₁, h₂⟩ := abs_le.mp heq
        obtain ⟨h₃, h₄⟩ := abs_le.mp (hdiff j k)
        obtain ⟨h₅, h₆⟩ := abs_le.mp (hdiff j l)
        exact abs_le.mpr ⟨by linarith only [h₁, h₃, h₅], by linarith only [h₂, h₄, h₆]⟩
      by_cases hi : i = 0
      · dsimp [Y, y]
        rw [hi]
        exact hzero.trans (by linarith only [hs])
      have hc : |(2 - p) * y i| ≤ Y + 60 * s := by
        fin_cases i
        · exact (hi rfl).elim
        · exact hbound 1 2 3 (hlin 1 2 3 (by decide) (by decide) (by decide) (by decide)
            (by norm_num [Fin.sum_univ_succ]; ring))
        · exact hbound 2 1 3 (hlin 2 1 3 (by decide) (by decide) (by decide) (by decide)
            (by norm_num [Fin.sum_univ_succ]; ring))
        · exact hbound 3 1 2 (hlin 3 1 2 (by decide) (by decide) (by decide) (by decide)
            (by norm_num [Fin.sum_univ_succ]; ring))
      rw [abs_mul, abs_of_nonneg (by linarith only [hp₈] : 0 ≤ 2 - p)] at hc
      change (2 - p) * Y ≤ Y + 60 * s at hc
      have hh := mul_le_mul_of_nonneg_right hp₈ (show 0 ≤ Y from abs_nonneg _)
      linarith only [hc, hh, hs]
    have hbal (i : Fin 4) : |y i| ≤ 70 * s := (hY i).trans hYbound
    have hrow0 (i : Fin 4) : |x 0 i - D / 4| ≤ 57 * s := by
      have h := mul_le_mul hp₈ (hbal i) (abs_nonneg _) (by norm_num)
      have hpw : |p * a i - D / 4| ≤ 70 * s / 8 := by
        rw [show p * a i - D / 4 = p * y i by dsimp [y]; linarith only [hp],
          abs_mul, abs_of_nonneg hp₀]
        linarith only [h]
      linarith only [(abs_sub_le _ (p * a i) _).trans (add_le_add (hrowzero i) hpw), hs]
    have hdiag (i : Fin 4) (hi : i ≠ 0) : |x i i - D / 4| ≤ 130 * s := by
      have h0i : leeCompletion 0 i = i := by simp [leeCompletion, Ne.symm hi]
      have h : g 0 i = x 0 i + x i i - (a i - M) := by simp only [g, h0i]
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hrow0 i)
      obtain ⟨h₃, h₄⟩ := abs_le.mp (hbal i)
      obtain ⟨hg₁, hg₂⟩ := hgg 0 i hi.symm
      dsimp [y, s] at *
      exact abs_le.mpr ⟨by linarith only [h, h₂, h₃, hg₁, hs],
        by linarith only [h, h₁, h₄, hg₂, hs]⟩
    have hposrow (i j k : Fin 4) (hi : i ≠ 0)
        (hri : (∑ l, x i l) = x i 0 + x i i + x i j + x i k) :
        |x i j + x i k - D / 2| ≤ 137 * s := by
      have hR : r i = D - (x i 0 + x i i + x i j + x i k) := by simp only [r, hri]
      obtain ⟨a₁, a₂⟩ := abs_le.mp (hcol i)
      obtain ⟨b₁, b₂⟩ := abs_le.mp (hdiag i hi)
      exact abs_le.mpr ⟨by linarith only [hR, (hrg i).2, a₂, b₂],
        by linarith only [hR, (hrg i).1, a₁, b₁, hs]⟩
    have h₁ := abs_le.mp (hposrow 1 2 3 (by decide) (by norm_num [Fin.sum_univ_succ]; ring))
    have h₂ := abs_le.mp (hposrow 2 1 3 (by decide) (by norm_num [Fin.sum_univ_succ]; ring))
    have h₃ := abs_le.mp (hposrow 3 1 2 (by decide) (by norm_num [Fin.sum_univ_succ]; ring))
    have hΔ (i j : Fin 4) : |x j i - x i j| ≤ 35 * s :=
      (hdiff i j).trans (by linarith only [hYbound])
    obtain ⟨h12l,h12u⟩ := abs_le.mp (hΔ 1 2)
    obtain ⟨h13l,h13u⟩ := abs_le.mp (hΔ 1 3)
    obtain ⟨h23l,h23u⟩ := abs_le.mp (hΔ 2 3)
    have hcross : |x 1 2 - D / 4| ≤ 260*s ∧ |x 2 1 - D / 4| ≤ 260*s ∧
        |x 1 3 - D / 4| ≤ 260*s ∧ |x 3 1 - D / 4| ≤ 260*s ∧
        |x 2 3 - D / 4| ≤ 260*s ∧ |x 3 2 - D / 4| ≤ 260*s := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact abs_le.mpr ⟨by linarith only [hs, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2,
          h12l, h12u, h13l, h13u, h23l, h23u], by linarith only [hs, h₁.1, h₁.2, h₂.1,
          h₂.2, h₃.1, h₃.2, h12l, h12u, h13l, h13u, h23l, h23u]⟩
    obtain ⟨h12,h21,h13,h31,h23,h32⟩ := hcross
    refine ⟨hs, hbal, ?_⟩
    intro i j
    by_cases hi : i = 0
    · subst i
      exact (hrow0 j).trans (by linarith only [hs])
    by_cases hj : j = 0
    · subst j
      exact (hcol i).trans (by linarith only [hs])
    by_cases hij : i = j
    · subst j
      exact (hdiag i hi).trans (by linarith only [hs])
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hi rfl).elim
      | exact (hj rfl).elim
      | exact (hij rfl).elim
      | exact h12
      | exact h21
      | exact h13
      | exact h31
      | exact h23
      | exact h32
  · have hbig : n ≤ 48 * s := by linarith only [lt_of_not_ge hsmall]
    refine ⟨hs, fun i => abs_le.mpr ⟨?_, ?_⟩, fun i j => abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [hbig, ha i, hn, hs]
    · linarith only [hbig, hcount i, hn, hs]
    · linarith only [hbig, h8, hx i j, hs]
    · linarith only [hbig, h8, hxD i j, hD, hs]

#print axioms lee_mean_deficit_bounds
#print axioms lee_simultaneous_mean_profile

end DLP.PaperC
