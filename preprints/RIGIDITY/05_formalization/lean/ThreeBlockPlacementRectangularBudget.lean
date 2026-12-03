import ThreeBlockPlacementRectangularSparse
import ThreeBlockPlacementEstimates

namespace DLP.PaperC

/-- The rectangular sparse switch needs relative hole bounds and a
bound on their sum at the smaller scale. Its margin is uniform in the
ratio between the two sides. -/
theorem reserve_sparse_rectangle_budget {p m N m₀ W hx hy q R B C Q U α δ : ℝ}
    (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (hN : m ≤ N)
    (hW : 0 ≤ W) (hq : 0 ≤ q) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hU : 0 ≤ U)
    (hB : 1 ≤ B) (hR : B*(W+1) ≤ R) (hMass : R*m ≤ p)
    (hDensity : p/(m*N) ≤ δ) (hX : hx/N ≤ α) (hY : hy/m ≤ α)
    (hHoles : hx+hy ≤ U+Q*m) (hOld : U ≤ C*R) :
    hx/N+hy/m+W*(hx+hy)/p+(2*q+2)*(p/(m*N)+W/m+W/N+W^2/p)+1/m+1/N+2*W/p ≤
      2*α+(2*q+2)*δ+Q/B+(W*C+(2*q+2)*(2*W+W^2)+2+2*W)/m₀ := by
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hR₁ : 1 ≤ R := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ W+1 by linarith only [hW]) hB'.le
    rw [mul_one] at h
    exact hB.trans (h.trans hR)
  have hR' : 0 < R := zero_lt_one.trans_le hR₁
  have hm' : 0 < m := hm₀.trans_le hm
  have hmp : m ≤ R*m := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR₁ hm'.le
  have hp : m₀ ≤ p := hm.trans (hmp.trans hMass)
  have hWidth := scale_sparse_label_error (R := R) (V := Q*m)
    hW hR' hm₀ hm hU hQ hHoles hMass (le_refl _)
  have hFirst : W*U/(R*m₀) ≤ W*C/m₀ := by
    calc
      _ ≤ W*(C*R)/(R*m₀) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hOld hW) (mul_nonneg hR'.le hm₀.le)
      _ = _ := by field_simp [hR'.ne',hm₀.ne']
  have hSecond : W*Q/R ≤ Q/B := by
    apply (div_le_iff₀ hR').2
    calc
      _ ≤ Q*(W+1) := by linarith only [hQ]
      _ = (Q/B)*(B*(W+1)) := by rw [← mul_assoc,div_mul_cancel₀ _ hB'.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hR (div_nonneg hQ hB'.le)
  have hWidth' := hWidth.trans (add_le_add hFirst hSecond)
  have hTerms : p/(m*N)+W/m+W/N+W^2/p ≤ δ+W/m₀+W/m₀+W^2/m₀ := by
    linarith only [hDensity,div_le_div_of_nonneg_left hW hm₀ hm,
      div_le_div_of_nonneg_left hW hm₀ (hm.trans hN),
      div_le_div_of_nonneg_left (sq_nonneg W) hm₀ hp]
  have hCount := mul_le_mul_of_nonneg_left hTerms (show 0 ≤ 2*q+2 by positivity)
  have hSizes := add_le_add
    (add_le_add (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hm₀ hm)
      (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hm₀ (hm.trans hN)))
    (div_le_div_of_nonneg_left (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hW) hm₀ hp)
  ring_nf at hX hY hCount hWidth' hSizes ⊢
  linarith only [hX,hY,hCount,hWidth',hSizes]

/-- Fixed parameters making the sparse-switch margin strictly less
than one. The cutoff multiplier depends only on the scale coefficient
of the larger hole term. -/
theorem reserve_choose_sparse_rectangle_budget {W q C Q : ℝ}
    (hW : 0 ≤ W) (hq : 0 ≤ q) (hC : 0 ≤ C) (hQ : 0 ≤ Q) :
    ∃ B ≥ 1, ∃ α₀ δ₀ m₀ : ℝ, 0 < α₀ ∧ 0 < δ₀ ∧ 0 < m₀ ∧
      ∀ (α δ m : ℝ), α ≤ α₀ → δ ≤ δ₀ → m₀ ≤ m →
        2*α+(2*q+2)*δ+Q/B+(W*C+(2*q+2)*(2*W+W^2)+2+2*W)/m < 1 := by
  let T := W*C+(2*q+2)*(2*W+W^2)+2+2*W
  let B := 8*(Q+1)
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hQ]
  have hT : 0 < T := by dsimp [T]; positivity
  have hScale : 0 < q+1 := by positivity
  refine ⟨B,hB,1/16,1/(16*(q+1)),1+8*T,by norm_num,by positivity,by positivity,?_⟩
  intro α δ m hAlpha hDelta hm
  have hM : 0 < m := (by positivity : 0 < 1+8*T).trans_le hm
  have hPart₁ : (2*q+2)*δ ≤ 1/8 := by
    calc
      _ ≤ (2*q+2)*(1/(16*(q+1))) := mul_le_mul_of_nonneg_left hDelta (by positivity)
      _ = _ := by field_simp [hScale.ne']; ring
  have hPart₂ : Q/B ≤ 1/8 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hB)).2
    dsimp [B]
    linarith
  have hPart₃ : T/m ≤ 1/8 := (div_le_iff₀ hM).2 (by linarith only [hm])
  change 2*α+(2*q+2)*δ+Q/B+T/m < 1
  linarith only [hAlpha,hPart₁,hPart₂,hPart₃]

#print axioms reserve_sparse_rectangle_budget
#print axioms reserve_choose_sparse_rectangle_budget

end DLP.PaperC
