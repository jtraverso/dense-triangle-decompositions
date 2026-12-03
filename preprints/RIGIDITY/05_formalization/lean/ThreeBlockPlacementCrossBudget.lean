import ThreeBlockPlacementScaleBudget

namespace DLP.PaperC

noncomputable def placementTwoCurrentBudget (m W F q B ε : ℝ) : ℝ :=
  (4*(1+q*B)+2*(4*q+2))*ε +
    (1+W+4*(F+q*B*(F+W+1)+q*W)+4*W*(1+2*q)+2*(4*q+2)*(2*W+W^2))/m

/-- The high two-current switch only checks the pairs involving
the moving vertex in the later cell. The cutoff absorbs the
width-times-hole term even when the later cell is arbitrarily large. -/
theorem placement_two_current_relative_bound {p m a b m₀ M W E F q B ε : ℝ}
    (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (ha : m₀ ≤ a) (hb : m₀ ≤ b)
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hF : 0 ≤ F) (hq : 0 ≤ q) (hB : 1 ≤ B)
    (hEarlier : E ≤ ε*m₀) (hLater : M ≤ ε*m)
    (hCountA : p ≤ a*M) (hCountB : p ≤ b*M)
    (hp : (B*(E+F+W+1))*m₀ ≤ p) :
    let R := B*(E+F+W+1)
    let H := E+F+q*(R+W)
    placementRelativeCost p m a b W H q ≤ placementTwoCurrentBudget m₀ W F q B ε := by
  let R := B*(E+F+W+1)
  let H := E+F+q*(R+W)
  let D := F+q*B*(F+W+1)+q*W
  have hR : E+F+W+1 ≤ R := by
    have h := mul_le_mul_of_nonneg_right hB (show 0 ≤ E+F+W+1 by positivity)
    simpa only [one_mul,R] using h
  have hR₁ : 1 ≤ R := by linarith only [hR,hE,hF,hW]
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hHR : H+1 ≤ (1+2*q)*R := by
    have h := mul_le_mul_of_nonneg_left (show W ≤ R by linarith only [hR,hE,hF]) hq
    dsimp [H]
    linarith only [h,hR,hW]
  have hPrev : H ≤ ((1+q*B)*ε+D/m₀)*m₀ := by
    have h := mul_le_mul_of_nonneg_left hEarlier (show 0 ≤ 1+q*B by positivity)
    have hd : D/m₀*m₀ = D := div_mul_cancel₀ _ hm₀.ne'
    rw [add_mul, hd]
    dsimp only [H,R,D]
    nlinarith only [h]
  have hLarge : (m₀/(1+2*q))*(H+1) ≤ p := by
    have hCoef : 0 < 1+2*q := by positivity
    calc
      _ ≤ (m₀/(1+2*q))*((1+2*q)*R) := mul_le_mul_of_nonneg_left hHR (by positivity)
      _ = R*m₀ := by rw [← mul_assoc,div_mul_cancel₀ _ hCoef.ne',mul_comm]
      _ ≤ _ := hp
  have hPos : 0 < R*m₀ := mul_pos (zero_lt_one.trans_le hR₁) hm₀
  have hDensityA : p/(m*a) ≤ ε := by
    apply (div_le_iff₀ (mul_pos (hm₀.trans_le hm) (hm₀.trans_le ha))).2
    exact hCountA.trans (by nlinarith only [mul_le_mul_of_nonneg_left hLater (hm₀.trans_le ha).le])
  have hDensityB : p/(m*b) ≤ ε := by
    apply (div_le_iff₀ (mul_pos (hm₀.trans_le hm) (hm₀.trans_le hb))).2
    exact hCountB.trans (by nlinarith only [mul_le_mul_of_nonneg_left hLater (hm₀.trans_le hb).le])
  have hBound := placement_relative_cost_bound hm₀ hm ha hb hW hH
    (show (0 : ℝ) ≤ 0 by rfl) hq (show 0 < m₀/(1+2*q) by positivity)
    hPos hp hLarge hPrev hDensityA hDensityB
  simp only [add_zero,zero_div,mul_zero] at hBound
  have hDenom : m₀ ≤ R*m₀ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR₁ hm₀.le
  have hFirst := div_le_div_of_nonneg_left hW hm₀ hDenom
  have hLast := div_le_div_of_nonneg_left (sq_nonneg W) hm₀ hDenom
  have hScaled : W/(m₀/(1+2*q)) = W*(1+2*q)/m₀ := by rw [div_div_eq_mul_div]
  rw [hScaled] at hBound
  have hStep := mul_le_mul_of_nonneg_left hLast (show 0 ≤ 4*q+2 by positivity)
  change placementRelativeCost p m a b W H q ≤
    (4*(1+q*B)+2*(4*q+2))*ε +
      (1+W+4*(F+q*B*(F+W+1)+q*W)+4*W*(1+2*q)+2*(4*q+2)*(2*W+W^2))/m₀
  dsimp only [D] at hBound
  ring_nf at hBound hFirst hStep ⊢
  linarith only [hBound,hFirst,hStep]

/-- Choose the separation and the minimum cell order uniformly for
the high two-current phase, after fixing the cutoff multiplier. -/
theorem placement_choose_two_current_budget {W F q B : ℝ}
    (hW : 0 ≤ W) (hF : 0 ≤ F) (hq : 0 ≤ q) (hB : 0 ≤ B) :
    ∃ (m₀ ε₀ : ℝ), 0 < m₀ ∧ 0 < ε₀ ∧ ∀ m ε : ℝ,
      m₀ ≤ m → ε ≤ ε₀ → placementTwoCurrentBudget m W F q B ε < 1 := by
  let e := 4*(1+q*B)+2*(4*q+2)
  let d := 1+W+4*(F+q*B*(F+W+1)+q*W)+4*W*(1+2*q)+2*(4*q+2)*(2*W+W^2)
  have he : 0 < e := by dsimp [e]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨1+4*d,1/(4*e),by positivity,by positivity,?_⟩
  intro m ε hm hε
  have hm' : 0 < m := (by positivity : 0 < 1+4*d).trans_le hm
  have hOne : e*ε ≤ 1/4 := by
    calc
      _ ≤ e*(1/(4*e)) := mul_le_mul_of_nonneg_left hε he.le
      _ = _ := by field_simp [he.ne']
  have hTwo : d/m ≤ 1/4 := (div_le_iff₀ hm').2 (by linarith only [hm])
  change e*ε+d/m < 1
  linarith only [hOne,hTwo]

#print axioms placement_two_current_relative_bound
#print axioms placement_choose_two_current_budget

end DLP.PaperC
