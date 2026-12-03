import ThreeBlockPlacementCrossHoles

namespace DLP.PaperC

/-- Prepare the integer hole caps on a pair of cells in the same
group. The internal low types add the common term q τ m, with m
the minimum cell order of the group. The sum of the caps fits the
rectangular switch budget with Q = 2q. -/
theorem placement_current_pair_hole_caps {W F q B α : ℝ}
    (hW : 0 ≤ W) (hF : 0 ≤ F) (hq : 0 ≤ q) (hB : 1 ≤ B) (hα : 0 < α) :
    ∃ ε₀ > 0, ∃ τ₀ > 0, ∃ m₀ > 0, ∀ {X Y : Type*}
      (left : X → ℕ) (right : Y → ℕ) (E ε τ m x y : ℝ),
      0 ≤ E → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ τ → τ ≤ τ₀ → m₀ ≤ m → m ≤ x → m ≤ y →
      E ≤ ε*m →
      let R := B*(E+F+W+1)
      let H := E+F
      let U := 2*(H+q*(R+W))
      (∀ u, (left u : ℝ) ≤ H+q*(R+τ*m+W)) →
      (∀ v, (right v : ℝ) ≤ H+q*(R+τ*m+W)) →
      ∃ hx hy : ℕ, (∀ u, left u ≤ hx) ∧ (∀ v, right v ≤ hy) ∧
        (hx : ℝ)/y ≤ α ∧ (hy : ℝ)/x ≤ α ∧
        (hx : ℝ)+hy ≤ U+(2*q)*x ∧ U ≤ (2+4*q)*R := by
  let D := F+q*B*(F+W+1)+q*W
  let ε₀ := α/(3*(1+q*B))
  let τ₀ := min 1 (α/(3*(q+1)))
  let m₀ := 1+3*D/α
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCoef : 0 < 1+q*B := by positivity
  have hq' : 0 < q+1 := by positivity
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hτ₀ : 0 < τ₀ := lt_min zero_lt_one (by positivity)
  have hm₀ : 0 < m₀ := by dsimp [m₀]; positivity
  refine ⟨ε₀,hε₀,τ₀,hτ₀,m₀,hm₀,?_⟩
  intro X Y left right E ε τ m x y hE hε hε' hτ hτ' hm hx hy hEarlier R H U hLeft hRight
  have hm' := hm₀.trans_le hm
  have hx' := hm'.trans_le hx
  have hy' := hm'.trans_le hy
  have hR : H+W+1 ≤ R := by
    simpa only [H,R,one_mul] using
      mul_le_mul_of_nonneg_right hB (show 0 ≤ E+F+W+1 by positivity)
  have hεCap : (1+q*B)*ε ≤ α/3 := by
    calc
      _ ≤ (1+q*B)*ε₀ := mul_le_mul_of_nonneg_left hε' hCoef.le
      _ = _ := by dsimp [ε₀]; field_simp [hCoef.ne']
  have hτCap : q*τ ≤ α/3 := by
    have ht := hτ'.trans (min_le_right _ _)
    have h := (le_div_iff₀ (show 0 < (3 : ℝ)*(q+1) by positivity)).1 ht
    linarith only [h,hτ]
  have hD' : D ≤ α/3*m := by
    have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ α/3 by positivity)
    have he : α/3*m₀ = α/3+D := by dsimp [m₀]; field_simp [hα.ne'] <;> ring
    rw [he] at h
    linarith only [h,hα]
  let L := H+q*(R+τ*m+W)
  have hL : 0 ≤ L := by dsimp [L,H,R]; positivity
  have hBudget : L ≤ α*m := by
    have he := mul_le_mul_of_nonneg_left hEarlier hCoef.le
    have he' := mul_le_mul_of_nonneg_right hεCap hm'.le
    have ht' := mul_le_mul_of_nonneg_right hτCap hm'.le
    dsimp [L,H,R,D] at hD' ⊢
    nlinarith only [he,he',ht',hD']
  let cap := ⌊L⌋₊
  have hc : (cap : ℝ) ≤ L := Nat.floor_le hL
  refine ⟨cap,cap,fun u => Nat.le_floor (hLeft u),fun v => Nat.le_floor (hRight v),
    (div_le_iff₀ hy').2 (hc.trans (hBudget.trans (mul_le_mul_of_nonneg_left hy hα.le))),
    (div_le_iff₀ hx').2 (hc.trans (hBudget.trans (mul_le_mul_of_nonneg_left hx hα.le))),?_,?_⟩
  · have htm : τ*m ≤ x := ((mul_le_mul_of_nonneg_right (hτ'.trans (min_le_left _ _)) hm'.le).trans
      (by simpa only [one_mul] using hx))
    have htq := mul_le_mul_of_nonneg_left htm hq
    dsimp [L,U] at hc ⊢
    nlinarith only [hc,htq]
  · have hH : H ≤ R := by linarith only [hR,hW]
    have hW' : W ≤ R := by dsimp [H] at hR; linarith only [hR,hE,hF]
    have h := mul_le_mul_of_nonneg_left hW' hq
    dsimp [U]
    nlinarith only [hH,h]

#print axioms placement_current_pair_hole_caps

end DLP.PaperC
