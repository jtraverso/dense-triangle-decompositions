import ThreeBlockPlacementCrossBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DLP.PaperC

open Finset

/-- The directed degree contributions on a current–later pair use
one shared total count. In particular the later endpoint divides this
count by the order of the later cell. -/
theorem placement_cross_holes_of_counts {A : Type*} (types : Finset A)
    (mass degree : A → ℝ) {s m M W q H h : ℝ}
    (hs : 0 < s) (hW : 0 ≤ W) (hq : (types.card : ℝ) ≤ q)
    (hMass : ∑ l ∈ types, mass l ≤ m*M)
    (hDegree : ∀ l ∈ types, degree l ≤ mass l/s+W)
    (hOld : h ≤ H+∑ l ∈ types, degree l) :
    h ≤ H+m*M/s+q*W := by
  calc
    h ≤ H+∑ l ∈ types, degree l := hOld
    _ ≤ H+∑ l ∈ types, (mass l/s+W) :=
      add_le_add_right (sum_le_sum hDegree) _
    _ = H+(∑ l ∈ types, mass l)/s+types.card*W := by
      rw [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (add_le_add_right (div_le_div_of_nonneg_right hMass hs.le) _)
      (mul_le_mul_of_nonneg_right hq hW)

/-- Convert the two directed hole bounds into integer caps for the
rectangular labeling theorem, with constants chosen before the two
orders are supplied. -/
theorem placement_current_later_hole_caps {W F q B α : ℝ}
    (hW : 0 ≤ W) (hF : 0 ≤ F) (hq : 0 ≤ q) (hB : 1 ≤ B) (hα : 0 < α) :
    ∃ ε₀ > 0, ∃ m₀ > 0, ∀ {X Y : Type*} (left : X → ℕ) (right : Y → ℕ)
      (E ε m N M K : ℝ),
      0 ≤ E → 0 ≤ M → 0 ≤ ε → ε ≤ ε₀ → m₀ ≤ m → m ≤ N →
      E ≤ ε*m → M ≤ ε*N → M ≤ K*m →
      let R := B*(E+F+W+1)
      let H := E+F+q*(R+W)
      (∀ u, (left u : ℝ) ≤ H+M+q*W) →
      (∀ v, (right v : ℝ) ≤ H+m*M/N+q*W) →
      ∃ hx hy : ℕ, (∀ u, left u ≤ hx) ∧ (∀ v, right v ≤ hy) ∧
        (hx : ℝ)/N ≤ α ∧ (hy : ℝ)/m ≤ α ∧
        (hx : ℝ)+hy ≤ 2*H+2*q*W+(2*K)*m ∧
        2*H+2*q*W ≤ (2+6*q)*R := by
  let D := F+q*B*(F+W+1)+2*q*W
  let ε₀ := α/(2*(2+q*B))
  let m₀ := 1+2*D/α
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCoef : 0 < 2+q*B := by positivity
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hm₀ : 0 < m₀ := by dsimp [m₀]; positivity
  refine ⟨ε₀,hε₀,m₀,hm₀,?_⟩
  intro X Y left right E ε m N M K hE hM hε hε' hm hmN hEarly hLater hK
  dsimp only
  let R := B*(E+F+W+1)
  let H := E+F+q*(R+W)
  change (∀ u, (left u : ℝ) ≤ H+M+q*W) → (∀ v, (right v : ℝ) ≤ H+m*M/N+q*W) → _
  intro hLeft hRight
  have hm' : 0 < m := hm₀.trans_le hm
  have hN : 0 < N := hm'.trans_le hmN
  have hR : E+F+W+1 ≤ R := by
    simpa only [one_mul,R] using
      mul_le_mul_of_nonneg_right hB (show 0 ≤ E+F+W+1 by positivity)
  have hH : 0 ≤ H := by dsimp [H,R]; positivity
  have hRate : (2+q*B)*ε ≤ α/2 := by
    calc
      _ ≤ (2+q*B)*ε₀ := mul_le_mul_of_nonneg_left hε' hCoef.le
      _ = _ := by dsimp [ε₀]; field_simp [hCoef.ne']
  have hD' : D ≤ (α/2)*m := by
    have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ α/2 by positivity)
    have hEq : α/2*m₀ = α/2+D := by dsimp [m₀]; field_simp [hα.ne']
    rw [hEq] at h
    linarith only [h,hα]
  have hPrev : H+q*W ≤ ((1+q*B)*ε)*m+D := by
    have h := mul_le_mul_of_nonneg_left hEarly (show 0 ≤ 1+q*B by positivity)
    dsimp [H,R,D]
    nlinarith only [h]
  have hBudget : H+q*W+ε*m ≤ α*m := by
    have h := mul_le_mul_of_nonneg_right hRate hm'.le
    nlinarith only [h,hPrev,hD']
  have hAtX : H+M+q*W ≤ α*N := by
    have h := mul_le_mul_of_nonneg_left hmN (sub_nonneg.mpr
      (show ε ≤ α by nlinarith only [mul_nonneg hq hBp.le,mul_nonneg (mul_nonneg hq hBp.le) hε,hRate,hα]))
    nlinarith only [h,hLater,hBudget]
  have hAtY : H+m*M/N+q*W ≤ α*m := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hN).2 hLater) hm'.le
    rw [← mul_div_assoc] at h
    linarith only [h,hBudget]
  have hRatio : m*M/N ≤ M := (div_le_iff₀ hN).2
    (by simpa only [mul_comm M N] using mul_le_mul_of_nonneg_right hmN hM)
  let hx := ⌊H+M+q*W⌋₊
  let hy := ⌊H+m*M/N+q*W⌋₊
  have hx' : (hx : ℝ) ≤ H+M+q*W := Nat.floor_le (by positivity)
  have hy' : (hy : ℝ) ≤ H+m*M/N+q*W := Nat.floor_le (by positivity)
  refine ⟨hx,hy,fun u => Nat.le_floor (hLeft u),fun v => Nat.le_floor (hRight v),
    (div_le_iff₀ hN).2 (hx'.trans hAtX),(div_le_iff₀ hm').2 (hy'.trans hAtY),?_,?_⟩
  · linarith only [hx',hy',hRatio,hK,show (2*K)*m = 2*(K*m) by ring]
  · have hRW : W ≤ R := by linarith only [hR,hE,hF]
    have hRF : E+F ≤ R := by linarith only [hR,hW]
    have hqW := mul_le_mul_of_nonneg_left hRW hq
    change 2*(E+F+q*(R+W))+2*q*W ≤ (2+6*q)*R
    nlinarith only [hRF,hqW]

#print axioms placement_cross_holes_of_counts
#print axioms placement_current_later_hole_caps

end DLP.PaperC
