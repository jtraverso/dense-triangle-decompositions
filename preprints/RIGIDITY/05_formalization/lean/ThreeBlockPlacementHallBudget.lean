import ThreeBlockPlacementEstimates
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace DLP.PaperC

/-- The lower cutoff on a high one-current type supplies an integer
Hall cap for the later pair. The cap includes the contribution of
the whole current type. -/
theorem placement_high_star_integer_cap {H q W ε R P : ℝ}
    (hH : 0 ≤ H) (hq : 1 ≤ q) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hSmall : 2*q*ε ≤ 1/8)
    (hCut : 4*(4*q+3)*(H+W+1) ≤ R) (hR : R ≤ P) :
    let D := H + q*ε*(R+P) + 2*q*W
    let d := ⌊D⌋₊
    (∀ used : ℕ, (used : ℝ) ≤ D → used ≤ d) ∧
      ∀ size : ℕ, P-W ≤ (size : ℝ) → 2*d ≤ size := by
  have hR' : 0 < R := lt_of_lt_of_le (by positivity) hCut
  have hP : 0 < P := hR'.trans_le hR
  have hOld : 2*H+(4*q+1)*W ≤ P/4 := by
    have h := hCut.trans hR
    have h₁ := mul_nonneg (show 0 ≤ 4*q+1 by linarith) hH
    have h₂ := mul_nonneg (show 0 ≤ 4*q+3 by linarith) (show 0 ≤ (1 : ℝ) by norm_num)
    nlinarith only [h,h₁,h₂,hW]
  have hHall := scale_high_star_hall hP (by positivity) hSmall hR hOld
  let D := H+q*ε*(R+P)+2*q*W
  have hNonneg : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨fun _ h => Nat.le_floor h,?_⟩
  intro size hSize
  have hd : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le hNonneg
  have he : (2 : ℝ)*(⌊D⌋₊ : ℝ) ≤ size := by
    dsimp [D] at hd
    linarith only [hd,hHall,hSize]
  exact_mod_cast he

#print axioms placement_high_star_integer_cap

end DLP.PaperC
