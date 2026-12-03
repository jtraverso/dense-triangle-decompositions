import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DLP.PaperC

/-- Uniform rounding of the common-neighbor lower bound leaves five
excluded vertices and a linear number of clone choices. -/
theorem reserve_choose_clone_scale {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ,
      0 < m ∧ η*γ^4/8*(n : ℝ) ≤ m ∧ (m : ℝ)+5 ≤ η*γ^4/2*(n : ℝ) := by
  let a := η*γ^4/2
  have ha : 0 < a := div_pos (mul_pos hη (pow_pos hγ _)) (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (12/a)
  refine ⟨N,?_⟩
  intro n hn
  have hn' : 12/a ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
  have hSize : 12 ≤ a*(n : ℝ) := by
    simpa only [mul_comm a] using (div_le_iff₀ ha).mp hn'
  let q := a*(n : ℝ)/2
  have hq : 0 ≤ q := by
    dsimp [q]
    linarith only [hSize]
  let m := ⌊q⌋₊
  have hlo : q < (m : ℝ)+1 := Nat.lt_floor_add_one q
  have hhi : (m : ℝ) ≤ q := Nat.floor_le hq
  have hmR : (0 : ℝ) < m := by dsimp [q] at hlo; linarith only [hSize,hlo]
  have hm : 0 < m := by exact_mod_cast hmR
  refine ⟨m,hm,?_,?_⟩
  · have he : η*γ^4/8 = a/4 := by dsimp [a]; ring
    rw [he]
    dsimp [q] at hlo
    nlinarith only [hSize,hlo]
  · change (m : ℝ)+5 ≤ a*(n : ℝ)
    dsimp [q] at hhi
    linarith only [hSize,hhi]

#print axioms reserve_choose_clone_scale

end DLP.PaperC
