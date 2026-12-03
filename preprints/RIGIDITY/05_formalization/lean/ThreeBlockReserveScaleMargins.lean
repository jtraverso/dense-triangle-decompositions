import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DLP.PaperC

/-- The probability and repair tolerances can be fixed before the
orders of any cells are chosen. The margin on eta * zeta controls
the common-neighbor error measured relative to the target cell. -/
theorem reserve_choose_group_margins (k : ℕ) (hk : 0 < k) {η γ ζ : ℝ}
    (hη : 0 < η) (hγ : 0 < γ) (hζ : 0 < ζ) :
    ∃ M : ℕ, k ≤ M ∧ ∃ ε : ℝ, 0 < ε ∧
      2 ≤ γ*η*M ∧ 16 ≤ γ^k*η*M ∧ 64 ≤ ζ*η*M ∧
      ε*(M : ℝ) ≤ 1 ∧ (k : ℝ)*ε ≤ 1/2 ∧
      4*ε ≤ 1/(2*(k : ℝ)*(256*(k : ℝ)*(M : ℝ)^3)) ∧
      17*ε ≤ ζ*η/2 := by
  let B := max (k : ℝ) (max (2/(γ*η)) (max (16/(γ^k*η)) (64/(ζ*η))))
  obtain ⟨M,hM⟩ := exists_nat_gt B
  have hkM : k ≤ M := by
    exact_mod_cast ((le_max_left _ _ : (k : ℝ) ≤ B).trans hM.le)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (hk.trans_le hkM)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h₁ : 2/(γ*η) ≤ (M : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hM.le)
  have h₂ : 16/(γ^k*η) ≤ (M : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM.le))
  have h₃ : 64/(ζ*η) ≤ (M : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM.le))
  let d : ℝ := 256*(k : ℝ)*(M : ℝ)^3
  have hd : 0 < d := by dsimp [d]; positivity
  let ε : ℝ := min (1/M) (min (1/(2*(k : ℝ))) (min (1/(8*(k : ℝ)*d)) (ζ*η/34)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε₁ : ε ≤ 1/M := min_le_left _ _
  have hε₂ : ε ≤ 1/(2*(k : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε ≤ 1/(8*(k : ℝ)*d) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₄ : ε ≤ ζ*η/34 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨M,hkM,ε,hε,?_,?_,?_,?_,?_,?_,by linarith only [hε₄]⟩
  · simpa only [mul_comm (γ*η)] using (div_le_iff₀ (mul_pos hγ hη)).mp h₁
  · simpa only [mul_comm (γ^k*η)] using (div_le_iff₀ (by positivity : 0 < γ^k*η)).mp h₂
  · simpa only [mul_comm (ζ*η)] using (div_le_iff₀ (mul_pos hζ hη)).mp h₃
  · exact (le_div_iff₀ hMpos).mp hε₁
  · have h := (le_div_iff₀ (by positivity : 0 < 2*(k : ℝ))).mp hε₂
    nlinarith only [h]
  · change 4*ε ≤ 1/(2*(k : ℝ)*d)
    apply (le_div_iff₀ (by positivity)).2
    have h := (le_div_iff₀ (by positivity : 0 < 8*(k : ℝ)*d)).mp hε₃
    nlinarith only [h]

#print axioms reserve_choose_group_margins

end DLP.PaperC
