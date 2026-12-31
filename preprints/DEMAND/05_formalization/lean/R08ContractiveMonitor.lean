module

public import R08Gronwall

@[expose] public section

namespace DLP.Round8
open Finset

/-- A contractive recurrence driven by martingale increments preserves
the controlled size of the partial sums. Subtracting the martingale
value leaves a convex combination at each step, which gives a factor
two and no logarithmic loss on the martingale term. -/
theorem contractive_monitor_error (y M err ρ : ℕ → ℝ) {lam : ℝ} (n : ℕ)
    (hlam : 0 ≤ lam) (hy₀ : y 0 = 0) (hM₀ : M 0 = 0)
    (hρ : ∀ i < n, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (hM : ∀ i ≤ n, |M i| ≤ lam)
    (hstep : ∀ i < n, y (i+1) = ρ i*y i+M (i+1)-M i+err i) :
    ∀ j ≤ n, |y j| ≤ 2*lam+∑ i ∈ range j, |err i| := by
  have haux (j : ℕ) (hj : j ≤ n) :
      |y j-M j| ≤ lam+∑ i ∈ range j, |err i| := by
    induction j with
    | zero => simp [hy₀,hM₀,hlam]
    | succ j ih =>
      have hj' : j < n := by omega
      obtain ⟨hρ₀,hρ₁⟩ := hρ j hj'
      have hρ' : 0 ≤ 1-ρ j := sub_nonneg.mpr hρ₁
      have hnon : 0 ≤ ∑ i ∈ range j, |err i| := sum_nonneg (fun _ _ => abs_nonneg _)
      rw [hstep j hj',sum_range_succ]
      have ht : ρ j*y j+M (j+1)-M j+err j-M (j+1) =
          (ρ j*(y j-M j)+(1-ρ j)*(-M j))+err j := by ring
      rw [ht]
      calc
        _ ≤ (|ρ j*(y j-M j)|+|(1-ρ j)*(-M j)|)+|err j| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (ρ j*(lam+∑ i ∈ range j, |err i|)+(1-ρ j)*lam)+|err j| := by
          simp only [abs_mul,abs_neg,abs_of_nonneg hρ₀,abs_of_nonneg hρ']
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih hj'.le) hρ₀)
            (mul_le_mul_of_nonneg_left (hM j hj'.le) hρ')) le_rfl
        _ ≤ _ := by nlinarith only [mul_nonneg hρ' hnon]
  intro j hj
  have h := abs_add_le (y j-M j) (M j)
  rw [sub_add_cancel] at h
  linarith [haux j hj,hM j hj]

end DLP.Round8

#print axioms DLP.Round8.contractive_monitor_error
