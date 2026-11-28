module

public import R08GreedyRunDrift

@[expose] public section

namespace DLP.Round8

noncomputable def relativeScale (m₀ : ℝ) (i : ℕ) : ℝ := ((m₀-i)/m₀)^2

noncomputable def relativeScaleRatio (m₀ : ℝ) (i : ℕ) : ℝ := ((m₀-i)/(m₀-i-1))^2

/-- Exact quadratic time scale of R8. The minimum scale and maximum
increment multiplier are expressed in terms of the terminal mass. -/
theorem relativeScale_schedule {m₀ : ℝ} {n : ℕ} (h : 0 < m₀-n) :
    relativeScale m₀ 0 = 1 ∧
    ∀ i : Fin n, let m := m₀-(i.val : ℝ)
      0 < relativeScale m₀ i ∧
      relativeScale m₀ n ≤ relativeScale m₀ i ∧
      1 ≤ relativeScaleRatio m₀ i ∧
      relativeScaleRatio m₀ i ≤ (1+1/(m₀-n))^2 ∧
      relativeScaleRatio m₀ i*(1-1/m)^2 = 1 ∧
      relativeScale m₀ (i+1) = relativeScale m₀ i/relativeScaleRatio m₀ i := by
  have hm₀ : 0 < m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨by simp [relativeScale,hm₀.ne'],?_⟩
  intro i m
  have hi' : (i.val : ℝ)+1 ≤ n := by
    exact_mod_cast (show i.val+1 ≤ n by omega)
  have hm : 1 < m := by dsimp only [m]; linarith
  have hm₁ : 0 < m-1 := by linarith
  have hm₂ : 0 < m := by linarith
  have hq : m/(m-1) = 1+1/(m-1) := by
    field_simp [hm₁.ne']
    ring
  have hr : 0 < m/(m-1) := div_pos hm₂ hm₁
  have hr₀ : 1 ≤ m/(m-1) := by rw [hq]; linarith [one_div_nonneg.mpr hm₁.le]
  have hr₁ : m/(m-1) ≤ 1+1/(m₀-n) := by
    rw [hq]
    exact add_le_add le_rfl (one_div_le_one_div_of_le h (by dsimp only [m]; linarith))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change 0 < (m/m₀)^2
    positivity
  · change ((m₀-n)/m₀)^2 ≤ (m/m₀)^2
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
      (div_le_div_of_nonneg_right (by dsimp only [m]; linarith) hm₀.le)
  · change 1 ≤ (m/(m-1))^2
    simpa using (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hr.le).mpr hr₀
  · exact (sq_le_sq₀ hr.le (hr.le.trans hr₁)).mpr hr₁
  · change (m/(m-1))^2*(1-1/m)^2 = 1
    field_simp [hm₁.ne',hm₂.ne']
  · unfold relativeScale relativeScaleRatio
    rw [Nat.cast_add,Nat.cast_one,← sub_sub]
    change ((m-1)/m₀)^2 = (m/m₀)^2/(m/(m-1))^2
    field_simp [hm₀.ne',hm₁.ne',hm₂.ne']

end DLP.Round8

#print axioms DLP.Round8.relativeScale_schedule
