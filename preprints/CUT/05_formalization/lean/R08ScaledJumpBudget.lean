module

public import R08RelativeScale

@[expose] public section

namespace DLP.Round8

/-- A single jump bound for all centered steps at the quadratic scale.
Its two terms have orders (1/m_{m end}) and (B/k_{m end}). -/
theorem scaled_centered_jump_budget {m₀ B γ : ℝ} {n : ℕ}
    (horizon : 0 < m₀-n) (hB : 0 ≤ B) (hγ₀ : 0 ≤ γ) (hγ : γ < 1)
    (i : Fin n) :
    let m := m₀-(i.val : ℝ)
    let R := relativeScaleRatio m₀ i
    let Rmax := (1+1/(m₀-n))^2
    let c := 2*(1+γ)+2*(1+γ)^2/(1-γ)
    2*R*(1/m)*(1+γ)+R/relativeScale m₀ i*(3*B)+(R/m)*c ≤
      (Rmax/(m₀-n))*(2*(1+γ)+c)+(Rmax/relativeScale m₀ n)*(3*B) := by
  intro m R Rmax c
  have hden : 0 < 1-γ := by linarith
  have hm₀ : 0 < m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hkn : 0 < relativeScale m₀ n := by unfold relativeScale; positivity
  obtain ⟨hki,hkn_le,hR,hRmax,_,_⟩ := (relativeScale_schedule horizon).2 i
  change 1 ≤ R at hR
  change R ≤ Rmax at hRmax
  have hR₀ : 0 ≤ R := by linarith
  have hi' : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
  have hmle : m₀-n ≤ m := by dsimp only [m]; linarith
  have hm : 0 < m := horizon.trans_le hmle
  have hsize : R/m ≤ Rmax/(m₀-n) :=
    (div_le_div_of_nonneg_left hR₀ horizon hmle).trans (div_le_div_of_nonneg_right hRmax horizon.le)
  have hscale : R/relativeScale m₀ i ≤ Rmax/relativeScale m₀ n :=
    (div_le_div_of_nonneg_left hR₀ hkn hkn_le).trans (div_le_div_of_nonneg_right hRmax hkn.le)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  calc
    _ = (R/m)*(2*(1+γ)+c)+(R/relativeScale m₀ i)*(3*B) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hsize (by positivity))
      (mul_le_mul_of_nonneg_right hscale (by positivity))

end DLP.Round8

#print axioms DLP.Round8.scaled_centered_jump_budget
