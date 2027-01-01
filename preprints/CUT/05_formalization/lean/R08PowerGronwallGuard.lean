module

public import R08PowerCountingHorizon

@[expose] public section

namespace DLP.Round8
open Filter
open scoped Topology

noncomputable section

/-- The exponent window absorbs the Gronwall amplification at the
stopping horizon, with zero initial load error. -/
theorem eventually_power_gronwall_guard {a δ β χ B : ℝ}
    (ha : 0 < a) (ha₁ : a < 1/12) (hδ : 0 < δ) (hβ : 0 < β)
    (hχ : χ < 1/2-(5+δ)*a-β) (hB : 0 ≤ B) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b c r : ℝ,
      0 ≤ b → b ≤ B*(n : ℝ)^(-1+2*a) →
      0 ≤ c → c ≤ 4+δ → r ≤ a*Real.log n →
      (b+(n : ℝ)^(-1/2+a+β))*Real.exp (c*r) ≤ (n : ℝ)^(-χ) := by
  let z : ℝ := -1/2+(5+δ)*a+β
  have hz : z < -χ := by dsimp [z]; linarith
  have hb₁ : 0 < B+1 := by linarith
  have hTail := RefinedAbsorption.eventually_rpow_le_mul_rpow hz
    (show 0 < 1/(B+1) by positivity)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hTail.natCast_atTop
  refine ⟨max N₀ 1,?_⟩
  intro n hn b c r hb₀ hb hc₀ hc hr
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N₀ 1).trans hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn₁
  let lam := (n : ℝ)^(-1/2+a+β)
  have hlam : 0 ≤ lam := Real.rpow_nonneg hn₀.le _
  have haLog : 0 ≤ a*Real.log n := mul_nonneg ha.le hlog
  have hpow : (n : ℝ)^(-1+2*a) ≤ lam := by
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    linarith
  have hsum : b+lam ≤ (B+1)*lam := by
    have h := hb.trans (mul_le_mul_of_nonneg_left hpow hB)
    linarith
  have hExp : Real.exp (c*r) ≤ (n : ℝ)^((4+δ)*a) := by
    rw [Real.rpow_def_of_pos hn₀]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left hr hc₀
    have h₂ := mul_le_mul_of_nonneg_right hc haLog
    nlinarith only [h₁,h₂]
  calc
    _ ≤ ((B+1)*lam)*((n : ℝ)^((4+δ)*a)) :=
      mul_le_mul hsum hExp (Real.exp_pos _).le (mul_nonneg hb₁.le hlam)
    _ = (B+1)*(n : ℝ)^z := by
      rw [mul_assoc,← Real.rpow_add hn₀]
      congr 2
      dsimp [z]
      ring
    _ ≤ (B+1)*(1/(B+1)*(n : ℝ)^(-χ)) :=
      mul_le_mul_of_nonneg_left (hN₀ n ((le_max_left _ _).trans hn)) hb₁.le
    _ = _ := by field_simp [hb₁.ne']

end
end DLP.Round8

#print axioms DLP.Round8.eventually_power_gronwall_guard
