module

public import R08ExponentWindow
public import RefinedAbsorption.WeightedNibbleBridge

@[expose] public section

namespace DLP.Round8
open Filter
open scoped Topology

noncomputable section

/-- Stop at the last integer below m₀(1−n^(−a)). The residual
fraction differs from n^(−a) by at most one unit of mass. -/
theorem power_counting_horizon {n m₀ a : ℝ}
    (hn : 1 ≤ n) (hm₀ : 0 < m₀) (ha : 0 < a) (hMass : 1 ≤ m₀*n^(-a)) :
    let t := ⌊m₀*(1-n^(-a))⌋₊
    let m := m₀-(t : ℝ)
    t ≤ ⌊m₀⌋₊ ∧ 1 ≤ m ∧ m₀*n^(-a) ≤ m ∧
      m ≤ m₀*n^(-a)+1 ∧ m/m₀ ≤ 2*n^(-a) ∧
        Real.log m₀-Real.log m ≤ a*Real.log n := by
  intro t m
  have hn₀ : 0 < n := by linarith
  let p := n^(-a)
  have hp : 0 < p := Real.rpow_pos_of_pos hn₀ _
  have hp₁ : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have h₀ : 0 ≤ m₀*(1-p) := mul_nonneg hm₀.le (sub_nonneg.mpr hp₁)
  have hfloor : (t : ℝ) ≤ m₀*(1-p) := Nat.floor_le h₀
  have hfloor' : m₀*(1-p) < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have hmp : m₀*p ≤ m := by dsimp only [m]; linarith
  have hm : 1 ≤ m := hMass.trans hmp
  have hmp' : m ≤ m₀*p+1 := by dsimp only [m]; linarith
  have ht : t ≤ ⌊m₀⌋₊ := by
    apply Nat.le_floor
    have h := mul_le_mul_of_nonneg_left (show 1-p ≤ 1 by linarith) hm₀.le
    linarith
  refine ⟨ht,hm,hmp,hmp',?_,?_⟩
  · apply (div_le_iff₀ hm₀).mpr
    calc
      _ ≤ m₀*p+1 := hmp'
      _ ≤ m₀*p+m₀*p := add_le_add_right hMass _
      _ = _ := by dsimp [p]; ring
  · have hl := Real.log_le_log (mul_pos hm₀ hp) hmp
    rw [Real.log_mul hm₀.ne' hp.ne'] at hl
    dsimp [p] at hl
    rw [Real.log_rpow hn₀] at hl
    linarith

/-- The R11 reserve cover inequality at the R14 counting scales.
The ceiling and the floor are included in the budget. -/
theorem eventually_power_cover_budget {a ζ U : ℝ}
    (hζ : 0 < ζ) (ha : 2*ζ < a) (ha₁ : a < 1) (hU : 0 ≤ U) :
    ∃ N : ℕ, ∀ n ≥ N,
      let D := ⌈U*(n : ℝ)^(1-a)⌉₊
      let K := ⌊(n : ℝ)^(1-2*ζ)/4⌋₊
      0 < K ∧ 32*D ≤ K := by
  have hA : 1-a < 1-2*ζ := by linarith
  have hB : 0 < 1-2*ζ := by linarith
  have hu : 0 < U+1 := by linarith
  have hRatio := RefinedAbsorption.eventually_rpow_le_mul_rpow hA
    (show 0 < 1/(256*(U+1)) by positivity)
  have hLarge := (tendsto_rpow_atTop hB).eventually_ge_atTop (8 : ℝ)
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (hRatio.and hLarge).natCast_atTop
  refine ⟨max N₀ 1,?_⟩
  intro n hn D K
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N₀ 1).trans hn
  have hn₀ : (0 : ℝ) ≤ n := by positivity
  obtain ⟨hRatio,hLarge⟩ := h₀ n ((le_max_left N₀ 1).trans hn)
  have hX : 1 ≤ (n : ℝ)^(1-a) := Real.one_le_rpow hn₁ (by linarith)
  have hD : (D : ℝ) ≤ (U+1)*(n : ℝ)^(1-a) := by
    have h := (Nat.ceil_lt_add_one (mul_nonneg hU (Real.rpow_nonneg hn₀ (1-a)))).le
    change (D : ℝ) ≤ U*(n : ℝ)^(1-a)+1 at h
    linarith
  have hK₀ := Nat.lt_floor_add_one ((n : ℝ)^(1-2*ζ)/4)
  change (n : ℝ)^(1-2*ζ)/4 < (K : ℝ)+1 at hK₀
  have hK : (n : ℝ)^(1-2*ζ)/8 ≤ (K : ℝ) := by linarith
  have hs : (32 : ℝ)*D ≤ (K : ℝ) := calc
    _ ≤ 32*((U+1)*(n : ℝ)^(1-a)) := mul_le_mul_of_nonneg_left hD (by norm_num)
    _ ≤ 32*((U+1)*(1/(256*(U+1))*((n : ℝ)^(1-2*ζ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRatio hu.le) (by norm_num)
    _ = (n : ℝ)^(1-2*ζ)/8 := by field_simp [hu.ne']; ring
    _ ≤ _ := hK
  exact ⟨by exact_mod_cast (show (0 : ℝ) < K by linarith),by exact_mod_cast hs⟩

end
end DLP.Round8

#print axioms DLP.Round8.power_counting_horizon
#print axioms DLP.Round8.eventually_power_cover_budget
