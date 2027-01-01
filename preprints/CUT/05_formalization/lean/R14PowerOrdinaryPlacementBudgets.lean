module

public import R14OrdinaryPlacementBudgets
public import RefinedAbsorption.WeightedNibbleBridge

@[expose] public section

namespace DLP.Round14
open Filter RefinedAbsorption.Original2024
open scoped Topology

noncomputable section

/-- The numerical input of R11 at the power scale used in Paper B.
The fixed switch is accounted for in d and the routed support still
has degree bounded by an absolute multiple of n^(1−ζ). -/
theorem eventually_power_ordinary_placement_budgets (M w₀ : ℕ) (ε ζ : ℝ)
    (hM : 1 ≤ M) (hε : 0 < ε) (hζ : 0 < ζ) (hζ₁ : ζ < 1/2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N : ℕ, ∀ n ≥ N,
      let U := (n : ℝ)^(1-ζ)
      let D := ⌈2*U⌉₊
      let R := M*D
      let d := D+w₀
      let a := d+30000*(M+1)*(d+R+1)
      1 ≤ a ∧ 1 ≤ ε*n ∧ 2*U ≤ (n : ℝ)/M ∧
      M*max (2*U) (budget n 2) ≤ (R : ℝ) ∧
      100000*((M : ℝ)+1)*((d : ℝ)+R+1) ≤ (n : ℝ)/100 ∧
      (a : ℝ) ≤ C₀*U := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let M₁ : ℝ := (M : ℝ)+1
  let c := 3*M₁+w₀+1
  let C₀ := 30001*M₁*c
  have hM₁ : 1 ≤ M₁ := by dsimp [M₁]; linarith only [hM'.le]
  have hM₁' : 0 < M₁ := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let g := 1/2-ζ
  have hg : 0 < g := by dsimp [g]; linarith
  have hLog := (isLittleO_log_rpow_atTop hg).eventuallyLE
  have hFit := RefinedAbsorption.eventually_rpow_le_mul_rpow (show 1-ζ < (1 : ℝ) by linarith)
    (show 0 < 1/(2*(M : ℝ)) by positivity)
  have hSmall := RefinedAbsorption.eventually_rpow_le_mul_rpow (show 1-ζ < (1 : ℝ) by linarith)
    (show 0 < 1/(10000000*M₁*c) by positivity)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hLog.and (hFit.and hSmall)).natCast_atTop
  obtain ⟨N₁,hN₁⟩ := exists_nat_ge (1/ε)
  refine ⟨C₀,hC₀,max N₀ (max N₁ 1),?_⟩
  intro n hn U D R d a
  obtain ⟨hLog,hFit,hSmall⟩ := hN₀ n ((le_max_left _ _).trans hn)
  rw [Real.rpow_one] at hFit hSmall
  have hn₀ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N₁ 1).trans ((le_max_right _ _).trans hn)
  have hn' : 0 < (n : ℝ) := by linarith
  have hU : 1 ≤ U := Real.one_le_rpow hn₀ (by linarith)
  have hU₀ : 0 < U := by linarith
  have hεn : 1 ≤ ε*n := by
    have h := hN₁.trans (show (N₁ : ℝ) ≤ n by
      exact_mod_cast (le_max_left N₁ 1).trans ((le_max_right _ _).trans hn))
    linarith only [(div_le_iff₀ hε).mp h]
  have hb : budget n 2 ≤ U := by
    change ‖Real.log (n : ℝ)‖ ≤ ‖(n : ℝ)^g‖ at hLog
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn₀),
      abs_of_nonneg (Real.rpow_nonneg hn'.le _)] at hLog
    calc
      _ = (n : ℝ)^(1/2 : ℝ)*Real.log n := by norm_num [budget]
      _ ≤ (n : ℝ)^(1/2 : ℝ)*(n : ℝ)^g := mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = _ := by rw [← Real.rpow_add hn']; dsimp [U,g]; congr 1; ring
  have hD : 2*U ≤ (D : ℝ) := Nat.le_ceil _
  have hD' : (D : ℝ) ≤ 3*U := by
    have hh : (D : ℝ) < 2*U+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hdR : (d : ℝ)+R+1 ≤ c*U := by
    have hh := mul_le_mul_of_nonneg_right (show (0 : ℝ) ≤ w₀+1 by positivity) hU₀.le
    have hx := mul_le_mul_of_nonneg_left hU (show (0 : ℝ) ≤ w₀+1 by positivity)
    have hdR : (d : ℝ)+R+1=M₁*D+w₀+1 := by dsimp only [d,R,M₁]; push_cast; ring
    rw [hdR]
    have hD'' := mul_le_mul_of_nonneg_left hD' hM₁'.le
    dsimp only [c]
    nlinarith only [hD'',hx]
  have hd_le : d ≤ a := Nat.le_add_right _ _
  have hD₁ : 1 ≤ D := by
    have h : (0 : ℝ) < D := by linarith
    exact_mod_cast h
  refine ⟨hD₁.trans ((Nat.le_add_right _ _).trans hd_le),hεn,?_,?_,?_,?_⟩
  · change U ≤ 1/(2*(M : ℝ))*(n : ℝ) at hFit
    apply (le_div_iff₀ hM').mpr
    have hh : U*(2*(M : ℝ)) ≤ n := by
      have he : 1/(2*(M : ℝ))*(n : ℝ) = (n : ℝ)/(2*(M : ℝ)) := by ring
      exact (le_div_iff₀ (by positivity : 0 < 2*(M : ℝ))).mp (he ▸ hFit)
    linarith only [hh]
  · change _ ≤ ((M*D : ℕ) : ℝ)
    push_cast
    exact mul_le_mul_of_nonneg_left (max_le hD ((hb.trans (by linarith)).trans hD)) hM'.le
  · change 100000*M₁*((d : ℝ)+R+1) ≤ (n : ℝ)/100
    have ht := mul_le_mul_of_nonneg_left hdR (show 0 ≤ 100000*M₁ by positivity)
    change U ≤ 1/(10000000*M₁*c)*(n : ℝ) at hSmall
    have he : 1/(10000000*M₁*c)*(n : ℝ) = (n : ℝ)/(10000000*M₁*c) := by ring
    have hh := (le_div_iff₀ (by positivity : 0 < 10000000*M₁*c)).mp (he ▸ hSmall)
    nlinarith only [ht,hh]
  · have ha : (a : ℝ) ≤ 30001*M₁*((d : ℝ)+R+1) := by
      dsimp only [a]
      push_cast
      change (d : ℝ)+30000*M₁*((d : ℝ)+R+1) ≤ _
      have h := mul_le_mul_of_nonneg_right hM₁ (show 0 ≤ (d : ℝ)+R+1 by positivity)
      linarith only [h,show (d : ℝ) ≤ (d : ℝ)+R+1 by linarith only [show (0 : ℝ) ≤ R by positivity]]
    exact ha.trans ((mul_le_mul_of_nonneg_left hdR (by positivity)).trans_eq (by dsimp [C₀]; ring))

end
end DLP.Round14

#print axioms DLP.Round14.eventually_power_ordinary_placement_budgets
