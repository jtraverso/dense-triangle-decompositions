module

public import R11OrdinaryOmni
public import RefinedAbsorption.HighGirth.Asymp45

@[expose] public section

namespace DLP.Round14
open Filter RefinedAbsorption.Original2024

noncomputable section

/-- Choose a fixed reserve density for the input of R11. The resulting
degree of the support of the ordinary catalogue is at most q*n. -/
theorem eventually_ordinary_placement_budgets (M w₀ : ℕ) (ε q : ℝ)
    (hM : 1 ≤ M) (hε : 0 < ε) (hq : 0 < q) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∃ N : ℕ, ∀ n ≥ N,
      let D := ⌈2*p*(n : ℝ)⌉₊
      let R := M*D
      let d := D+w₀
      let a := d+30000*(M+1)*(d+R+1)
      1 ≤ a ∧ 1 ≤ ε*n ∧ 2*p*n ≤ (n : ℝ)/M ∧
      M*max (2*p*n) (budget n 2) ≤ (R : ℝ) ∧
      100000*((M : ℝ)+1)*((d : ℝ)+R+1) ≤ (n : ℝ)/100 ∧
      (a : ℝ) ≤ q*n := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let C : ℝ := (M : ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  let t := min (1/(10000000*C)) (q/(30001*C))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  let p := min 1 (min (t/(4*C)) (1/(2*(M : ℝ))))
  have hp : 0 < p := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hp₁ : p ≤ 1 := min_le_left _ _
  have hpC : p ≤ t/(4*C) := (min_le_right _ _).trans (min_le_left _ _)
  have hpM : p ≤ 1/(2*(M : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (max (1/ε) (2*(C+w₀+1)/t))
  obtain ⟨N₁,hN₁⟩ := RefinedAbsorption.HighGirth.eventually_budget_le 2 1 1 (by decide)
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1/(2*p))
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp hLog
  refine ⟨p,hp,hp₁,max 1 (max N₀ (max N₁ N₂)),?_⟩
  intro n hn D R d a
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hbig := hN₀.trans (show (N₀ : ℝ) ≤ n by exact_mod_cast hn0)
  have hεn : 1 ≤ ε*n := by
    have hh := (div_le_iff₀ hε).mp ((le_max_left _ _).trans hbig)
    linarith
  have htn : C+w₀+1 ≤ t*n/2 := by
    have hh := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hbig)
    linarith
  have hD : (2*p*n) ≤ (D : ℝ) := Nat.le_ceil _
  have hD' : (D : ℝ) ≤ 2*p*n+1 := (Nat.ceil_lt_add_one (show 0 ≤ 2*p*(n : ℝ) by positivity)).le
  have hDpos : 1 ≤ D := by
    have hh : (0 : ℝ) < D := (by positivity : 0 < 2*p*(n : ℝ)).trans_le hD
    exact_mod_cast hh
  have hLog' : 1/(2*p) ≤ Real.log (n : ℝ) := hN₂ n hn2
  have hLog0 : 0 < Real.log (n : ℝ) := (by positivity : 0 < 1/(2*p)).trans_le hLog'
  have hb : budget n 2 ≤ 2*p*n := by
    have hb := hN₁ n hn1
    change budget n 2 ≤ (n : ℝ) / Real.log (n : ℝ) ^ (1*1 : ℕ) at hb
    simp only [Nat.mul_one,pow_one] at hb
    refine hb.trans ((div_le_iff₀ hLog0).mpr ?_)
    have hLogMul := (div_le_iff₀ (by positivity : 0 < 2*p)).mp hLog'
    calc
      (n : ℝ) = (n : ℝ)*1 := by ring
      _ ≤ (n : ℝ)*(Real.log (n : ℝ)*(2*p)) := mul_le_mul_of_nonneg_left hLogMul hn₀.le
      _ = _ := by ring
  have hfit : 2*p*n ≤ (n : ℝ)/M := by
    have hc := (le_div_iff₀ (by positivity : 0 < 2*(M : ℝ))).mp hpM
    apply (le_div_iff₀ hM').mpr
    calc
      _ = (n : ℝ)*(p*(2*(M : ℝ))) := by ring
      _ ≤ (n : ℝ)*1 := mul_le_mul_of_nonneg_left hc hn₀.le
      _ = _ := by ring
  have hroute : (d : ℝ)+R+1 ≤ t*n := by
    have hc := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hpC
    have hc' := mul_le_mul_of_nonneg_right hc hn₀.le
    have hd' := mul_le_mul_of_nonneg_left hD' hC.le
    have heq : (d : ℝ)+R+1 = C*D+(C+w₀+1)-C := by
      dsimp [d,R,C]
      push_cast
      ring
    rw [heq]
    nlinarith only [htn,hc',hd']
  have ht₀ : (10000000*C)*t ≤ 1 := by
    calc
      _ = t*(10000000*C) := mul_comm _ _
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < 10000000*C)).mp (min_le_left _ _)
  have ht₁ : (30001*C)*t ≤ q := by
    calc
      _ = t*(30001*C) := mul_comm _ _
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < 30001*C)).mp (min_le_right _ _)
  have hd_le : d ≤ a := by
    dsimp [a]
    exact Nat.le_add_right _ _
  refine ⟨hDpos.trans ((Nat.le_add_right _ _).trans hd_le),hεn,hfit,?_,?_,?_⟩
  · dsimp only [R]
    push_cast
    exact mul_le_mul_of_nonneg_left (max_le hD (hb.trans hD)) hM'.le
  · change 100000*C*((d : ℝ)+R+1) ≤ (n : ℝ)/100
    have h := mul_le_mul_of_nonneg_left hroute (by positivity : 0 ≤ 10000000*C)
    have hh := mul_le_mul_of_nonneg_right ht₀ hn₀.le
    nlinarith only [h,hh]
  · have ha : (a : ℝ) ≤ 30001*C*((d : ℝ)+R+1) := by
      dsimp only [a]
      push_cast
      change (d : ℝ)+30000*C*((d : ℝ)+R+1) ≤ _
      have hC1 : 1 ≤ C := by dsimp [C]; linarith
      have hd' : (d : ℝ) ≤ (d : ℝ)+R+1 := by linarith only [show (0 : ℝ) ≤ R by positivity]
      have he := mul_le_mul_of_nonneg_right hC1 (show 0 ≤ (d : ℝ)+R+1 by positivity)
      nlinarith only [hd',he]
    refine ha.trans ((mul_le_mul_of_nonneg_left hroute (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht₁ hn₀.le

end
end DLP.Round14

#print axioms DLP.Round14.eventually_ordinary_placement_budgets
