module

public import R08PhysicalHistoryScalarBudgets

@[expose] public section

namespace DLP.Round8
open Filter
open scoped Topology

noncomputable section

/-- Uniform scalar inputs for the power-scale horizons in R8. -/
theorem eventually_history_power_growth {a β χ c₀ κ : ℝ}
    (ha : a < 1/12) (hβ : 0 < β) (hχ : a < χ) (hχ₀ : 0 < χ)
    (hc₀ : 0 < c₀) (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n ≥ N,
      1 ≤ (n : ℝ) ∧
      Real.log n ≤ (n : ℝ)^β ∧ Real.log n ≤ (n : ℝ)^(1/4 : ℝ) ∧
      Real.log n ≤ (n : ℝ)^(χ-a) ∧
      (n : ℝ)^(-χ) ≤ κ ∧ ((n : ℝ)^(-(2-a)))/c₀ ≤ κ := by
  have hβ' := (isLittleO_log_rpow_atTop hβ).eventuallyLE
  have hquarter := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).eventuallyLE
  have hχa := (isLittleO_log_rpow_atTop (sub_pos.mpr hχ)).eventuallyLE
  have hγ := (tendsto_rpow_neg_atTop hχ₀).eventually_lt_const hκ
  have hp := (tendsto_rpow_neg_atTop (show 0 < 2-a by linarith)).eventually_lt_const
    (mul_pos hκ hc₀)
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp
    (hβ'.and (hquarter.and (hχa.and (hγ.and hp)))).natCast_atTop
  refine ⟨max N₀ 1,?_⟩
  intro n hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N₀ 1).trans hn
  obtain ⟨hβn,hqn,hχn,hγn,hpn⟩ := h₀ n ((le_max_left _ _).trans hn)
  have hnorm (b : ℝ) (h : ‖Real.log (n : ℝ)‖ ≤ ‖(n : ℝ)^b‖) :
      Real.log n ≤ (n : ℝ)^b := by
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hn₁),
      Real.norm_of_nonneg (Real.rpow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans hn₁) b)] using h
  exact ⟨hn₁,hnorm _ hβn,hnorm _ hqn,hnorm _ hχn,hγn.le,(div_le_iff₀ hc₀).mpr hpn.le⟩

/-- The Gronwall window implies the two scalar exponent restrictions
used in the horizon and concentration estimates. -/
theorem history_exponent_margins {a β χ δ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hχ : a < χ) (hδ : 0 < δ)
    (hχ₁ : χ < 1/2-(5+δ)*a-β) :
    a < 1/12 ∧ β < 1/2-a := by
  have hδa := mul_nonneg hδ.le ha.le
  constructor <;> nlinarith only [ha,hβ,hχ,hχ₁,hδa]

/-- Numerical instantiation of the R8 good-history law at the chosen
counting exponents. The mass assumptions are supplied by the stopping
horizon and the degree of the surviving DLP skeleton. -/
theorem eventually_physical_history_power_budgets {a β χ δ c₀ W : ℝ}
    (ha : 0 < a) (hβ : 0 < β)
    (hχ : a < χ) (hδ : 0 < δ) (hχ₁ : χ < 1/2-(5+δ)*a-β)
    (hc₀ : 0 < c₀) (hW : 0 ≤ W) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (t : ℕ) (m₀ B : ℝ),
      let m := m₀-t
      c₀*(n : ℝ)^2 ≤ m₀ → m₀ ≤ (n : ℝ)^2 →
      m₀*(n : ℝ)^(-a) ≤ m → m/m₀ ≤ 2*(n : ℝ)^(-a) →
      Real.log m₀-Real.log m ≤ a*Real.log n → 0 ≤ B → B ≤ W/n →
      let γ := (n : ℝ)^(-χ)
      let lam := (n : ℝ)^(-1/2+a+β)
      let ν := (n : ℝ)^(3/4 : ℝ)
      let r := (1+1/m)^2
      let c := 4*r*(1+γ)/(1-γ)
      let b := (2*r*(1+γ)*B*m₀^2/(1-γ))/m^2+
        (r*(1+γ)*(1+2*(1+γ)/(1-γ)))/((1-γ)*m)
      let d := 2*(1+γ)+2*(1+γ)^2/(1-γ)
      let s := 1+2*r*d*(Real.log m₀-Real.log m)
      let C := (r/m)*(2*(1+γ)+d)+(r/relativeScale m₀ t)*(3*B)
      let sD := 1+(2*(n : ℝ)*(1+γ)/(1-γ))*(Real.log m₀-Real.log m)
      let dD := (n : ℝ)*(m/m₀)+2*ν+
        (2*γ*(n : ℝ)/(1-γ))*(Real.log m₀-Real.log m)
      1 ≤ m ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 < lam ∧ 0 < ν ∧
      (b+lam)*Real.exp (c*(Real.log m₀-Real.log m)) ≤ γ ∧
      (3*m₀*(t+1))*(2*Real.exp (-(lam^2/(2*C*(lam+s))))) ≤ 1/4 ∧
      ((n : ℝ)*(t+1))*(2*Real.exp (-(ν^2/(2*4*(ν+sD))))) ≤ 1/4 ∧
      dD ≤ 8*(n : ℝ)^(1-a) := by
  obtain ⟨ha₁,hβ₁⟩ := history_exponent_margins ha hβ hχ hδ hχ₁
  let κ := min (1/4 : ℝ) (δ/40)
  have hκ₀ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ : κ ≤ 1/4 := min_le_left _ _
  have hκδ : 40*κ ≤ δ := by
    have h : κ ≤ δ/40 := min_le_right _ _
    linarith
  let Kb := 16*W+40/c₀
  let Kc := 44/c₀+12*W
  have hKb : 0 ≤ Kb := by dsimp [Kb]; positivity
  have hKc : 0 < Kc := by dsimp [Kc]; positivity
  obtain ⟨N₀,hN₀⟩ := eventually_history_power_growth ha₁ hβ hχ (ha.trans hχ) hc₀ hκ₀
  obtain ⟨N₁,hN₁⟩ := eventually_power_gronwall_guard ha ha₁ hδ hβ hχ₁ hKb
  obtain ⟨N₂,hN₂⟩ := eventually_power_freedman_budget
    (l := -1/2+a+β) (c := -1+2*a) (u := β) (M := Kc) (S := 66) (W := 6)
    (power_freedman_exponent_gaps a β hβ).1 hKc (by norm_num) (by norm_num)
  obtain ⟨N₃,hN₃⟩ := eventually_power_freedman_budget
    (l := 3/4) (c := 0) (u := 5/4) (M := 4) (S := 6) (W := 2)
    (power_freedman_exponent_gaps a β hβ).2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max (max N₀ N₁) (max N₂ N₃),?_⟩
  intro n hn t m₀ B m hm₀ hm₀' hmLower hmUpper hLog hB hB'
  intro γ lam ν r c b d s C sD dD
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hn,hLogβ,hLogD,hLogχ,hγκ,hInvκ⟩ := hN₀ n hn₀
  have hnPos : 0 < (n : ℝ) := by linarith
  have hm₀Pos : 0 < m₀ := (mul_pos hc₀ (by positivity : 0 < (n : ℝ)^2)).trans_le hm₀
  have hp : 0 < (n : ℝ)^(-a) := Real.rpow_pos_of_pos hnPos _
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ' : γ < 1 := lt_of_le_of_lt (hγκ.trans hκ) (by norm_num)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hnPos _
  have hν : 0 < ν := Real.rpow_pos_of_pos hnPos _
  have hmPos : 0 < m := (mul_pos hm₀Pos hp).trans_le hmLower
  have hmn : c₀*(n : ℝ)^(2-a) ≤ m := by
    calc
      _ = (c₀*(n : ℝ)^2)*(n : ℝ)^(-a) := by
        rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add hnPos]
        rfl
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm₀ hp.le).trans hmLower
  have hInv : 1/m ≤ (n : ℝ)^(-(2-a))/c₀ := by
    have hh := one_div_le_one_div_of_le (show 0 < c₀*(n : ℝ)^(2-a) by positivity) hmn
    refine hh.trans_eq ?_
    rw [Real.rpow_neg hnPos.le]
    field_simp [hc₀.ne', (Real.rpow_pos_of_pos hnPos (2-a)).ne']
  have hm : 1 ≤ m := by
    have hh := (div_le_iff₀ hmPos).mp (show 1/m ≤ 1 from (hInv.trans hInvκ).trans (by linarith))
    linarith
  have hLog₀ : 0 ≤ Real.log m₀-Real.log m := by
    have hle : m ≤ m₀ := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) t]
    exact sub_nonneg.mpr (Real.log_le_log hmPos hle)
  have hden : 0 < 1-γ := sub_pos.mpr hγ'
  obtain ⟨hcoef,hb,hs,hC,hsD,hdD⟩ := physical_history_scalar_budgets
    (m := m) (b₀ := m₀) (B := B) (γ := γ) (κ := κ) (ℓ := Real.log m₀-Real.log m)
    (ν := ν) (θ := γ) (N := n) hm hm₀Pos.le hB hγ hγκ hκ (hInv.trans hInvκ) hLog₀ hγ hnPos.le
  have hratio : m₀/m ≤ (n : ℝ)^a := by
    have hh := (div_le_div_of_nonneg_left hm₀Pos.le (mul_pos hm₀Pos hp) hmLower)
    refine hh.trans_eq ?_
    rw [div_mul_eq_div_div,div_self hm₀Pos.ne',one_div,← Real.rpow_neg hnPos.le,neg_neg]
  have hratio₂ : (m₀/m)^2 ≤ (n : ℝ)^(2*a) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ m₀/m by positivity) hratio 2
    refine hh.trans_eq ?_
    calc
      _ = ((n : ℝ)^a)^(2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = _ := by rw [← Real.rpow_mul hnPos.le,mul_comm a (2 : ℝ)]
  have hInv' : 1/m ≤ ((n : ℝ)^(-1+2*a))/c₀ := by
    apply hInv.trans
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) hc₀.le
  have hWeight : B*(m₀/m)^2 ≤ W*(n : ℝ)^(-1+2*a) := by
    calc
      _ ≤ (W/(n : ℝ))*(n : ℝ)^(2*a) :=
        mul_le_mul hB' hratio₂ (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [div_eq_mul_inv,mul_assoc,← Real.rpow_neg_one,← Real.rpow_add hnPos]
  have hb' : b ≤ Kb*(n : ℝ)^(-1+2*a) := by
    have hb'' : b = 2*r*((1+γ)/(1-γ))*B*(m₀/m)^2+(r*((1+γ)/(1-γ))*(1+2*((1+γ)/(1-γ))))/m := by
      dsimp only [b]
      field_simp [hden.ne',hmPos.ne']
    rw [hb'']
    have h1 := mul_le_mul_of_nonneg_left hWeight (by norm_num : (0 : ℝ) ≤ 16)
    have h2 := mul_le_mul_of_nonneg_left hInv' (by norm_num : (0 : ℝ) ≤ 40)
    dsimp only [Kb,r]
    simp only [div_eq_mul_inv, one_mul] at hb h1 h2 ⊢
    nlinarith only [hb,h1,h2]
  have hk : relativeScale m₀ t = (m/m₀)^2 := rfl
  have hC' : C ≤ Kc*(n : ℝ)^(-1+2*a) := by
    have hh : C = (r/m)*(2*(1+γ)+d)+(r*(m₀/m)^2)*(3*B) := by
      dsimp only [C]
      rw [hk]
      field_simp [hmPos.ne',hm₀Pos.ne']
    rw [hh]
    have h1 := mul_le_mul_of_nonneg_left hInv' (by norm_num : (0 : ℝ) ≤ 44)
    have h2 := mul_le_mul_of_nonneg_left hWeight (by norm_num : (0 : ℝ) ≤ 12)
    dsimp only [Kc,r,d]
    simp only [div_eq_mul_inv, one_mul] at hC h1 h2 ⊢
    nlinarith only [hC,h1,h2]
  have hLlog : Real.log m₀-Real.log m ≤ Real.log n :=
    hLog.trans ((mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) (Real.log_nonneg hn)).trans_eq (one_mul _))
  have hlam₁ : lam ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hbet : 1 ≤ (n : ℝ)^β := Real.one_le_rpow hn hβ.le
  have hs' : lam+s ≤ 66*(n : ℝ)^β := by linarith only [hs,hLlog,hLogβ,hlam₁,hbet]
  have hνD : ν ≤ (n : ℝ)^(5/4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hD1 : 1 ≤ (n : ℝ)^(5/4 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have hnlog : (n : ℝ)*(Real.log m₀-Real.log m) ≤ (n : ℝ)^(5/4 : ℝ) := by
    calc
      _ ≤ (n : ℝ)*(n : ℝ)^(1/4 : ℝ) :=
        mul_le_mul_of_nonneg_left (hLlog.trans hLogD) hnPos.le
      _ = _ := by
        rw [show (5/4 : ℝ) = 1+1/4 by ring, Real.rpow_add hnPos,Real.rpow_one]
  have hsD' : ν+sD ≤ 6*(n : ℝ)^(5/4 : ℝ) := by linarith only [hsD,hνD,hD1,hnlog]
  have ht : (t : ℝ) ≤ (n : ℝ)^2 := by
    have ht : (t : ℝ) ≤ m₀ := by dsimp [m] at hmPos; linarith
    exact ht.trans hm₀'
  have hn₂' : 1 ≤ (n : ℝ)^2 := one_le_pow₀ hn
  have hPref : 3*m₀*(t+1) ≤ 6*(n : ℝ)^4 := by
    have h := mul_le_mul hm₀' (show (t : ℝ)+1 ≤ 2*(n : ℝ)^2 by linarith) (by positivity)
      (by positivity : 0 ≤ (n : ℝ)^2)
    nlinarith only [h]
  have hPrefD : (n : ℝ)*(t+1) ≤ 2*(n : ℝ)^4 := by
    have h := mul_le_mul (show (n : ℝ) ≤ (n : ℝ)^2 by nlinarith only [mul_le_mul_of_nonneg_left hn hnPos.le])
      (show (t : ℝ)+1 ≤ 2*(n : ℝ)^2 by linarith) (by positivity) (by positivity : 0 ≤ (n : ℝ)^2)
    nlinarith only [h]
  have hν' : ν ≤ (n : ℝ)^(1-a) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hθLog : γ*(n : ℝ)*(Real.log m₀-Real.log m) ≤ (n : ℝ)^(1-a) := by
    calc
      _ ≤ γ*(n : ℝ)*(n : ℝ)^(χ-a) :=
        mul_le_mul_of_nonneg_left (hLlog.trans hLogχ) (by positivity)
      _ = _ := by
        dsimp only [γ]
        rw [show (n : ℝ)^(-χ)*(n : ℝ)*(n : ℝ)^(χ-a) =
          (n : ℝ)^(-χ)*(n : ℝ)^(χ-a)*(n : ℝ) by ac_rfl,← Real.rpow_add hnPos]
        have h : -χ+(χ-a) = -a := by ring
        rw [h,show 1-a = -a+1 by ring,Real.rpow_add hnPos,Real.rpow_one]
  have hnμ : (n : ℝ)*(m/m₀) ≤ 2*(n : ℝ)^(1-a) := by
    have h := mul_le_mul_of_nonneg_left hmUpper hnPos.le
    have heq : (n : ℝ)*(n : ℝ)^(-a) = (n : ℝ)^(1-a) := by
      rw [Real.rpow_sub hnPos,Real.rpow_one,Real.rpow_neg hnPos.le,div_eq_mul_inv]
    nlinarith only [h,heq]
  have hA : dD ≤ 8*(n : ℝ)^(1-a) := by linarith only [hdD,hnμ,hν',hθLog]
  have hb₀ : 0 ≤ b := by dsimp only [b]; positivity
  have hc₀' : 0 ≤ c := by dsimp only [c]; positivity
  have hc' : c ≤ 4+δ := by
    have h : c = 4*r*((1+γ)/(1-γ)) := by dsimp only [c]; ring
    linarith only [hcoef,hκδ,h]
  have hC₀' : 0 < C := by dsimp only [C,relativeScale]; positivity
  have hs₀ : 0 < lam+s := by dsimp only [s]; positivity
  have hsD₀ : 0 < ν+sD := by dsimp only [sD]; positivity
  refine ⟨hm,hγ,hγ',hlam,hν,?_,?_,?_,hA⟩
  · exact hN₁ _ hn₁ b c _ hb₀ hb' hc₀' hc' hLog
  · exact hN₂ _ hn₂ lam C s _ le_rfl hC₀' hC' hs₀ hs' hPref
  · exact hN₃ _ hn₃ ν 4 sD _ le_rfl (by norm_num) (by rw [Real.rpow_zero,mul_one]) hsD₀ hsD' hPrefD

end
end DLP.Round8

#print axioms DLP.Round8.eventually_history_power_growth
#print axioms DLP.Round8.history_exponent_margins
#print axioms DLP.Round8.eventually_physical_history_power_budgets
