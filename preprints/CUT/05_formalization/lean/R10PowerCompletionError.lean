module

public import R08PowerCountingHorizon
public import R10CompletionStirling

@[expose] public section

namespace DLP.R10
open Round8

noncomputable section

/-- The finite Stirling error of R10 at the stopping horizon of R8.
All rounding, relative-load, and residual-score terms are included. -/
theorem completion_error_at_power_horizon {n b a γ B : ℝ} {m t : ℕ}
    (hn : 2 ≤ n) (ha : 0 < a) (ha₁ : a ≤ 1/2) (hb : 0 < b) (hb' : b ≤ n^2)
    (hm₀ : 0 < m) (hmt : t ≤ m) (hbm : (m : ℝ) ≤ b) (hbm' : b ≤ (m : ℝ)+1)
    (hrem : b*n^(-a) ≤ b-t) (hrem' : b-t ≤ b*n^(-a)+1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1/2) (hγ : γ ≤ n^(-a)) (hB : 0 ≤ B) :
    (b-t)*Real.log n+((m-t : ℕ) : ℝ)*Real.log m+
      ((t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t)+3*(b-t)*B)+Real.log 2 ≤
      (7*Real.log n+7+6*B)*n^(2-a) := by
  let p := n^(-a)
  let S := n^(2-a)
  have hn₁ : 1 ≤ n := by linarith
  have hn₀ : 0 < n := by linarith
  have hp : 0 < p := Real.rpow_pos_of_pos hn₀ _
  have hS : 1 ≤ S := Real.one_le_rpow hn₁ (by linarith)
  have hS₀ : 0 ≤ S := by linarith
  have hSp : 1 ≤ S*p := by
    dsimp only [S,p]
    rw [← Real.rpow_add hn₀]
    exact Real.one_le_rpow hn₁ (by linarith)
  have hnp : n^2*p = S := by
    dsimp only [S,p]
    rw [← Real.rpow_natCast,← Real.rpow_add hn₀]
    rfl
  have hbp : b*p ≤ S := hnp ▸ mul_le_mul_of_nonneg_right hb' hp.le
  have ht : (t : ℝ) ≤ b := (by exact_mod_cast hmt : (t : ℝ) ≤ m).trans hbm
  have hleft : b-t ≤ 2*S := by linarith only [hrem',hbp,hS]
  have hleft₀ : 0 ≤ b-t := by linarith
  have htail : ((m-t : ℕ) : ℝ) ≤ 2*S := by
    rw [Nat.cast_sub hmt]
    linarith only [hleft,hbm]
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn₁
  have hlogm : Real.log m ≤ 2*Real.log n := by
    have hh : Real.log (m : ℝ) ≤ Real.log (n^2) :=
      Real.log_le_log (by exact_mod_cast hm₀) (hbm.trans hb')
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have he₁ := mul_le_mul_of_nonneg_right hleft hlog
  have he₂ : ((m-t : ℕ) : ℝ)*Real.log m ≤ (2*S)*(2*Real.log n) := calc
    _ ≤ ((m-t : ℕ) : ℝ)*(2*Real.log n) :=
      mul_le_mul_of_nonneg_left hlogm (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right htail (by positivity)
  have hγ' : γ/(1-γ) ≤ 2*p := by
    apply (div_le_iff₀ (by linarith)).mpr
    have hh := mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ 1-γ by linarith) hp.le
    dsimp only [p] at hh ⊢
    nlinarith only [hh,hγ]
  have he₃ : (t : ℝ)*(γ/(1-γ)) ≤ 2*S := calc
    _ ≤ (t : ℝ)*(2*p) := mul_le_mul_of_nonneg_left hγ' (Nat.cast_nonneg _)
    _ ≤ b*(2*p) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ _ := by linarith only [hbp]
  have hden : b*p ≤ (m : ℝ)+1-t := by linarith only [hrem,hbm']
  have hden₀ : 0 < (m : ℝ)+1-t := (mul_pos hb hp).trans_le hden
  have he₄ : 5*(t : ℝ)/((m : ℝ)+1-t) ≤ 5*S := by
    apply (div_le_iff₀ hden₀).mpr
    calc
      _ ≤ 5*b := mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = 5*b*1 := by ring
      _ ≤ 5*b*(S*p) := mul_le_mul_of_nonneg_left hSp (by positivity)
      _ = (5*S)*(b*p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have he₅ : 3*(b-t)*B ≤ 6*B*S := by
    have hh := mul_le_mul_of_nonneg_right hleft (show 0 ≤ 3*B by positivity)
    nlinarith only [hh]
  have he₆ : Real.log 2 ≤ S*Real.log n := calc
    _ ≤ Real.log n := Real.log_le_log (by norm_num) hn
    _ = 1*Real.log n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hS hlog
  nlinarith only [he₁,he₂,he₃,he₄,he₅,he₆]

end
end DLP.R10

#print axioms DLP.R10.completion_error_at_power_horizon
