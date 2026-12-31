module

public import R08LiveNormalization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace DLP.Round8
open Finset

private theorem log_one_add_abs_le {d γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hd : |d| ≤ γ) : |Real.log (1+d)| ≤ γ/(1-γ) := by
  have hl : 0 < 1-γ := sub_pos.mpr hγ₁
  obtain ⟨hd₀,hd₁⟩ := abs_le.mp hd
  have hpos : 0 < 1+d := by linarith
  have hratio : 1-(1-γ)⁻¹ = -(γ/(1-γ)) := by
    field_simp [hl.ne']
    ring
  have hmin := Real.one_sub_inv_le_log_of_pos hl
  rw [hratio] at hmin
  have hmax : γ ≤ γ/(1-γ) := by
    apply (le_div_iff₀ hl).mpr
    nlinarith [mul_nonneg hγ hγ]
  exact abs_le.mpr ⟨hmin.trans (Real.log_le_log hl (by linarith)),
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith)⟩

/-- The logarithm of the product of transition weights differs from the
normalized face score minus the deterministic mass terms only through
the relative errors in the live masses. -/
theorem prefix_transition_log_weight {t : ℕ} (w a d : Fin t → ℝ) {N γ : ℝ}
    (hN : 0 < N) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hw : ∀ i, 0 < w i) (ha : ∀ i, 0 < a i) (hd : ∀ i, |d i| ≤ γ) :
    |Real.log (∏ i, w i/(a i*(1+d i))) -
      ((∑ i, Real.log (N*w i)) - (t : ℝ)*Real.log N - ∑ i, Real.log (a i))| ≤
      (t : ℝ)*(γ/(1-γ)) := by
  have hpos (i : Fin t) : 0 < 1+d i := by
    linarith [(abs_le.mp (hd i)).1]
  have hne (i : Fin t) : w i/(a i*(1+d i)) ≠ 0 :=
    (div_pos (hw i) (mul_pos (ha i) (hpos i))).ne'
  have hsum : (∑ i, Real.log (w i/(a i*(1+d i)))) =
      ∑ i, (Real.log (N*w i)-Real.log N-Real.log (a i)-Real.log (1+d i)) := by
    apply sum_congr rfl
    intro i _
    rw [Real.log_div (hw i).ne' (mul_pos (ha i) (hpos i)).ne',
      Real.log_mul (ha i).ne' (hpos i).ne',Real.log_mul hN.ne' (hw i).ne']
    ring
  rw [Real.log_prod (fun i _ => hne i),hsum]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ = |∑ i, Real.log (1+d i)| := by
      rw [← abs_neg (∑ i, Real.log (1+d i))]
      congr 1
      abel
    _ ≤ ∑ i, |Real.log (1+d i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin t, γ/(1-γ) := sum_le_sum (fun i _ => log_one_add_abs_le hγ hγ₁ (hd i))
    _ = _ := by simp [nsmul_eq_mul]

end DLP.Round8

#print axioms DLP.Round8.prefix_transition_log_weight
