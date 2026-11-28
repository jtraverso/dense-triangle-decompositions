module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DLP.Round8

private theorem abs_sub_bound (x y : ℝ) : |x-y| ≤ |x|+|y| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

/-- The first-order terms cancel in the live part of the stopped
relative-load process. -/
theorem relative_drift_cancellation
    (R y d t w h k Q : ℝ) (hR : R*(1-h)^2 = 1)
    (hd : 1+d ≠ 0) (hk : k ≠ 0) :
    (R-1)*(1+y)*(1-Q)-R*(1+y)*h/(1+d)*(2+t-2*w/k) =
      R*(1+y)*(h*(2*d-t)/(1+d)+2*h*w/(k*(1+d))-h^2-(2*h-h^2)*Q) := by
  have hR' : R-1 = R*(2*h-h^2) := by nlinarith only [hR]
  rw [hR']
  field_simp [hd,hk] <;> ring

/-- Drift bound with a tunable guard. The linear coefficient approaches
four as the guard and maximum reciprocal remaining mass decrease. -/
theorem relative_drift_bound
    {R y d t w h k Q γ U B : ℝ}
    (hR : 0 ≤ R) (hh : 0 ≤ h) (hh₁ : h ≤ 1) (hk : 0 < k)
    (hγ : 0 ≤ γ) (hγ₁ : γ < 1) (hy : |y| ≤ γ)
    (hdγ : |d| ≤ γ) (hdu : |d| ≤ U) (ht : |t| ≤ 2*U)
    (hw : 0 ≤ w) (hwB : w ≤ B) (hQ : 0 ≤ Q)
    (hQh : Q ≤ h*(1+γ)/(1-γ)) :
    |R*(1+y)*(h*(2*d-t)/(1+d)+2*h*w/(k*(1+d))-h^2-(2*h-h^2)*Q)| ≤
      R*(1+γ)*(4*h*U/(1-γ)+2*h*B/(k*(1-γ))+
        h^2*(1+2*(1+γ)/(1-γ))) := by
  obtain ⟨hyd,hyy⟩ := abs_le.mp hy
  have hfac : 0 ≤ R*(1+y) := mul_nonneg hR (by linarith)
  have hlow : 0 < 1-γ := by linarith
  have hden : 1-γ ≤ 1+d := by linarith [(abs_le.mp hdγ).1]
  have hpos : 0 < 1+d := hlow.trans_le hden
  have hU : 0 ≤ U := (abs_nonneg _).trans hdu
  have hB : 0 ≤ B := hw.trans hwB
  have hfirst : |h*(2*d-t)/(1+d)| ≤ 4*h*U/(1-γ) := by
    rw [abs_div,abs_mul,abs_of_nonneg hh,abs_of_pos hpos]
    have hDt : |2*d-t| ≤ 4*U := calc
      _ ≤ |2*d|+|t| := abs_sub_bound _ _
      _ ≤ 4*U := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith only [hdu,ht]
    calc
      _ ≤ (h*(4*U))/(1+d) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDt hh) hpos.le
      _ ≤ (h*(4*U))/(1-γ) := div_le_div_of_nonneg_left (by positivity) hlow hden
      _ = _ := by ring
  have hsecond : |2*h*w/(k*(1+d))| ≤ 2*h*B/(k*(1-γ)) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*h*w/(k*(1+d)))]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwB (by positivity))
      (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hden hk.le)
  have htailnon : 0 ≤ (2*h-h^2)*Q := by
    rw [show 2*h-h^2 = h*(2-h) by ring]
    exact mul_nonneg (mul_nonneg hh (by linarith)) hQ
  have htail : h^2+(2*h-h^2)*Q ≤ h^2*(1+2*(1+γ)/(1-γ)) := calc
    _ ≤ h^2+(2*h)*Q := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg h)) hQ)
    _ ≤ h^2+(2*h)*(h*(1+γ)/(1-γ)) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hQh (show 0 ≤ 2*h by positivity))
    _ = _ := by ring
  have hinner :
      |h*(2*d-t)/(1+d)+2*h*w/(k*(1+d))-h^2-(2*h-h^2)*Q| ≤
        4*h*U/(1-γ)+2*h*B/(k*(1-γ))+h^2*(1+2*(1+γ)/(1-γ)) := calc
    _ ≤ |h*(2*d-t)/(1+d)|+|2*h*w/(k*(1+d))|+h^2+(2*h-h^2)*Q := by
      have h₁ := abs_add_le (h*(2*d-t)/(1+d)) (2*h*w/(k*(1+d)))
      have h₂ := abs_sub_bound (h*(2*d-t)/(1+d)+2*h*w/(k*(1+d))) (h^2)
      have h₃ := abs_sub_bound (h*(2*d-t)/(1+d)+2*h*w/(k*(1+d))-h^2) ((2*h-h^2)*Q)
      rw [abs_of_nonneg (sq_nonneg h)] at h₂
      rw [abs_of_nonneg htailnon] at h₃
      linarith only [h₁,h₂,h₃]
    _ ≤ _ := by linarith only [hfirst,hsecond,htail]
  rw [abs_mul,abs_of_nonneg hfac]
  exact (mul_le_mul_of_nonneg_left hinner hfac).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hR)
      ((abs_nonneg _).trans hinner))

end DLP.Round8

#print axioms DLP.Round8.relative_drift_cancellation
#print axioms DLP.Round8.relative_drift_bound
