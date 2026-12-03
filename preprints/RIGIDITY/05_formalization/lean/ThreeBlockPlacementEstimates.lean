import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DLP.PaperC

/-- The contributions from old holes and from the previously placed rows
are additive in the obstruction count for one of the other coordinates. -/
theorem scale_switch_pair_expansion {p m a W H q : ℝ}
    (hp : 0 < p) (hm : 0 < m) (ha : 0 < a) :
    let d := p / m + W
    let e := p / a + W
    (d * (H + 2*q*e + e) + e * (H + 2*q*d + d)) / p =
      H * (1/m + 1/a + 2*W/p) +
        (4*q + 2) * (p/(m*a) + W/m + W/a + W^2/p) := by
  dsimp
  field_simp
  ring

/-- A large remaining count bounds the old-scale and fixed losses separately. -/
theorem scale_switch_old_holes {W E F p A b : ℝ}
    (hW : 0 ≤ W) (hF : 0 ≤ F) (hA : 0 < A) (hb : 0 < b)
    (hLarge : A * (E + 1) ≤ p) (hCount : b ≤ p) :
    W * (E + F) / p ≤ W/A + W*F/b := by
  have hp := hb.trans_le hCount
  have he : W * E / p ≤ W/A := by
    apply (div_le_iff₀ hp).2
    calc
      W * E ≤ (W/A) * (A * (E + 1)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hA.ne']
        nlinarith
      _ ≤ (W/A) * p := mul_le_mul_of_nonneg_left hLarge (by positivity)
  have hf : W * F / p ≤ W*F/b :=
    div_le_div_of_nonneg_left (mul_nonneg hW hF) hb hCount
  rw [mul_add,add_div]
  exact add_le_add he hf

/-- A pair's two contributions to its sparse-label error stay separate
whether the large contribution comes from internal bulk or current cells. -/
theorem scale_sparse_label_error {W R m m₀ p h U V Q : ℝ}
    (hW : 0 ≤ W) (hR : 0 < R) (hm₀ : 0 < m₀) (hm : m₀ ≤ m)
    (hU : 0 ≤ U) (hQ : 0 ≤ Q)
    (hHoles : h ≤ U + V) (hMass : R*m ≤ p) (hOther : V ≤ Q*m) :
    W*h/p ≤ W*U/(R*m₀) + W*Q/R := by
  have hm' : 0 < m := hm₀.trans_le hm
  have hp : 0 < p := (mul_pos hR hm').trans_le hMass
  have hSmall : W*U/p ≤ W*U/(R*m₀) :=
    div_le_div_of_nonneg_left (mul_nonneg hW hU) (mul_pos hR hm₀)
      ((mul_le_mul_of_nonneg_left hm hR.le).trans hMass)
  have hBig : W*(Q*m)/p ≤ W*Q/R := by
    apply (div_le_iff₀ hp).2
    calc
      W*(Q*m) = (W*Q/R)*(R*m) := by
        field_simp
      _ ≤ (W*Q/R)*p := mul_le_mul_of_nonneg_left hMass (by positivity)
  calc
    W*h/p ≤ W*(U + Q*m)/p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hHoles.trans (add_le_add_right hOther U)) hW) hp.le
    _ = W*U/p + W*(Q*m)/p := by rw [mul_add,add_div]
    _ ≤ _ := add_le_add hSmall hBig

/-- The Hall exclusion threshold holds with explicit separate margins
for the accumulated forbidden degree and for the stage's two loads. -/
theorem scale_high_star_hall {H q W ε R P : ℝ}
    (hP : 0 < P) (hε : 0 ≤ 2*q*ε) (hEps : 2*q*ε ≤ 1/8) (hR : R ≤ P)
    (hOld : 2*H + (4*q + 1)*W ≤ P/4) :
    2*H + 2*q*ε*(R+P) + 4*q*W < P - W := by
  have hCross : 2*q*ε*(R+P) ≤ P/4 := calc
    _ ≤ (2*q*ε)*(P+P) := mul_le_mul_of_nonneg_left (add_le_add_left hR P) hε
    _ ≤ P/4 := by
      have h := mul_le_mul_of_nonneg_right hEps (show 0 ≤ P+P by linarith)
      linarith
  linarith

#print axioms scale_switch_pair_expansion
#print axioms scale_switch_old_holes
#print axioms scale_sparse_label_error
#print axioms scale_high_star_hall

end DLP.PaperC
