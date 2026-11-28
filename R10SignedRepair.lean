module

public import R10PotentialAlgebra

@[expose] public section

namespace DLP.R10
open Finset

/-- Bounded nonnegative covers for a ball of demands give a bounded signed
repair for every incident load in the unit ball. -/
theorem exists_bounded_signed_repair {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) {r M : ℝ} (hr : 0 < r)
    (oracle : ∀ d : E → ℝ, (∀ e, |d e - 1| ≤ r) →
      ∃ w : T → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ M) ∧
        ∀ e, ∑ t, A e t * w t = d e)
    (z : E → ℝ) (hz : ∀ e, |z e| ≤ 1) :
    ∃ v : T → ℝ, (∀ t, |v t| ≤ M / (2*r)) ∧
      ∀ e, ∑ t, A e t * v t = z e := by
  have hscale (e : E) : |r * z e| ≤ r := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hz e)
  obtain ⟨p,hp,hpLoad⟩ := oracle (fun e => 1+r*z e) (fun e => by
    simpa only [add_sub_cancel_left] using hscale e)
  obtain ⟨m,hm,hmLoad⟩ := oracle (fun e => 1-r*z e) (fun e => by
    rw [show 1-r*z e-1 = -(r*z e) by ring, abs_neg]
    exact hscale e)
  refine ⟨fun t => (p t - m t) / (2*r), ?_,
    paired_cover_repair A p m z r hr.ne' hpLoad hmLoad⟩
  intro t
  rw [abs_div, abs_of_pos (show 0 < 2*r by positivity)]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith [(hp t).1,(hm t).2], by linarith [(hm t).1,(hp t).2]⟩)
    (by positivity)

end DLP.R10

#print axioms DLP.R10.exists_bounded_signed_repair
