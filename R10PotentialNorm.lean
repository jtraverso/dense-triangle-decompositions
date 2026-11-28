module

public import R10SignedRepair

@[expose] public section

namespace DLP.R10
open Finset

/-- Testing the signed repair with the signs of the edge potentials gives
the global L1 estimate from R10. The logarithms on the faces enter only
through their absolute sum. -/
theorem potential_l1_of_bounded_repair {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (potential : E → ℝ) (g : T → ℝ) (C : ℝ)
    (hg : ∀ t, g t = ∑ e, A e t * potential e)
    (repair : ∀ z : E → ℝ, (∀ e, |z e| ≤ 1) →
      ∃ w : T → ℝ, (∀ t, |w t| ≤ C) ∧ (∀ e, ∑ t, A e t*w t = z e)) :
    (∑ e, |potential e|) ≤ C * ∑ t, |g t| := by
  let z (e : E) : ℝ := if 0 ≤ potential e then 1 else -1
  have hz (e : E) : |z e| ≤ 1 := by dsimp [z]; split <;> norm_num
  have hsign (e : E) : |potential e| = potential e*z e := by
    by_cases he : 0 ≤ potential e
    · simp [z, he, abs_of_nonneg he]
    · simp [z, he, abs_of_neg (lt_of_not_ge he)]
  obtain ⟨w,hw,hload⟩ := repair z hz
  calc
    _ = ∑ e, potential e * (∑ t, A e t*w t) := by simp only [hsign, hload]
    _ = ∑ t, w t*g t := by rw [incidence_pairing A w potential]; simp only [← hg]
    _ ≤ ∑ t, C*|g t| := by
      apply sum_le_sum
      intro t _
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw t) (abs_nonneg _)
    _ = _ := (mul_sum ..).symm

end DLP.R10

#print axioms DLP.R10.potential_l1_of_bounded_repair
