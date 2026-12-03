module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DLP.PaperC

/-- A row that disagrees on very few pairs of a dense bipartite block
is almost empty on both sides or almost full on both sides. -/
theorem block_row_agreement
    (a b τ : ℚ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hτ : τ ≤ 1 / 4) (herror : a * (1 - b) + b * (1 - a) ≤ τ) :
    (a ≤ 2 * τ ∧ b ≤ 2 * τ) ∨ (1 - a ≤ 2 * τ ∧ 1 - b ≤ 2 * τ) := by
  have small (u v : ℚ) (hu : 0 ≤ u) (huh : u ≤ 1 / 2)
      (hv : 0 ≤ v) (hvone : v ≤ 1)
      (he : u * (1 - v) + v * (1 - u) ≤ τ) :
      u ≤ 2 * τ ∧ v ≤ 2 * τ := by
    have hvh : v ≤ 2 * τ := by
      nlinarith [mul_nonneg hu (sub_nonneg.mpr hvone),
        mul_nonneg hv (show 0 ≤ 1 / 2 - u by linarith)]
    refine ⟨?_, hvh⟩
    have huh' : u ≤ 1 := by linarith
    nlinarith [mul_nonneg hv (sub_nonneg.mpr huh'),
      mul_nonneg hu (show 0 ≤ 1 / 2 - v by linarith)]
  by_cases hhalf : a ≤ 1 / 2
  · exact Or.inl (small a b ha hhalf hb hb' herror)
  · apply Or.inr
    have hflip :
        (1 - a) * (1 - (1 - b)) + (1 - b) * (1 - (1 - a)) ≤ τ := by
      linarith only [herror, show
        (1 - a) * (1 - (1 - b)) + (1 - b) * (1 - (1 - a)) =
          a * (1 - b) + b * (1 - a) by ring]
    exact small (1 - a) (1 - b) (by linarith) (by linarith) (by linarith) (by linarith) hflip

#print axioms block_row_agreement

end DLP.PaperC
