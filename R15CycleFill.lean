module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace DLP.Round15

variable {V : Type*}

/-- Evaluate the mod-two boundary of an ordinary triangle by its three edges. -/
def triangleBoundary (w : V → V → ZMod 2) (a b c : V) : ZMod 2 :=
  w a b + w b c + w c a

/-- The four cones from a common neighbour fill the four-cycle modulo two. -/
theorem four_cycle_cone (w : V → V → ZMod 2) (hs : ∀ a b, w a b = w b a)
    (x a b c d : V) :
    triangleBoundary w x a b + triangleBoundary w x b c +
      triangleBoundary w x c d + triangleBoundary w x d a =
        w a b + w b c + w c d + w d a := by
  unfold triangleBoundary
  rw [hs b x, hs c x, hs d x, hs a x]
  calc
    _ = w a b + w b c + w c d + w d a + 2 * (w x a + w x b + w x c + w x d) := by ring
    _ = _ := by simp [show (2 : ZMod 2) = 0 by decide]

/-- Three triangles replace the first three sides of a five-cycle by a
two-edge path. Four further triangles fill the remaining four-cycle. -/
theorem five_cycle_fill (w : V → V → ZMod 2) (hs : ∀ a b, w a b = w b a)
    (x y a b c d e : V) :
    (triangleBoundary w x a b + triangleBoundary w x b c + triangleBoundary w x c d) +
      (triangleBoundary w y a x + triangleBoundary w y x d +
        triangleBoundary w y d e + triangleBoundary w y e a) =
      w a b + w b c + w c d + w d e + w e a := by
  rw [four_cycle_cone w hs y a x d e]
  unfold triangleBoundary
  rw [hs b x, hs c x, hs d x, hs a x]
  calc
    _ = w a b + w b c + w c d + w d e + w e a +
        2 * (w x a + w x b + w x c + w x d) := by ring
    _ = _ := by simp [show (2 : ZMod 2) = 0 by decide]

end DLP.Round15

#print axioms DLP.Round15.four_cycle_cone
#print axioms DLP.Round15.five_cycle_fill
