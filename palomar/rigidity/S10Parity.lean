module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# The parity normal form and its complement operation

These finite identities are kernel computations, not native evaluation.
Complementing only the vertex parity changes the triangle bit; the edge bit
must be changed simultaneously as below to preserve the original potential.
-/

namespace DLP.S10Parity

def bit4 (p : Bool) : ZMod 4 := if p then 1 else 0

def edgePotential (p q f : Bool) : ZMod 4 := bit4 p + bit4 q + 2 * bit4 f

def triangleBit (p q r f g h : Bool) : Bool :=
  p.xor (q.xor (r.xor (f.xor (g.xor h))))

def complementEdgeBit (p q f : Bool) : Bool := f.xor (p.xor (q.xor true))

/-- The factor-of-two normal form identifies the full triangle sum modulo four. -/
theorem triangle_sum_normal_form : ∀ p q r f g h : Bool,
    edgePotential p q f + edgePotential p r g + edgePotential q r h =
      2 * bit4 (triangleBit p q r f g h) := by decide

/-- Simultaneous complement of vertex parity and edge bits leaves the
original modulo-four edge potential unchanged. -/
theorem complement_preserves_edgePotential : ∀ p q f : Bool,
    edgePotential (!p) (!q) (complementEdgeBit p q f) =
      edgePotential p q f := by decide

theorem complement_involution : ∀ p q f : Bool,
    complementEdgeBit (!p) (!q) (complementEdgeBit p q f) = f := by decide

theorem complement_preserves_triangleBit : ∀ p q r f g h : Bool,
    triangleBit (!p) (!q) (!r)
      (complementEdgeBit p q f) (complementEdgeBit p r g)
      (complementEdgeBit q r h) = triangleBit p q r f g h := by decide

end DLP.S10Parity
