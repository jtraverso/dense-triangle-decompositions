/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
-/
module

public import S11Density
public import S10Parity
public import S10FractionalCover

@[expose] public section

/-!
# S10: a binary normal form from the actual graph potential

The input is a modulo-four edge potential whose sum on every actual graph
triangle is even, together with the closed missing-degree bound `4 * D < n`.
Applying S11's already proved cut theorem to twice this potential constructs
the vertex parity.  Its even edge remainder then constructs the binary signs.

Values of the binary signs on missing pairs are set to `false` only to give a
total function. No equation for the original potential on those pairs, nor
any bound on the resulting ideal row loads, is asserted here.
-/

namespace DLP.S10PotentialNormalForm

open DLP.S11Transport DLP.S11Density DLP.S10Parity

variable {V : Type*} (G : SimpleGraph V)

/-- Even triangle sums, expressed internally in `ZMod 4`. -/
def TriangleEven (ell : V → V → ZMod 4) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
    2 * (ell u v + ell u w + ell v w) = 0

/-- Doubling a triangle-even potential supplies exactly S11's input. -/
theorem doubled_triangleZero (ell : V → V → ZMod 4)
    (hEven : TriangleEven G ell) :
    TriangleZero G (fun u v => 2 * ell u v) := by
  intro u v w huv huw hvw
  simpa only [mul_add] using hEven u v w huv huw hvw

/-- The binary choices in S11 and S10 represent the same modulo-four value. -/
theorem fin2_bool_lift : ∀ z : Fin 2,
    bit4 (decide (z.val = 1)) = (z.val : ZMod 4) := by decide

/-- An edge remainder of even parity is represented by its unique Boolean
half. This is a sixteen-case kernel computation. -/
theorem binary_remainder_lift : ∀ x : ZMod 4, ∀ p q : Bool,
    2 * x = 2 * (bit4 p + bit4 q) →
      x = edgePotential p q (decide (x - bit4 p - bit4 q = 2)) := by decide

variable [DecidableRel G.Adj]

/-- Explicit binary remainder on actual edges, with a fixed value elsewhere. -/
def edgeRemainder (ell : V → V → ZMod 4) (p : V → Bool) (u v : V) : Bool :=
  if G.Adj u v then decide (ell u v - bit4 (p u) - bit4 (p v) = 2) else false

theorem edgeRemainder_diagonal (ell : V → V → ZMod 4) (p : V → Bool) (u : V) :
    edgeRemainder G ell p u u = false := by
  simp [edgeRemainder]

/-- Symmetry is inherited from the actual edge potential; absent pairs cause
no extra compatibility condition. -/
theorem edgeRemainder_symmetric (ell : V → V → ZMod 4) (p : V → Bool)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u) (u v : V) :
    edgeRemainder G ell p u v = edgeRemainder G ell p v u := by
  by_cases huv : G.Adj u v
  · have hvu := huv.symm
    simp only [edgeRemainder, huv, hvu, ite_true]
    rw [hSymm u v huv]
    congr 2
    ring
  · have hvu : ¬ G.Adj v u := fun h => huv h.symm
    simp [edgeRemainder, huv, hvu]

variable [Fintype V]

/-- The actual graph density and triangle-evenness construct vertex parity,
without assuming that the input parity is already a cut. -/
theorem exists_parity_cut_of_closedMissing_bound
    (D : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (ell : V → V → ZMod 4) (hEven : TriangleEven G ell) :
    ∃ p : V → Bool, ∀ u v, G.Adj u v →
      2 * ell u v = 2 * (bit4 (p u) + bit4 (p v)) := by
  obtain ⟨z, hz⟩ := triangleZero_eq_twice_cut_of_closedMissing_bound
    G D hD hdense (fun u v => 2 * ell u v) (doubled_triangleZero G ell hEven)
  refine ⟨fun v => decide ((z v).val = 1), ?_⟩
  intro u v huv
  simpa only [fin2_bool_lift] using hz u v huv

/-- Construct the binary normal form on every actual graph edge. -/
theorem exists_normal_form_of_closedMissing_bound
    (D : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (ell : V → V → ZMod 4) (hEven : TriangleEven G ell) :
    ∃ p : V → Bool, ∀ u v, G.Adj u v →
      ell u v = edgePotential (p u) (p v) (edgeRemainder G ell p u v) := by
  obtain ⟨p, hp⟩ := exists_parity_cut_of_closedMissing_bound G D hD hdense ell hEven
  refine ⟨p, ?_⟩
  intro u v huv
  simp only [edgeRemainder, huv, ite_true]
  exact binary_remainder_lift (ell u v) (p u) (p v) (hp u v huv)

/-- The symmetric binary sign matrix and parity are conclusions of the graph
hypotheses. Normal-form equations are required only on present edges. -/
theorem exists_symmetric_normal_form_of_closedMissing_bound
    (D : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell) :
    ∃ (p : V → Bool) (f : V → V → Bool),
      (∀ u v, f u v = f v u) ∧ (∀ u, f u u = false) ∧
      (∀ u v, ¬ G.Adj u v → f u v = false) ∧
      ∀ u v, G.Adj u v → ell u v = edgePotential (p u) (p v) (f u v) := by
  obtain ⟨p, hp⟩ := exists_normal_form_of_closedMissing_bound G D hD hdense ell hEven
  exact ⟨p, edgeRemainder G ell p, edgeRemainder_symmetric G ell p hSymm,
    edgeRemainder_diagonal G ell p,
    fun u v huv => by simp [edgeRemainder, huv], hp⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- The binary normal form identifies triangle sums on precisely the actual
triangles of the host. -/
theorem triangle_sum_of_normal_form
    (ell : V → V → ZMod 4) (p : V → Bool) (f : V → V → Bool)
    (hForm : ∀ u v, G.Adj u v → ell u v = edgePotential (p u) (p v) (f u v))
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    ell u v + ell u w + ell v w =
      2 * bit4 (DLP.S10Parity.triangleBit (p u) (p v) (p w) (f u v) (f u w) (f v w)) := by
  rw [hForm u v huv, hForm u w huw, hForm v w hvw]
  exact triangle_sum_normal_form _ _ _ _ _ _

/-- The two existing S10 interfaces use the same bit, with their arguments
listed in different orders. -/
theorem parity_triangleBit_eq_fractional_triangleBit : ∀ p q r f g h : Bool,
    DLP.S10Parity.triangleBit p q r f g h =
      DLP.S10FractionalCover.triangleBit f g h p q r := by decide

omit [Fintype V] [DecidableRel G.Adj] in
/-- A triangle has potential sum two exactly when its ideal S10 bad row is
one. This statement is restricted to present graph triangles. -/
theorem triangle_sum_two_iff_signedRow_one
    (ell : V → V → ZMod 4) (p : V → Bool) (f : V → V → Bool)
    (hForm : ∀ u v, G.Adj u v → ell u v = edgePotential (p u) (p v) (f u v))
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    ell u v + ell u w + ell v w = 2 ↔
      DLP.S10FractionalCover.signedRow f p u v w = 1 := by
  rw [triangle_sum_of_normal_form G ell p f hForm u v w huv huw hvw,
    parity_triangleBit_eq_fractional_triangleBit]
  unfold DLP.S10FractionalCover.signedRow
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  cases DLP.S10FractionalCover.triangleBit (f u v) (f u w) (f v w) (p u) (p v) (p w) <;>
    norm_num [bit4, DLP.S10FractionalCover.bit, h02]

end DLP.S10PotentialNormalForm
