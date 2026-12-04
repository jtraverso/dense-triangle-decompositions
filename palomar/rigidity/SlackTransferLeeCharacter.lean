module

public import LeeLift
public import DLP.Trades
public import RequestProject.TypedTriangle.LinkRobust

@[expose] public section

open DLP Finset TypedTriangle
open scoped Classical BigOperators

noncomputable section

namespace DLP.PaperC.SlackTransfer.LeeFamily

def leeWeight (a b : LeeColor) : ZMod 4 :=
  if a = 0 then
    if b = 0 then 2 else -1
  else if b = 0 then -1
  else if a = b then 0 else 2

theorem leeWeight_symm (a b : LeeColor) : leeWeight a b = leeWeight b a := by
  revert a b
  decide

theorem leeWeight_triangle (a b c : LeeColor) :
    leeWeight a b + leeWeight a c + leeWeight b c = if a + b + c = 0 then 2 else 0 := by
  revert a b c
  decide

variable {V : Type*} [Fintype V]

def leeEdgeWeight (c : V → LeeColor) : Sym2 V → ZMod 4 :=
  Sym2.lift ⟨fun x y => leeWeight (c x) (c y), fun x y => leeWeight_symm (c x) (c y)⟩

def leeCharacter (c : V → LeeColor) : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4 where
  toFun x := ∑ e, x e • leeEdgeWeight c e
  map_add' x y := by simp [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a x := by
    change ∑ e, (a * x e) • leeEdgeWeight c e = a • ∑ e, x e • leeEdgeWeight c e
    simp [mul_smul, smul_sum]

theorem leeCharacter_edge (c : V → LeeColor) (x y : V) :
    leeCharacter c (Trades.edgeVector x y) = leeWeight (c x) (c y) := by
  change (∑ e, Trades.edgeVector x y e • leeEdgeWeight c e) = _
  rw [sum_eq_single s(x, y)]
  · simp [Trades.edgeVector, ind, leeEdgeWeight]
  · intro e _ he
    simp [Trades.edgeVector, ind, he]
  · simp

theorem leeCharacter_triangle (c : V → LeeColor) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    leeCharacter c (Trades.triangleVector x y z) = if c x + c y + c z = 0 then 2 else 0 := by
  rw [Trades.triangleVector_eq hxy hxz hyz, map_add, map_add,
    leeCharacter_edge, leeCharacter_edge, leeCharacter_edge, leeWeight_triangle]

/-- Summing a complete (or partial) physical triangle decomposition
has even Lee charge, regardless of which color triples it uses. -/
theorem leeCharacter_even_of_decomposition {I : Type*} {H : Host V I} {F : Set (Multiset I)}
    {J : Finset (Sym2 V)} {D : Finset (Finset V)}
    (hD : IsDecomposition H F J D) (c : V → LeeColor) :
    leeCharacter c (ind J) = 0 ∨ leeCharacter c (ind J) = 2 := by
  have h : (2 : ℤ) • leeCharacter c (ind J) = 0 := by
    rw [ind_eq_sum_of_decomposition hD, map_sum, smul_sum]
    apply sum_eq_zero
    intro T hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp (hD.1 T hT).1
    change (2 : ℤ) • leeCharacter c (Trades.triangleVector x y z) = 0
    rw [leeCharacter_triangle c hxy hxz hyz]
    split <;> decide
  exact (show ∀ q : ZMod 4, (2 : ℤ) • q = 0 → q = 0 ∨ q = 2 by decide) _ h

#print axioms leeCharacter_triangle
#print axioms leeCharacter_even_of_decomposition

end DLP.PaperC.SlackTransfer.LeeFamily
