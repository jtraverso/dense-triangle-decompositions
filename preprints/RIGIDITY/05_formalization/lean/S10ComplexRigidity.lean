module

public import S10MixedRigidity
public import S10AllowedFaces

@[expose] public section

/-!
# Mixed rigidity and the S11 lower bound for allowed-face complexes

These endpoints use the original forbidden-face codegree budget. The
allowed triangles annihilate the supplied modulo-four potential; every
nonzero-even triangle is therefore forbidden. No equality between the
allowed face set and the character-zero support is assumed.
-/

namespace DLP.S10ComplexRigidity

open DLP.S11Density DLP.S10PotentialNormalForm DLP.S10AllowedFaces
open DLP.S10MixedRigidity DLP.S2GraphBridge DLP.Structural DLP.S11BoundaryTarget

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The main finite mixed-host theorem, using the forbidden triangles of an
allowed-face complex as the original codegree input. -/
theorem complex_lee_rigidity
    (allowed : V → V → V → Prop)
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hregion : 3 * M + 6 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hzero : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → allowed u v w →
      ell u v + ell u w + ell v w = 0)
    (hmiss : ∀ u v, G.Adj u v → (forbiddenNeighbors G allowed u v).card ≤ M)
    (hwitness : ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      ell u v + ell u w + ell v w = 2) :
    ∃ colour : V → Fin 4, ∃ L : LeeData G colour,
      L.D = D ∧ L.M = M ∧
      ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        ell u v + ell u w + ell v w =
          (leeWeight (colour u) (colour v) : ZMod 4) +
          (leeWeight (colour u) (colour w) : ZMod 4) +
          (leeWeight (colour v) (colour w) : ZMod 4) := by
  exact exists_lee_data_of_actual_potential G D M hD hregion ell hSymm hEven
    (potentialBadNeighbors_card_le_of_forbidden_bound G allowed ell hzero M hmiss) hwitness

theorem complex_necessary_boundary
    (allowed : V → V → V → Prop)
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hregion : 3 * M + 6 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hzero : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → allowed u v w →
      ell u v + ell u w + ell v w = 0)
    (hmiss : ∀ u v, G.Adj u v → (forbiddenNeighbors G allowed u v).card ≤ M)
    (hwitness : ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      ell u v + ell u w + ell v w = 2) :
    Fintype.card V ≤ 2 * D + 4 * M := by
  exact mixed_necessary_boundary G D M hD hregion ell hSymm hEven
    (potentialBadNeighbors_card_le_of_forbidden_bound G allowed ell hzero M hmiss) hwitness

theorem complex_strict_boundary_of_nonzero_target [LinearOrder V]
    (allowed : V → V → V → Prop)
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hregion : 3 * M + 6 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hzero : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → allowed u v w →
      ell u v + ell u w + ell v w = 0)
    (hmiss : ∀ u v, G.Adj u v → (forbiddenNeighbors G allowed u v).card ≤ M)
    (heven : ∀ v : V, Even (G.degree v))
    (hnonzero : graphTarget G ell ≠ 0) :
    Fintype.card V < 2 * D + 4 * M := by
  exact mixed_strict_boundary_of_nonzero_target G D M hD hregion ell hSymm hEven
    (potentialBadNeighbors_card_le_of_forbidden_bound G allowed ell hzero M hmiss) heven hnonzero

/-- S11's original finite lower bound for a specified modular obstruction.
The hypothesis `3 ∣ |E|` is not needed for this direction. The four Lee
classes, the strict mixed region and a nonzero triangle are all derived
internally; none is a premise. -/
theorem complex_integral_lower_bound [LinearOrder V]
    (allowed : V → V → V → Prop)
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hzero : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → allowed u v w →
      ell u v + ell u w + ell v w = 0)
    (hmiss : ∀ u v, G.Adj u v → (forbiddenNeighbors G allowed u v).card ≤ M)
    (heven : ∀ v : V, Even (G.degree v))
    (hnonzero : graphTarget G ell ≠ 0)
    (t r : ℕ) (ht : 19 ≤ t) (hr : 1 ≤ r)
    (hn : Fintype.card V = 4 * t * r) (hbudget : D ≤ 4 * r) :
    (t - 2) * r + 1 ≤ M := by
  exact integral_lower_bound G D M hD ell hSymm hEven
    (potentialBadNeighbors_card_le_of_forbidden_bound G allowed ell hzero M hmiss)
    heven hnonzero t r ht hr hn hbudget

end DLP.S10ComplexRigidity
