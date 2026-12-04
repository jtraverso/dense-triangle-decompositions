/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
-/
module

public import S18ClassBounds
public import S18ClosedDiagonal
public import S10ComplexRigidity

@[expose] public section

/-!
# Quantitative Lee recognition from the original allowed-face complex

The class-size bounds enrich the existing Lee witness. The colouring,
the concrete `LeeData`, the original budgets and the triangle sums all
belong to that same witness; no second recognition or recolouring is used.
The closed missing-degree convention supplies the finite diagonal
corrections recorded in the two quantitative fields. No optimality claim
for these finite constants is made.

The nonzero-target endpoint derives its nonzero triangle from even graph
degrees. Neither endpoint requires equality between the allowed faces
and the zero support of the supplied potential.
-/

namespace DLP.S18QuantitativeRigidity

open DLP.S11Density DLP.S10PotentialNormalForm DLP.S10AllowedFaces
open DLP.S10MixedRigidity DLP.S10ComplexRigidity DLP.S2GraphBridge
open DLP.Structural DLP.S11BoundaryTarget

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One Lee representation of the original potential, with unchanged
budgets and quantitative bounds on those very same four classes. -/
structure QuantitativeLeeData (ell : V → V → ZMod 4) (D M : ℕ) where
  colour : V → Fin 4
  data : LeeData G colour
  D_eq : data.D = D
  M_eq : data.M = M
  triangles : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
    ell u v + ell u w + ell v w =
      (leeWeight (colour u) (colour v) : ZMod 4) +
      (leeWeight (colour u) (colour w) : ZMod 4) +
      (leeWeight (colour v) (colour w) : ZMod 4)
  lower_closed : ∀ i : Fin 4,
    Fintype.card V + 1 ≤ Fintype.card (ColourClass colour i) + 3 * M + 2 * D
  upper_closed : ∀ i : Fin 4,
    Fintype.card (ColourClass colour i) + 2 ≤ M + 2 * D

/-- Enrich a fixed Lee witness, preserving its colouring and `LeeData`
definitionally and its original budgets by the supplied equalities. -/
def quantitativeLeeDataOfLeeData
    (ell : V → V → ZMod 4) (D M : ℕ) (colour : V → Fin 4)
    (L : LeeData G colour) (hLD : L.D = D) (hLM : L.M = M)
    (hSame : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
      ell u v + ell u w + ell v w =
        (leeWeight (colour u) (colour v) : ZMod 4) +
        (leeWeight (colour u) (colour w) : ZMod 4) +
        (leeWeight (colour v) (colour w) : ZMod 4)) :
    QuantitativeLeeData G ell D M where
  colour := colour
  data := L
  D_eq := hLD
  M_eq := hLM
  triangles := hSame
  lower_closed := by
    intro i
    simpa only [hLD, hLM] using
      DLP.S18ClosedDiagonal.all_class_lower_closed G colour L i
  upper_closed := by
    intro i
    simpa only [hLD, hLM] using
      DLP.S18ClosedDiagonal.class_upper_closed G colour L i

section QuantitativeMethods

variable {G} {ell : V → V → ZMod 4} {D M : ℕ}

/-- The uniform coefficient-two bound follows from its finite refinement. -/
theorem QuantitativeLeeData.lower (Q : QuantitativeLeeData G ell D M) (i : Fin 4) :
    Fintype.card V ≤ Fintype.card (ColourClass Q.colour i) + 3 * M + 2 * D := by
  have h := Q.lower_closed i
  omega

/-- The previous class upper bound follows from its finite refinement. -/
theorem QuantitativeLeeData.class_upper (Q : QuantitativeLeeData G ell D M) (i : Fin 4) :
    Fintype.card (ColourClass Q.colour i) ≤ M + 2 * D := by
  have h := Q.upper_closed i
  omega

/-- The original zero-class bound follows from the stronger uniform bound. -/
theorem QuantitativeLeeData.zero_lower (Q : QuantitativeLeeData G ell D M) :
    Fintype.card V ≤ Fintype.card (ColourClass Q.colour 0) + 3 * M + 3 * D := by
  have h := Q.lower 0
  omega

/-- The original positive-class estimate follows for every colour from
the stronger uniform bound, without an extra nonzero-colour premise. -/
theorem QuantitativeLeeData.positive_lower (Q : QuantitativeLeeData G ell D M) (i : Fin 4) :
    3 * Fintype.card V ≤
      3 * Fintype.card (ColourClass Q.colour i) + 9 * M + 10 * D := by
  have h := Q.lower i
  omega

/-- An explicit slack in the original mixed region gives one additional
vertex of margin above four missing-degree budgets in every class. -/
theorem QuantitativeLeeData.class_margin (Q : QuantitativeLeeData G ell D M) (g : ℕ)
    (hmargin : 3 * M + 6 * D + g ≤ Fintype.card V) (i : Fin 4) :
    4 * D + g + 1 ≤ Fintype.card (ColourClass Q.colour i) := by
  have h := Q.lower_closed i
  omega

/-- The strict mixed region puts all four classes strictly above `4D+1`. -/
theorem QuantitativeLeeData.class_strict_margin (Q : QuantitativeLeeData G ell D M)
    (hregion : 3 * M + 6 * D < Fintype.card V) (i : Fin 4) :
    4 * D + 1 < Fintype.card (ColourClass Q.colour i) := by
  have h := Q.lower_closed i
  omega

end QuantitativeMethods

variable [DecidableEq V]

/-- Quantitative recognition from the original potential, forbidden-face
budget and a nonzero-even triangle. The four classes and all their bounds
are conclusions, while `D` and `M` are retained exactly. -/
theorem complex_quantitative_lee_rigidity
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
    Nonempty (QuantitativeLeeData G ell D M) := by
  obtain ⟨colour, L, hLD, hLM, hSame⟩ :=
    complex_lee_rigidity G allowed D M hD hregion ell hSymm hEven hzero hmiss hwitness
  exact ⟨quantitativeLeeDataOfLeeData G ell D M colour L hLD hLM hSame⟩

/-- A nonzero original graph target on an even-degree graph supplies the
triangle witness internally, and hence the same quantitative recognition. -/
theorem complex_quantitative_lee_of_nonzero_target [LinearOrder V]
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
    Nonempty (QuantitativeLeeData G ell D M) := by
  have hwitness := nonzero_target_has_bad_triangle G D hD (by omega)
    ell hEven heven hnonzero
  exact complex_quantitative_lee_rigidity G allowed D M hD hregion ell
    hSymm hEven hzero hmiss hwitness

end DLP.S18QuantitativeRigidity
