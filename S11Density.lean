module

public import S11Transport

@[expose] public section

/-!
# Finite density adapter for the S11 target-transfer theorem

The closed missing degree counts the vertex itself. This module derives the
common-neighbour input of `S11Transport` from the concrete finite inequality
`4 * D < Fintype.card V` and a closed missing-degree bound at every vertex.
-/

namespace DLP.S11Density

open DLP.S11Transport
open scoped BigOperators

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Closed non-neighbours, including the vertex itself in a simple graph. -/
def closedMissing (u : V) : Finset V :=
  Finset.univ.filter (fun v => ¬ G.Adj u v)

@[simp] theorem mem_closedMissing (u v : V) :
    v ∈ closedMissing G u ↔ ¬ G.Adj u v := by
  simp [closedMissing]

@[simp] theorem self_mem_closedMissing (u : V) :
    u ∈ closedMissing G u := by
  simp

/-- A union bound on four closed missing neighbourhoods supplies a common
neighbour for any four vertices, including repeated vertices. -/
theorem commonNeighbourFour_of_closedMissing_bound
    (D : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V) : CommonNeighbourFour G := by
  classical
  intro a b c d
  let bad := ((closedMissing G a ∪ closedMissing G b) ∪
    closedMissing G c) ∪ closedMissing G d
  have hbad : bad.card ≤ 4 * D := by
    have h₁ := Finset.card_union_le (closedMissing G a) (closedMissing G b)
    have h₂ := Finset.card_union_le
      (closedMissing G a ∪ closedMissing G b) (closedMissing G c)
    have h₃ := Finset.card_union_le
      ((closedMissing G a ∪ closedMissing G b) ∪ closedMissing G c)
      (closedMissing G d)
    have ha := hD a
    have hb := hD b
    have hc := hD c
    have hd := hD d
    dsimp [bad]
    omega
  have hlt : bad.card < (Finset.univ : Finset V).card := by
    simpa using lt_of_le_of_lt hbad hdense
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hw' : ((G.Adj a w ∧ G.Adj b w) ∧ G.Adj c w) ∧ G.Adj d w := by
    simpa only [bad, Finset.mem_union, mem_closedMissing, not_or,
      not_not] using hw
  exact ⟨w, hw'.1.1.1, hw'.1.1.2, hw'.1.2, hw'.2⟩

/-- S11.T with its original finite density hypothesis. -/
theorem triangleZero_eq_twice_cut_of_closedMissing_bound
    (D : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (η : V → V → ZMod 4) (hT : TriangleZero G η) :
    ∃ z : V → Fin 2, ∀ u v : V, G.Adj u v →
      η u v = 2 * ((z u).val + (z v).val : ZMod 4) := by
  have hpos : 0 < Fintype.card V := by omega
  let : Nonempty V := Fintype.card_pos_iff.mp hpos
  exact triangleZero_eq_twice_cut
    (commonNeighbourFour_of_closedMissing_bound G D hD hdense) η hT

/-- The finite density version annihilates arbitrary integer edge demands
whose signed degrees are even. -/
theorem triangleZero_annihilates_evenDemand_of_closedMissing_bound
    {E : Type*} [Fintype E]
    (D : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (η : V → V → ZMod 4) (hT : TriangleZero G η)
    (left right : E → V) (hEdges : ∀ e, G.Adj (left e) (right e))
    (w : E → ℤ) (heven : ∀ v, Even (signedDegree left right w v)) :
    (∑ e, η (left e) (right e) * (w e : ZMod 4)) = 0 := by
  have hpos : 0 < Fintype.card V := by omega
  let : Nonempty V := Fintype.card_pos_iff.mp hpos
  exact triangleZero_annihilates_evenDemand
    (commonNeighbourFour_of_closedMissing_bound G D hD hdense)
    η hT left right hEdges w heven

/-- Equal triangle sums imply equal target values, with the original explicit
closed missing-degree hypothesis rather than an abstract common-neighbour input. -/
theorem same_triangle_sums_same_evenDemand_of_closedMissing_bound
    {E : Type*} [Fintype E]
    (D : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (η θ : V → V → ZMod 4)
    (hSame : ∀ u v x : V, G.Adj u v → G.Adj u x → G.Adj v x →
      η u v + η u x + η v x = θ u v + θ u x + θ v x)
    (left right : E → V) (hEdges : ∀ e, G.Adj (left e) (right e))
    (w : E → ℤ) (heven : ∀ v, Even (signedDegree left right w v)) :
    (∑ e, η (left e) (right e) * (w e : ZMod 4)) =
      ∑ e, θ (left e) (right e) * (w e : ZMod 4) := by
  have hpos : 0 < Fintype.card V := by omega
  let : Nonempty V := Fintype.card_pos_iff.mp hpos
  exact same_triangle_sums_same_evenDemand
    (commonNeighbourFour_of_closedMissing_bound G D hD hdense)
    η θ hSame left right hEdges w heven

end DLP.S11Density
