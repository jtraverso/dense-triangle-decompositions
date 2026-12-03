module

public import S11Density
public import S2GraphBridge

@[expose] public section

/-!
# From Lee equality to the target of a triangle-equivalent potential

Edges are enumerated once using the vertex order. Their incidence demand is
proved to be the actual graph degree. The S11 transport theorem therefore
applies to graphs with even degrees, with no auxiliary incidence assumptions.
-/

namespace DLP.S11BoundaryTarget

open scoped BigOperators
open DLP.S11Transport DLP.S11Density DLP.S2GraphBridge DLP.Structural

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One indexed edge for each unordered edge, oriented by the vertex order. -/
abbrev GraphEdge := {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}

def edgeLeft (e : GraphEdge G) : V := e.val.1

def edgeRight (e : GraphEdge G) : V := e.val.2

omit [Fintype V] [DecidableRel G.Adj] in
theorem edge_adj (e : GraphEdge G) : G.Adj (edgeLeft G e) (edgeRight G e) :=
  e.property.2

/-- An indexed-edge sum is the ordinary unordered graph-edge sum. -/
theorem graphEdge_sum {A : Type*} [AddCommMonoid A] (w : V → V → A) :
    (∑ e : GraphEdge G, w (edgeLeft G e) (edgeRight G e)) =
      ∑ u : V, ∑ v : V, if u < v then if G.Adj u v then w u v else 0 else 0 := by
  let s : Finset (V × V) := Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  have hs : ∀ p : V × V, p ∈ s ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
    intro p
    simp [s]
  change (∑ e : GraphEdge G, w e.val.1 e.val.2) = _
  rw [← Finset.sum_subtype s hs (fun p => w p.1 p.2)]
  simp only [s, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hlt : u < v <;> by_cases ha : G.Adj u v <;> simp [hlt, ha]

theorem left_incidence (v : V) :
    (∑ e : GraphEdge G, if edgeLeft G e = v then (1 : ℤ) else 0) =
      ∑ u : V, if v < u ∧ G.Adj v u then (1 : ℤ) else 0 := by
  rw [graphEdge_sum G (fun x _ => if x = v then (1 : ℤ) else 0)]
  have hp (x y : V) :
      (if x < y then if G.Adj x y then if x = v then (1 : ℤ) else 0 else 0 else 0) =
        if x = v then (if v < y ∧ G.Adj v y then 1 else 0) else 0 := by
    by_cases hx : x = v
    · subst x
      by_cases hlt : v < y <;> by_cases ha : G.Adj v y <;> simp [hlt, ha]
    · simp [hx]
  simp_rw [hp]
  simp

theorem right_incidence (v : V) :
    (∑ e : GraphEdge G, if edgeRight G e = v then (1 : ℤ) else 0) =
      ∑ u : V, if u < v ∧ G.Adj v u then (1 : ℤ) else 0 := by
  rw [graphEdge_sum G (fun _ y => if y = v then (1 : ℤ) else 0)]
  rw [Finset.sum_comm]
  have hp (x y : V) :
      (if x < y then if G.Adj x y then if y = v then (1 : ℤ) else 0 else 0 else 0) =
        if y = v then (if x < v ∧ G.Adj v x then 1 else 0) else 0 := by
    by_cases hy : y = v
    · subst y
      by_cases hlt : x < v <;> by_cases ha : G.Adj v x <;>
        simp [hlt, ha, G.adj_comm]
    · simp [hy]
  simp_rw [hp]
  simp

/-- The all-ones demand of this actual edge enumeration has graph degree. -/
theorem graphEdge_signedDegree (v : V) :
    signedDegree (edgeLeft G) (edgeRight G) (fun _ => 1) v = (G.degree v : ℤ) := by
  have hnormal : signedDegree (edgeLeft G) (edgeRight G) (fun _ => 1) v =
      (∑ e : GraphEdge G, if edgeLeft G e = v then (1 : ℤ) else 0) +
        (∑ e : GraphEdge G, if edgeRight G e = v then (1 : ℤ) else 0) := by
    unfold signedDegree
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro e _
      by_cases hv : edgeLeft G e = v <;> simp [hv]
    · apply Finset.sum_congr rfl
      intro e _
      by_cases hv : edgeRight G e = v <;> simp [hv]
  rw [hnormal]
  rw [left_incidence, right_incidence, ← Finset.sum_add_distrib]
  have hp (u : V) :
      (if v < u ∧ G.Adj v u then (1 : ℤ) else 0) +
        (if u < v ∧ G.Adj v u then (1 : ℤ) else 0) =
      if G.Adj v u then 1 else 0 := by
    by_cases ha : G.Adj v u
    · have hne : v ≠ u := G.ne_of_adj ha
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [ha, hlt, not_lt_of_ge (le_of_lt hlt)]
      · simp [ha, hgt, not_lt_of_ge (le_of_lt hgt)]
    · simp [ha]
  simp_rw [hp]
  rw [Finset.sum_boole]
  have hs : (Finset.univ.filter fun u => G.Adj v u) = G.neighborFinset v := by
    ext u
    simp
  rw [hs, G.card_neighborFinset_eq_degree]

/-- Target of a potential over unordered graph edges, each counted once. -/
def graphTarget {A : Type*} [AddCommMonoid A] (w : V → V → A) : A :=
  ∑ e : GraphEdge G, w (edgeLeft G e) (edgeRight G e)

theorem graphTarget_eq_sum {A : Type*} [AddCommMonoid A] (w : V → V → A) :
    graphTarget G w =
      ∑ u : V, ∑ v : V, if u < v then if G.Adj u v then w u v else 0 else 0 :=
  graphEdge_sum G w

/-- The density transport theorem specialized to actual unordered edges. -/
theorem same_triangle_sums_same_graphTarget
    (D : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (heven : ∀ v : V, Even (G.degree v))
    (η θ : V → V → ZMod 4)
    (hSame : ∀ u v x : V, G.Adj u v → G.Adj u x → G.Adj v x →
      η u v + η u x + η v x = θ u v + θ u x + θ v x) :
    graphTarget G η = graphTarget G θ := by
  have hi (v : V) : Even (signedDegree (edgeLeft G) (edgeRight G) (fun _ => 1) v) := by
    rw [graphEdge_signedDegree]
    exact (Int.even_coe_nat _).mpr (heven v)
  have hh := same_triangle_sums_same_evenDemand_of_closedMissing_bound G D hD hdense
    η θ hSame (edgeLeft G) (edgeRight G) (edge_adj G) (fun _ => 1) hi
  simpa only [Int.cast_one, mul_one, graphTarget] using hh

variable (colour : V → Fin 4)

omit [LinearOrder V] in
theorem lee_classes_dense (h : LeeData G colour) : 4 * h.D < Fintype.card V := by
  have hs : (∑ i : Fin 4, Fintype.card (ColourClass colour i)) = Fintype.card V := by
    simpa using Fintype.sum_fiberwise colour (fun _ : V => (1 : ℕ))
  have h0 := h.large 0
  have h1 := h.large 1
  have h2 := h.large 2
  have h3 := h.large 3
  norm_num [Fin.sum_univ_succ] at hs
  change Fintype.card (ColourClass colour 0) +
    (Fintype.card (ColourClass colour 1) +
      (Fintype.card (ColourClass colour 2) + Fintype.card (ColourClass colour 3))) =
        Fintype.card V at hs
  omega

/-- The canonical potential is cast only after the integer unordered sum. -/
theorem canonical_graphTarget :
    graphTarget G (fun u v => (leeWeight (colour u) (colour v) : ZMod 4)) =
      (leeTarget G colour : ZMod 4) := by
  rw [graphTarget_eq_sum]
  unfold leeTarget
  push_cast
  rfl

/-- At Lee equality, any potential with the canonical triangle sums has zero
target on a graph of even degrees. This assumes neither its target nor
uniform colour degrees or edge counts. -/
theorem lee_boundary_target_zero
    (h : LeeBoundaryData G colour)
    (heven : ∀ v : V, Even (G.degree v))
    (η : V → V → ZMod 4)
    (hSame : ∀ u v x : V, G.Adj u v → G.Adj u x → G.Adj v x →
      η u v + η u x + η v x =
        (leeWeight (colour u) (colour v) : ZMod 4) +
        (leeWeight (colour u) (colour x) : ZMod 4) +
        (leeWeight (colour v) (colour x) : ZMod 4)) :
    graphTarget G η = 0 := by
  have hD : ∀ u : V, (closedMissing G u).card ≤ h.D := h.missing
  have hh := same_triangle_sums_same_graphTarget G h.D hD
    (lee_classes_dense G colour h.toLeeData) heven η
    (fun u v => (leeWeight (colour u) (colour v) : ZMod 4)) hSame
  rw [hh, canonical_graphTarget]
  exact leeTarget_mod_four G colour h

/-- A nonzero target makes the mixed Lee inequality strict. The equality
case is excluded by graph-degree parity and triangle-sum transport. -/
theorem mixed_boundary_strict_of_nonzero_target
    (h : LeeData G colour)
    (heven : ∀ v : V, Even (G.degree v))
    (η : V → V → ZMod 4)
    (hSame : ∀ u v x : V, G.Adj u v → G.Adj u x → G.Adj v x →
      η u v + η u x + η v x =
        (leeWeight (colour u) (colour v) : ZMod 4) +
        (leeWeight (colour u) (colour x) : ZMod 4) +
        (leeWeight (colour v) (colour x) : ZMod 4))
    (hnonzero : graphTarget G η ≠ 0) :
    Fintype.card V < 2 * h.D + 4 * h.M := by
  have hle := necessary_mixed_boundary G colour h
  by_contra hn
  have heq : 2 * h.D + 4 * h.M = Fintype.card V := by omega
  let hb : LeeBoundaryData G colour := { toLeeData := h, boundary := heq }
  exact hnonzero (lee_boundary_target_zero G colour hb heven η hSame)

/-- The integral `+1` lower bound in the Lee-recognized setting. Recognition
is recorded precisely by the colour-completion hypotheses and triangle sums. -/
theorem lee_recognized_integral_lower_bound
    (h : LeeData G colour)
    (heven : ∀ v : V, Even (G.degree v))
    (η : V → V → ZMod 4)
    (hSame : ∀ u v x : V, G.Adj u v → G.Adj u x → G.Adj v x →
      η u v + η u x + η v x =
        (leeWeight (colour u) (colour v) : ZMod 4) +
        (leeWeight (colour u) (colour x) : ZMod 4) +
        (leeWeight (colour v) (colour x) : ZMod 4))
    (hnonzero : graphTarget G η ≠ 0)
    (t r : ℕ) (ht : 2 ≤ t)
    (hn : Fintype.card V = 4 * t * r) (hD : h.D ≤ 4 * r) :
    (t - 2) * r + 1 ≤ h.M := by
  have hs := mixed_boundary_strict_of_nonzero_target G colour h heven η hSame hnonzero
  have hprod : (t - 2 + 2) * r = t * r :=
    congrArg (fun k : ℕ => k * r) (Nat.sub_add_cancel ht)
  nlinarith

end DLP.S11BoundaryTarget
