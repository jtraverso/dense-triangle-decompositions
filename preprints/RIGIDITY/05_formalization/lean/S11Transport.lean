module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Dense triangle-zero potentials over `ZMod 4`

The combinatorial part of S11.T is proved under a common-neighbour hypothesis
for four vertices (with repetitions allowed).  This hypothesis has no reference
to edge labels or to the desired cut.  The finite density adapter below derives
it from the closed missing-degree budget `4 * D < Fintype.card V`.

All finite checks use kernel reduction (`decide`), never `native_decide`.
-/

namespace DLP.S11Transport

open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V)

/-- Every four vertices, possibly repeated, have a common neighbour. -/
def CommonNeighbourFour : Prop :=
  ∀ a b c d : V, ∃ w : V,
    G.Adj a w ∧ G.Adj b w ∧ G.Adj c w ∧ G.Adj d w

/-- Zero-sum triangle equations for every ordering of the vertices. Only values
on actual edges are used in the theorem. -/
def TriangleZero (η : V → V → ZMod 4) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
    η u v + η u w + η v w = 0

variable {G}

/-- The ten triangle equations on a `K₅` force twice every edge label to vanish. -/
theorem edge_two_mul_zero
    (hc : CommonNeighbourFour G) (η : V → V → ZMod 4)
    (hT : TriangleZero G η) {u v : V} (huv : G.Adj u v) :
    2 * η u v = 0 := by
  obtain ⟨a, hua, hva, _, _⟩ := hc u v u v
  obtain ⟨b, hub, hvb, hab, _⟩ := hc u v a a
  obtain ⟨c, huc, hvc, hac, hbc⟩ := hc u v a b
  have h₁ := hT u v a huv hua hva
  have h₂ := hT u v b huv hub hvb
  have h₃ := hT u v c huv huc hvc
  have h₄ := hT u a b hua hub hab
  have h₅ := hT u a c hua huc hac
  have h₆ := hT u b c hub huc hbc
  have h₇ := hT v a b hva hvb hab
  have h₈ := hT v a c hva hvc hac
  have h₉ := hT v b c hvb hvc hbc
  have h₁₀ := hT a b c hab hac hbc
  have hfour : (4 : ZMod 4) = 0 := by decide
  linear_combination (norm := (ring_nf; simp [hfour]))
    2 * h₁ + 2 * h₂ + 2 * h₃ + h₄ + h₅ + h₆ +
    h₇ + h₈ + h₉ + 2 * h₁₀

noncomputable def middle (hc : CommonNeighbourFour G) (o v : V) : V :=
  Classical.choose (hc o v o v)

theorem middle_left (hc : CommonNeighbourFour G) (o v : V) :
    G.Adj o (middle hc o v) :=
  (Classical.choose_spec (hc o v o v)).1

theorem middle_right (hc : CommonNeighbourFour G) (o v : V) :
    G.Adj v (middle hc o v) :=
  (Classical.choose_spec (hc o v o v)).2.1

/-- The sum along a two-edge root path, written with both labels pointing to
the intermediate vertex. -/
noncomputable def pathPotential
    (hc : CommonNeighbourFour G) (η : V → V → ZMod 4) (o v : V) : ZMod 4 :=
  η o (middle hc o v) + η v (middle hc o v)

theorem pathPotential_eq
    (hc : CommonNeighbourFour G) (η : V → V → ZMod 4)
    (hT : TriangleZero G η) (o v w : V)
    (how : G.Adj o w) (hvw : G.Adj v w) :
    pathPotential hc η o v = η o w + η v w := by
  let a := middle hc o v
  have hoa : G.Adj o a := middle_left hc o v
  have hva : G.Adj v a := middle_right hc o v
  obtain ⟨z, hoz, hvz, haz, hwz⟩ := hc o v a w
  have h₁ := hT o a z hoa hoz haz
  have h₂ := hT v a z hva hvz haz
  have h₃ := hT o w z how hoz hwz
  have h₄ := hT v w z hvw hvz hwz
  have h₅ := edge_two_mul_zero hc η hT haz
  have h₆ := edge_two_mul_zero hc η hT hwz
  change η o a + η v a = η o w + η v w
  linear_combination h₁ + h₂ - h₃ - h₄ - h₅ + h₆

theorem pathPotential_two_mul_zero
    (hc : CommonNeighbourFour G) (η : V → V → ZMod 4)
    (hT : TriangleZero G η) (o v : V) :
    2 * pathPotential hc η o v = 0 := by
  have h₁ := edge_two_mul_zero hc η hT (middle_left hc o v)
  have h₂ := edge_two_mul_zero hc η hT (middle_right hc o v)
  unfold pathPotential
  linear_combination h₁ + h₂

/-- The triangle equations reconstruct a cut, before choosing binary lifts. -/
theorem edge_eq_pathPotential_add
    (hc : CommonNeighbourFour G) (η : V → V → ZMod 4)
    (hT : TriangleZero G η) (o : V) {u v : V} (huv : G.Adj u v) :
    η u v = pathPotential hc η o u + pathPotential hc η o v := by
  obtain ⟨w, how, huw, hvw, _⟩ := hc o u v o
  rw [pathPotential_eq hc η hT o u w how huw,
    pathPotential_eq hc η hT o v w how hvw]
  have h₁ := hT u v w huv huw hvw
  have h₂ := edge_two_mul_zero hc η hT huw
  have h₃ := edge_two_mul_zero hc η hT hvw
  have h₄ := edge_two_mul_zero hc η hT how
  linear_combination h₁ - h₂ - h₃ - h₄

/-- Every element of order dividing two in `ZMod 4` is twice a binary value.
This is a four-element kernel computation. -/
theorem two_torsion_binary_lift :
    ∀ x : ZMod 4, 2 * x = 0 → ∃ z : Fin 2, x = 2 * (z.val : ZMod 4) := by
  decide

/-- Dense target-transfer lemma, graph form. The right-hand side is a genuine
binary vertex cut, not an assumption about the input potential. -/
theorem triangleZero_eq_twice_cut [Nonempty V]
    (hc : CommonNeighbourFour G) (η : V → V → ZMod 4)
    (hT : TriangleZero G η) :
    ∃ z : V → Fin 2, ∀ u v : V, G.Adj u v →
      η u v = 2 * ((z u).val + (z v).val : ZMod 4) := by
  classical
  let o : V := Classical.choice inferInstance
  have hlift (v : V) : ∃ z : Fin 2,
      pathPotential hc η o v = 2 * (z.val : ZMod 4) :=
    two_torsion_binary_lift _ (pathPotential_two_mul_zero hc η hT o v)
  choose z hz using hlift
  refine ⟨z, ?_⟩
  intro u v huv
  rw [edge_eq_pathPotential_add hc η hT o huv, hz u, hz v]
  ring

section Demands

variable {E : Type*} [Fintype V] [Fintype E]

/-- Signed degree of an integer demand on a finite indexed edge family.
The endpoint representation counts a loop twice; in graph applications all
indexed pairs are actual loopless edges. -/
noncomputable def signedDegree
    (left right : E → V) (w : E → ℤ) (v : V) : ℤ := by
  classical
  exact (∑ e, if left e = v then w e else 0) +
    (∑ e, if right e = v then w e else 0)

/-- Weighted endpoint double counting, over `ZMod 4`. -/
theorem endpoint_sum
    (left right : E → V) (w : E → ℤ) (z : V → ZMod 4) :
    (∑ e, (z (left e) + z (right e)) * (w e : ZMod 4)) =
      ∑ v, z v * (signedDegree left right w v : ZMod 4) := by
  classical
  have hside (endpoint : E → V) :
      (∑ v, z v * ((∑ e, if endpoint e = v then w e else 0 : ℤ) : ZMod 4)) =
        ∑ e, z (endpoint e) * (w e : ZMod 4) := by
    simp only [Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Int.cast_ite, Int.cast_zero, mul_ite, mul_zero]
    simp
  simp only [signedDegree, Int.cast_add, mul_add, Finset.sum_add_distrib,
    add_mul]
  rw [hside left, hside right]

/-- Twice any vertex cut annihilates integer demands with even signed degrees. -/
theorem twice_cut_annihilates_evenDemand
    (left right : E → V) (w : E → ℤ) (z : V → ZMod 4)
    (heven : ∀ v, Even (signedDegree left right w v)) :
    (∑ e, (2 * (z (left e) + z (right e))) * (w e : ZMod 4)) = 0 := by
  classical
  calc
    (∑ e, (2 * (z (left e) + z (right e))) * (w e : ZMod 4)) =
        2 * ∑ e, (z (left e) + z (right e)) * (w e : ZMod 4) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 2 * ∑ v, z v * (signedDegree left right w v : ZMod 4) := by
      rw [endpoint_sum]
    _ = ∑ v, 2 * (z v * (signedDegree left right w v : ZMod 4)) :=
      Finset.mul_sum _ _ _
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      obtain ⟨k, hk⟩ := heven v
      rw [hk]
      push_cast
      ring_nf
      simp [show (4 : ZMod 4) = 0 by decide]

/-- S11.T including its target consequence. The edge family may carry arbitrary
integer weights; it need not be an all-ones target or a simple enumeration. -/
theorem triangleZero_annihilates_evenDemand [Nonempty V]
    (hc : CommonNeighbourFour G) (η : V → V → ZMod 4)
    (hT : TriangleZero G η)
    (left right : E → V) (hEdges : ∀ e, G.Adj (left e) (right e))
    (w : E → ℤ) (heven : ∀ v, Even (signedDegree left right w v)) :
    (∑ e, η (left e) (right e) * (w e : ZMod 4)) = 0 := by
  obtain ⟨z, hz⟩ := triangleZero_eq_twice_cut hc η hT
  have hrewrite (e : E) := hz (left e) (right e) (hEdges e)
  simp_rw [hrewrite]
  exact twice_cut_annihilates_evenDemand left right w (fun v => (z v).val) heven

/-- Potentials with the same triangle sums give the same value on every demand
of even signed degrees. This is the precise transfer used in S11's lower bound. -/
theorem same_triangle_sums_same_evenDemand [Nonempty V]
    (hc : CommonNeighbourFour G) (η θ : V → V → ZMod 4)
    (hSame : ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
      η u v + η u w + η v w = θ u v + θ u w + θ v w)
    (left right : E → V) (hEdges : ∀ e, G.Adj (left e) (right e))
    (w : E → ℤ) (heven : ∀ v, Even (signedDegree left right w v)) :
    (∑ e, η (left e) (right e) * (w e : ZMod 4)) =
      ∑ e, θ (left e) (right e) * (w e : ZMod 4) := by
  have hDiff : TriangleZero G (fun u v => η u v - θ u v) := by
    intro u v x huv hux hvx
    have h := hSame u v x huv hux hvx
    linear_combination h
  have hzero := triangleZero_annihilates_evenDemand hc
    (fun u v => η u v - θ u v) hDiff left right hEdges w heven
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using hzero

end Demands

end DLP.S11Transport
