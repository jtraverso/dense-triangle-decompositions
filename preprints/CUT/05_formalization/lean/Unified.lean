import Below
import DLP.Imported.Farkas
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walks.Maps
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PartitionedTriangleAbsorption.OnePartDivisibility
import PartitionedTriangleAbsorption.ReturnedBridge
import PartitionedTriangleAbsorption.ReturnedDivisibility
import RequestProject.FracStab.GlobalCore
import RequestProject.Fractional.Perturb
import RequestProject.NW18.Sampling.Counts
import RequestProject.NW18.Sampling.Hybrid
import RequestProject.NW18.Sampling.MaxCut
import RequestProject.NW18.Sampling.SetCount
import RequestProject.NW18.Stab4
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Fractional Nash-Williams via Farkas (Theorem 1.4)

Combining the dual statement `covered_sum_nonneg` (Conjecture 4.5 under `δ ≥ 3n/4`) with
Farkas' lemma gives a fractional triangle decomposition.
-/

namespace NashWilliams.Frac
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma triangle_ordered_sum (y : V × V → ℝ) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) :
    ∑ p : V × V, (if G.Adj p.1 p.2 ∧ p.1 ∈ ({a, b, c} : Finset V) ∧ p.2 ∈ ({a, b, c} : Finset V)
      then (1 : ℝ) else 0) * y p =
      (y (a, b) + y (b, a)) + (y (a, c) + y (c, a)) + (y (b, c) + y (c, b)) := by
  have h1 := hab.ne; have h2 := hac.ne; have h3 := hbc.ne
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul]
  have : ∀ u, ∑ v, (if G.Adj u v ∧ u ∈ ({a, b, c} : Finset V) ∧ v ∈ ({a, b, c} : Finset V)
      then y (u, v) else 0) = if u ∈ ({a, b, c} : Finset V) then
        ∑ v ∈ ({a, b, c} : Finset V), (if G.Adj u v then y (u, v) else 0) else 0 := by
    intro u
    split_ifs with hu
    · rw [← sum_filter, ← sum_filter]
      congr 1; ext v; simp [hu, and_comm]
    · simp [hu]
  simp only [this]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have ha : a ∉ ({b, c} : Finset V) := by simp [h1, h2]
  have hb : b ∉ ({c} : Finset V) := by simp [h3]
  simp only [sum_insert ha, sum_insert hb, sum_singleton]
  simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  ring


/-- Dual form via Farkas: under `3n ≤ 4δ`, there are nonnegative triangle weights giving every
edge total weight `1`. -/
theorem exists_fractional_weights (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      ∀ u v, G.Adj u v → ∑ t ∈ G.cliqueFinset 3 with u ∈ t ∧ v ∈ t, w t = 1 := by
  set A : {t // t ∈ G.cliqueFinset 3} → V × V → ℝ :=
    fun t p => if G.Adj p.1 p.2 ∧ p.1 ∈ t.1 ∧ p.2 ∈ t.1 then 1 else 0 with hA
  set b : V × V → ℝ := fun p => if G.Adj p.1 p.2 then 1 else 0 with hb
  obtain ⟨x, hx, hxb⟩ := farkas A b (by
    intro y hy
    set φ : Sym2 V → ℝ := Sym2.lift ⟨fun a b => y (a, b) + y (b, a), fun a b => add_comm _ _⟩
    have hcov : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
        0 ≤ φ s(a, b) + φ s(a, c) + φ s(b, c) := by
      intro a b c hab hac hbc
      have hmem : ({a, b, c} : Finset V) ∈ G.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
        exact ⟨hab, hac, hbc⟩
      have := hy ⟨_, hmem⟩
      simp only [hA] at this
      rw [triangle_ordered_sum G y hab hac hbc] at this
      simpa [φ] using this
    have hc := covered_sum_nonneg G hδ φ hcov
    have hsym : ∑ a, ∑ c, (if G.Adj a c then y (c, a) else 0) =
        ∑ a, ∑ c, (if G.Adj a c then y (a, c) else 0) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
      simp only [G.adj_comm]
    have hsplit : ∑ a, ∑ c, (if G.Adj a c then φ s(a, c) else 0) =
        ∑ a, ∑ c, (if G.Adj a c then y (a, c) else 0) +
          ∑ a, ∑ c, (if G.Adj a c then y (c, a) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      split_ifs <;> simp [φ]
    have hgoal : ∑ k, b k * y k = ∑ a, ∑ c, (if G.Adj a c then y (a, c) else 0) := by
      rw [Fintype.sum_prod_type]
      simp [hb, ite_mul]
    rw [hgoal]
    linarith)
  refine ⟨fun t => if h : t ∈ G.cliqueFinset 3 then x ⟨t, h⟩ else 0,
    fun t => by dsimp only; split_ifs; exacts [hx _, le_rfl], fun u v huv => ?_⟩
  have hev := congrFun hxb (u, v)
  simp only [hA, hb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, huv, true_and,
    if_true] at hev
  rw [← hev, sum_filter, ← sum_coe_sort (G.cliqueFinset 3)]
  refine sum_congr rfl fun t _ => ?_
  simp only [t.2, dite_true]
  split_ifs <;> simp

end NashWilliams.Frac

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Nash-Williams' Conjecture (Delcourt–Postle, arXiv:2606.11178): definitions

Formal statement of the main result of *A Proof of Nash-Williams' Conjecture*
by M. Delcourt and L. Postle (Theorem 1.8), together with the fractional
version (Theorem 1.4), and some fully proved sanity checks of the definitions.
-/

namespace NashWilliams

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A *triangle* of `G` is a 3-clique, i.e. a 3-element set of pairwise adjacent vertices. -/
abbrev IsTriangle (G : SimpleGraph V) (t : Finset V) : Prop := G.IsNClique 3 t

/-- A *triangle decomposition* (`K₃`-decomposition) of `G`: a family `D` of triangles of `G`
such that every edge of `G` lies in exactly one triangle of `D`
(equivalently, the edge sets of the triangles of `D` partition `E(G)`). -/
def IsTriangleDecomposition (G : SimpleGraph V) (D : Finset (Finset V)) : Prop :=
  (∀ t ∈ D, IsTriangle G t) ∧ ∀ u v, G.Adj u v → ∃! t, t ∈ D ∧ u ∈ t ∧ v ∈ t

/-- `G` admits a triangle decomposition. -/
def HasTriangleDecomposition (G : SimpleGraph V) : Prop :=
  ∃ D, IsTriangleDecomposition G D

/-- `G` is `K₃`-divisible: `3 ∣ e(G)` and every vertex has even degree. -/
def IsTriangleDivisible (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  3 ∣ G.edgeFinset.card ∧ ∀ v, Even (G.degree v)

/-- A *fractional triangle decomposition* of `G`: a non-negative weighting of the triangles
of `G` such that, for every edge, the total weight of the triangles containing it is `1`. -/
def IsFractionalTriangleDecomposition (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Finset V → ℝ) : Prop :=
  (∀ t, 0 ≤ w t) ∧
    ∀ u v, G.Adj u v → ∑ t ∈ G.cliqueFinset 3 with u ∈ t ∧ v ∈ t, w t = 1

/-- `G` admits a fractional triangle decomposition. -/
def HasFractionalTriangleDecomposition (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ w, IsFractionalTriangleDecomposition G w

end NashWilliams

open NashWilliams

/-- **Theorem 1.4 (Fractional Nash-Williams' Conjecture).**
Every graph `G` on `n` vertices with minimum degree `δ(G) ≥ 3n/4` admits a fractional
triangle decomposition. (The condition `δ(G) ≥ 3n/4` is written as `3n ≤ 4 δ(G)`.) -/
theorem fractional_nash_williams
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) :
    HasFractionalTriangleDecomposition G :=
  NashWilliams.Frac.exists_fractional_weights G hδ

/-- **Theorem 1.2 (Barber–Kühn–Lo–Osthus), as a proposition.**
If every graph `G` on `n` vertices with `δ(G) ≥ c·n` has a fractional triangle decomposition
(i.e. the fractional decomposition threshold is at most `c`), then for every `ε > 0` there is
`N` such that every `K₃`-divisible graph on `n ≥ N` vertices with `δ(G) ≥ (c + ε)·n` has a
triangle decomposition. This is *not* proved here; it is only used as an explicit hypothesis. -/
def BKLOStatement : Prop :=
  ∀ c : ℝ, (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      c * Fintype.card V ≤ G.minDegree → HasFractionalTriangleDecomposition G) →
    ∀ ε > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], N ≤ Fintype.card V → IsTriangleDivisible G →
        (c + ε) * Fintype.card V ≤ G.minDegree → HasTriangleDecomposition G

/-- **Corollary 1.5.** Assuming the Barber–Kühn–Lo–Osthus theorem (`BKLOStatement`, an explicit
hypothesis), for every `ε > 0` there is `N` such that every `K₃`-divisible graph on `n ≥ N`
vertices with `δ(G) ≥ (3/4 + ε)·n` has a triangle decomposition. Follows from Theorem 1.4. -/
theorem nash_williams_asymptotic (hBKLO : BKLOStatement) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → IsTriangleDivisible G →
        (3 / 4 + ε) * Fintype.card V ≤ G.minDegree → HasTriangleDecomposition G := by
  refine hBKLO (3 / 4) (fun V _ _ G _ h => fractional_nash_williams G ?_) ε hε
  have : (3 * Fintype.card V : ℝ) ≤ 4 * G.minDegree := by linarith
  exact_mod_cast this

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Base of the Theorem 1.8 development: partitioned-triangle definitions and `K₃` sanity facts

This file is the common base of `RequestProject/NW18`.  It imports the partitioned-triangle
definitions (`edgeVec`, `IsIntDiv`, `HasDecomp`, `IsCopy`, `IsHinge`, … from
`PartitionedTriangleAbsorption.ReturnedBasic`, and the bookkeeping of
`PartitionedTriangleAbsorption.ReturnedDivisibility`) from the ported local route
(`Stage133Port`), so that the Theorem 1.8 development can import the route's modules
(Stages 134–146, `CommonClassSupply`, `PhysicalStarMatching`).  Those two modules are verbatim
ports of `RequestProject/PartitionedTriangleAbsorption/Basic.lean` and `Divisibility.lean`
(identical declaration names and bodies), which cannot be imported together with the originals
(Lean rejects duplicate declarations), so the NW18 development now uses the ported copies.

Below are the facts of `RequestProject/PartitionedTriangleAbsorption/Sanity.lean`, restated
verbatim in the namespace `NashWilliams18` (same statements and proofs):

* `hasDecomp_edgeFinset_iff`: an `F`-decomposition of `E(G)` (edge sets of typed triangles
  partitioning `E(G)`) is the same as a family of `F`-copies of `G` such that every edge of `G`
  lies in exactly one of them — the paper's Definition 13.2.
* The unpartitioned case `t = 1`, `F = {K₃}`:
  `hasDecomp_K3_iff` (decompositions are triangle decompositions),
  `isIntDiv_K3_iff` (integral `{K₃}`-divisibility is `K₃`-divisibility: `3 ∣ e(G)` and all
  degrees even), and `antiEdgeful_K3_of_minDegree` (`δ(G) ≥ 3n/4` gives `1/2`-anti-edgefulness,
  the first step of the proof of Theorem 12.4).
-/

namespace NashWilliams18

open Finset PartitionedTriangleAbsorption

variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}

omit [Fintype V] in
lemma mk_mem_triEdges {s : Finset V} {x y : V} :
    s(x, y) ∈ triEdges s ↔ x ∈ s ∧ y ∈ s ∧ x ≠ y := by
  simp [triEdges, and_assoc]

omit [Fintype V] in
lemma triEdges_subset_of_isNClique {G : SimpleGraph V} {s : Finset V} (h : G.IsNClique 3 s)
    [DecidableRel G.Adj] [Fintype G.edgeSet] : triEdges s ⊆ G.edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hx, hy, hxy⟩ := mk_mem_triEdges.mp he
    simpa using h.1 hx hy hxy

omit [Fintype V] in
lemma isNClique_of_triEdges_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype G.edgeSet] {s : Finset V} (hs : s.card = 3) (h : triEdges s ⊆ G.edgeFinset) :
    G.IsNClique 3 s := by
  refine ⟨fun x hx y hy hxy => ?_, hs⟩
  simpa using h (mk_mem_triEdges.mpr ⟨hx, hy, hxy⟩)

/-- An `F`-decomposition of `E(G)` is exactly a family of `F`-copies of `G` such that every
edge of `G` lies in exactly one member (Definition 13.2). -/
theorem hasDecomp_edgeFinset_iff (p : V → Fin t) (F : Finset (Multiset (Fin t)))
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasDecomp p F G.edgeFinset ↔ ∃ D : Finset (Finset V), (∀ s ∈ D, IsCopy p F G s) ∧
      ∀ e ∈ G.edgeFinset, ∃! s, s ∈ D ∧ e ∈ triEdges s := by
  constructor
  · rintro ⟨D, hT, hdisj, hU⟩
    have hsub : ∀ s ∈ D, triEdges s ⊆ G.edgeFinset := fun s hs =>
      hU ▸ subset_biUnion_of_mem triEdges hs
    refine ⟨D, fun s hs => ⟨isNClique_of_triEdges_subset (hT s hs).1 (hsub s hs),
      (hT s hs).2⟩, fun e he => ?_⟩
    rw [← hU, mem_biUnion] at he
    obtain ⟨s, hs, hes⟩ := he
    refine ⟨s, ⟨hs, hes⟩, fun s' ⟨hs', hes'⟩ => ?_⟩
    by_contra hne
    exact disjoint_left.mp (hdisj hs' hs hne) hes' hes
  · rintro ⟨D, hC, huniq⟩
    refine ⟨D, fun s hs => ⟨(hC s hs).1.2, (hC s hs).2⟩, fun s hs s' hs' hne => ?_, ?_⟩
    · refine disjoint_left.mpr fun e he he' => hne ?_
      have heG := triEdges_subset_of_isNClique (hC s hs).1 he
      exact (huniq e heG).unique ⟨hs, he⟩ ⟨hs', he'⟩
    · ext e
      simp only [mem_biUnion]
      constructor
      · rintro ⟨s, hs, he⟩; exact triEdges_subset_of_isNClique (hC s hs).1 he
      · intro he; obtain ⟨s, ⟨hs, hes⟩, -⟩ := huniq e he; exact ⟨s, hs, hes⟩

/-! ### The unpartitioned case `t = 1`, `F = {K₃}` -/

/-- The single-part partition. -/
def onePart : V → Fin 1 := fun _ => 0

/-- The family `{K₃} = {T₀₀₀}` for `t = 1`. -/
def K3fam : Finset (Multiset (Fin 1)) := {{0, 0, 0}}

omit [Fintype V] [DecidableEq V] in
lemma map_onePart {s : Finset V} (hs : s.card = 3) :
    s.val.map onePart = ({0, 0, 0} : Multiset (Fin 1)) := by
  have : s.val.map onePart = Multiset.replicate 3 0 := by
    rw [Multiset.eq_replicate]
    exact ⟨by simpa using hs, fun b _ => Subsingleton.elim _ _⟩
  rw [this]; rfl

omit [Fintype V] [DecidableEq V] in
lemma isCopy_K3_iff (G : SimpleGraph V) (s : Finset V) :
    IsCopy onePart K3fam G s ↔ G.IsNClique 3 s := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [map_onePart h.2]; simp [K3fam]

/-- For `t = 1` and `F = {K₃}`, `F`-decompositions of `E(G)` are triangle decompositions. -/
theorem hasDecomp_K3_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasDecomp onePart K3fam G.edgeFinset ↔ NashWilliams.HasTriangleDecomposition G := by
  rw [hasDecomp_edgeFinset_iff]
  simp only [isCopy_K3_iff]
  constructor
  · rintro ⟨D, hC, hu⟩
    refine ⟨D, hC, fun u v huv => ?_⟩
    have he : s(u, v) ∈ G.edgeFinset := by simpa using huv
    obtain ⟨s, ⟨hs, hes⟩, hu'⟩ := hu _ he
    rw [mk_mem_triEdges] at hes
    refine ⟨s, ⟨hs, hes.1, hes.2.1⟩, fun s' ⟨hs', hu1, hv1⟩ => hu' s' ⟨hs', ?_⟩⟩
    exact mk_mem_triEdges.mpr ⟨hu1, hv1, huv.ne⟩
  · rintro ⟨D, hC, hu⟩
    refine ⟨D, hC, fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := by simpa using he
      obtain ⟨s, ⟨hs, hus, hvs⟩, hu'⟩ := hu u v huv
      refine ⟨s, ⟨hs, mk_mem_triEdges.mpr ⟨hus, hvs, huv.ne⟩⟩, fun s' ⟨hs', he'⟩ => ?_⟩
      obtain ⟨h1, h2, -⟩ := mk_mem_triEdges.mp he'
      exact hu' s' ⟨hs', h1, h2⟩

omit [DecidableEq V] in
lemma edgeVec_onePart_of_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeVec onePart G.edgeFinset 0 0 = 2 * G.edgeFinset.card := by
  rw [edgeVec, Finset.sum_apply, Finset.sum_apply, card_eq_sum_ones, Nat.cast_sum,
    mul_sum]
  refine sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => simp [pairVec, onePart]

lemma degVec_onePart_of_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degVec onePart G.edgeFinset v 0 = G.degree v := by
  have hdeg : (G.edgeFinset.filter (fun e => v ∈ e)).card = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
  rw [← hdeg, degVec, Finset.sum_apply, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := (by simpa using he : G.Adj a b).ne
    by_cases ha : a = v
    · subst ha; simp [degContrib, onePart, hab.symm]
    · by_cases hb : b = v
      · subst hb; simp [degContrib, onePart, ha]
      · simp [degContrib, ha, hb, Ne.symm ha, Ne.symm hb]

/-- For `t = 1` and `F = {K₃}`, integral `F`-divisibility of `E(G)` is the usual
`K₃`-divisibility: `3 ∣ e(G)` and every degree is even. -/
theorem isIntDiv_K3_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsIntDiv onePart K3fam G.edgeFinset ↔ NashWilliams.IsTriangleDivisible G := by
  have hF : ∀ (v : V), ({{0, 0, 0}} : Finset (Multiset (Fin 1))).filter
      (fun τ => onePart v ∈ τ) = {{0, 0, 0}} := by
    intro v
    apply Finset.filter_eq_self.mpr
    intro τ hτ
    have hτ' := Finset.mem_singleton.mp hτ
    subst τ
    exact Multiset.mem_cons_self _ _
  have hE : typeEdgeVec ({0, 0, 0} : Multiset (Fin 1)) 0 0 = 6 := by decide
  have hD : ∀ v : V, typeDegVec ({0, 0, 0} : Multiset (Fin 1)) (onePart v) 0 = 2 := by
    intro v; simp only [onePart]; decide
  have funext2 : ∀ f g : Fin 1 → Fin 1 → ℤ, f = g ↔ f 0 0 = g 0 0 := fun f g =>
    ⟨fun h => by rw [h], fun h => by funext i j; fin_cases i; fin_cases j; exact h⟩
  have funext1 : ∀ f g : Fin 1 → ℤ, f = g ↔ f 0 = g 0 := fun f g =>
    ⟨fun h => by rw [h], fun h => by funext i; fin_cases i; exact h⟩
  simp only [IsIntDiv, hF, K3fam, sum_singleton, funext2, funext1, Pi.smul_apply,
    smul_eq_mul, hE, hD, edgeVec_onePart_of_edgeFinset, degVec_onePart_of_edgeFinset,
    NashWilliams.IsTriangleDivisible]
  constructor
  · rintro ⟨⟨c, hc⟩, hv⟩
    refine ⟨?_, fun v => ?_⟩
    · have : (3 : ℤ) ∣ G.edgeFinset.card := ⟨c _, by linarith⟩
      exact_mod_cast this
    · obtain ⟨c, hc⟩ := hv v
      have : Even (G.degree v : ℤ) := ⟨c _, by linarith⟩
      exact_mod_cast this
  · rintro ⟨⟨k, hk⟩, hv⟩
    refine ⟨⟨fun _ => k, by rw [hk]; push_cast; ring⟩, fun v => ?_⟩
    obtain ⟨m, hm⟩ := hv v
    exact ⟨fun _ => m, by rw [hm]; push_cast; ring⟩

/-- For `t = 1` and `F = {K₃}`: `δ(G) ≥ 3n/4` implies that `G` is `1/2`-`{K₃}`-anti-edgeful
(every two distinct vertices have at least `n/2` common neighbours). -/
theorem antiEdgeful_K3_of_minDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) :
    AntiEdgeful onePart K3fam G (1 / 2) := by
  intro τ _ i j k _ u v _ _ _
  have hk : ∀ w : V, onePart w = k := fun w => Subsingleton.elim _ _
  simp only [hk, and_true]
  have hu := G.minDegree_le_degree u
  have hv := G.minDegree_le_degree v
  have key : G.degree u + G.degree v ≤
      Fintype.card V + (univ.filter (fun w => G.Adj u w ∧ G.Adj w v)).card := by
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have h1 := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    have h2 : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V :=
      card_le_univ _
    have h3 : G.neighborFinset u ∩ G.neighborFinset v =
        univ.filter (fun w => G.Adj u w ∧ G.Adj w v) := by
      ext w; simp [G.adj_comm w v]
    rw [h3] at h1
    omega
  have : (1 / 2 : ℝ) * Fintype.card V ≤
      ((univ.filter (fun w => G.Adj u w ∧ G.Adj w v)).card : ℕ) := by
    have h : 2 * Fintype.card V ≤ 4 * (univ.filter (fun w => G.Adj u w ∧ G.Adj w v)).card := by
      omega
    have h' : (2 * Fintype.card V : ℝ) ≤ 4 * (univ.filter (fun w => G.Adj u w ∧ G.Adj w v)).card := by
      exact_mod_cast h
    linarith
  exact this

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Theorem 1.8 (Nash-Williams' Conjecture): definitions for the proof

Definitions used in the proof of Theorem 1.8 of Delcourt–Postle,
*A Proof of Nash-Williams' Conjecture* (arXiv:2606.11178), §12.

* `HingefulN` — Definition 13.15 with the hinge count normalised as `α n^{i-4}`
  (see the discussion below);
* `Theorem1316Statement` — Theorem 13.16 (the refined-absorption decomposition theorem for
  partitioned triangles, special case of the paper's reference [17]), used as an explicit
  hypothesis, as authorised;
* `IsExtremal` — `σ`-extremal graphs (Definition 12.2);
* `IsClose`, `T2T2`, `T2bT2`, `T2bT2b` — `α`-closeness (edit distance) to the three
  extremal graphs `T₂(n/2)+T₂(n/2)`, `T̄₂(n/2)+T₂(n/2)` and `T̄₂(n/2)+T̄₂(n/2)`;
* `IsRegularFracDecomp` — `C`-regular fractional triangle decompositions (Definition 2.5).

## About the normalisation of hingefulness

Definition 13.15 of the paper asks for `α · n^{i-2}` hinges with `i` vertices.  Every `K₃`-hinge
for two triangles `S, S'` sharing an edge contains all four vertices of `S ∪ S'`, so there are
at most `2^{i²} n^{i-4}` hinges with `i` vertices; hence, read literally, condition (ii) of
Theorem 13.16 can never hold for large `n` once two copies share an edge (for instance in every
graph with `δ(G) ≥ 3n/4` and `n ≥ 3`).  The paper itself uses the normalisation `n^{i-4}`:
Lemma 14.4 produces about `α n^4` hinges on `8` vertices.  We therefore state Theorem 13.16
with `α · n^{i-4}`.
-/

namespace NashWilliams18

open Finset PartitionedTriangleAbsorption

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`(α, C)`-`F`-hingeful** (Definition 13.15, normalised as `α n^{i-4}`): for every two
`F`-copies `S, S'` of `G` sharing exactly one edge there is `i ∈ [C]` such that `G` contains at
least `α n^{i-4}` `F`-hinges for `S, S'` with exactly `i` vertices. -/
noncomputable def HingefulN {t : ℕ} (p : V → Fin t) (F : Finset (Multiset (Fin t)))
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (C : ℕ) : Prop :=
  open Classical in
  ∀ S S', IsCopy p F G S → IsCopy p F G S' → (triEdges S ∩ triEdges S').card = 1 →
    ∃ i ∈ Icc 1 C, α * (Fintype.card V : ℝ) ^ ((i : ℤ) - 4) ≤
      ((G.edgeFinset.powerset.filter
        (fun H => IsHinge p F S S' H ∧ (vertSet H).card = i)).card : ℝ)

/-- **Theorem 13.16** (Delcourt–Postle; special case of the decomposition theorem of their
reference [17]), as a proposition, with hingefulness normalised as `α n^{i-4}`.
For every real `α > 0`, integer `C ≥ 1` and family `F` of `t`-partitioned triangles there is a
real `ε > 0` such that, for `n` sufficiently large, every `t`-partitioned graph `G` on `n`
vertices which
1. is fractionally `F`-divisible and has a `C`-regular `ε`-almost fractional `F`-packing, and
2. is integrally `F`-divisible, `α`-`F`-anti-edgeful and `(α, C)`-`F`-hingeful,

has an `F`-decomposition.  This is **not** proved; it is used as an explicit hypothesis. -/
def Theorem1316Statement : Prop :=
  ∀ (t : ℕ) (F : Finset (Multiset (Fin t))), (∀ τ ∈ F, Multiset.card τ = 3) →
    ∀ α : ℝ, 0 < α → ∀ C : ℕ, 1 ≤ C →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (p : V → Fin t)
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      IsFracDiv p F G.edgeFinset →
      (∃ φ, IsRegularAlmostPacking p F G C ε φ) →
      IsIntDiv p F G.edgeFinset → AntiEdgeful p F G α → HingefulN p F G α C →
      HasDecomp p F G.edgeFinset

/-! ### Extremality (Definition 12.2) -/

/-- Number of edges of `G` with exactly one end in `S` (the cut `(S, V ∖ S)`). -/
def cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S)).card

/-- **`σ`-extremal** (Definition 12.2): (i) at least `(1 - σ) n` vertices have degree at most
`(3/4 + σ) n`, and (ii) the maximum cut of `G` has at least `(1 - σ) n² / 4` edges. -/
def IsExtremal (σ : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (1 - σ) * Fintype.card V ≤
      ((univ.filter (fun v => (G.degree v : ℝ) ≤ (3 / 4 + σ) * Fintype.card V)).card : ℝ) ∧
    ∃ S : Finset V, (1 - σ) * (Fintype.card V : ℝ) ^ 2 / 4 ≤ (cutSize G S : ℝ)

/-! ### Closeness to the extremal graphs (§12) -/

/-- `G` is **`α`-close** to the graph `H` (on a vertex type of the same size): after adding
and/or deleting at most `α n²` edges, `G` becomes isomorphic to `H`. -/
def IsClose (α : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] {W : Type*} [Fintype W]
    [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  ∃ e : V ≃ W, ((symmDiff G.edgeFinset (SimpleGraph.comap (⇑e) H).edgeFinset).card : ℝ) ≤
    α * (Fintype.card V : ℝ) ^ 2

/-- The class (in `Fin 4`) of the vertex `i` of `Fin n` in the four-class layout used for the
extremal graphs: the first half `[0, ⌊n/2⌋)` carries `H₁` with classes `0, 1` (of sizes
`⌊m/2⌋`, `⌈m/2⌉` where `m = ⌊n/2⌋`), the second half carries `H₂` with classes `2, 3`. -/
def quarter (n : ℕ) (i : Fin n) : Fin 4 :=
  if (i : ℕ) < n / 2 then (if (i : ℕ) < n / 2 / 2 then 0 else 1)
  else (if (i : ℕ) - n / 2 < (n - n / 2) / 2 then 2 else 3)

/-- The graph on `Fin n` whose adjacency is given by a symmetric pattern on the four classes. -/
def patternGraph (n : ℕ) (P : Fin 4 → Fin 4 → Bool) (hP : ∀ a b, P a b = P b a) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ P (quarter n i) (quarter n j) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [hP]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance (n : ℕ) (P : Fin 4 → Fin 4 → Bool) (hP : ∀ a b, P a b = P b a) :
    DecidableRel (patternGraph n P hP).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ P (quarter n i) (quarter n j) = true))

/-- Pattern of `T₂(n/2) + T₂(n/2)`: all four classes independent, all pairs of distinct classes
complete. -/
def patT2T2 (a b : Fin 4) : Bool := decide (a ≠ b)

/-- Pattern of `T̄₂(n/2) + T₂(n/2)`: classes `0, 1` are cliques with no edges between them,
classes `2, 3` are independent and completely joined, and the two halves are completely
joined. -/
def patT2bT2 (a b : Fin 4) : Bool :=
  decide ((a.val < 2) ≠ (b.val < 2) ∨ (a = b ∧ a.val < 2) ∨ (a ≠ b ∧ 2 ≤ a.val ∧ 2 ≤ b.val))

/-- Pattern of `T̄₂(n/2) + T̄₂(n/2)`: all four classes are cliques, classes `0, 1` are not
joined, classes `2, 3` are not joined, and the two halves are completely joined. -/
def patT2bT2b (a b : Fin 4) : Bool := decide ((a.val < 2) ≠ (b.val < 2) ∨ a = b)

/-- `T₂(n/2) + T₂(n/2)`: the join of two balanced complete bipartite graphs, i.e. the
complete balanced 4-partite graph. -/
def T2T2 (n : ℕ) : SimpleGraph (Fin n) :=
  patternGraph n patT2T2 (by decide)

/-- `T̄₂(n/2) + T₂(n/2)`: the join of two disjoint cliques with a balanced complete bipartite
graph. -/
def T2bT2 (n : ℕ) : SimpleGraph (Fin n) :=
  patternGraph n patT2bT2 (by decide)

/-- `T̄₂(n/2) + T̄₂(n/2)`: the join of two graphs that are each a disjoint union of two
cliques. -/
def T2bT2b (n : ℕ) : SimpleGraph (Fin n) :=
  patternGraph n patT2bT2b (by decide)

instance (n : ℕ) : DecidableRel (T2T2 n).Adj := by unfold T2T2; infer_instance
instance (n : ℕ) : DecidableRel (T2bT2 n).Adj := by unfold T2bT2; infer_instance
instance (n : ℕ) : DecidableRel (T2bT2b n).Adj := by unfold T2bT2b; infer_instance

/-! ### Regular fractional decompositions (Definition 2.5) -/

/-- A **`C`-regular fractional triangle decomposition** of `G` (Definition 2.5): a fractional
triangle decomposition in which every triangle of `G` has weight in `[1/(C n), C/n]`. -/
def IsRegularFracDecomp (G : SimpleGraph V) [DecidableRel G.Adj] (C : ℝ)
    (w : Finset V → ℝ) : Prop :=
  NashWilliams.IsFractionalTriangleDecomposition G w ∧
    ∀ s ∈ G.cliqueFinset 3, 1 / (C * Fintype.card V) ≤ w s ∧ w s ≤ C / Fintype.card V

/-! ### Closeness to one of the three extremal graphs -/

/-- `G` (on `n` vertices) is `α`-close to one of `T₂(n/2)+T₂(n/2)`, `T̄₂(n/2)+T₂(n/2)` or
`T̄₂(n/2)+T̄₂(n/2)`. -/
def IsCloseToExtremal {V : Type*} [Fintype V] [DecidableEq V] (α : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  IsClose α G (T2T2 (Fintype.card V)) ∨ IsClose α G (T2bT2 (Fintype.card V)) ∨
    IsClose α G (T2bT2b (Fintype.card V))

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Fractional packings with prescribed loads (Proposition 11.8, Lemma 11.9)

Deterministic tools from §11 of the paper used to turn fractional decompositions of all graphs
`G - H` (`H` of small maximum degree) into fractional packings with any prescribed loads close
to `1`.
-/

namespace NashWilliams18

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The load at the pair `{u, v}` of a weighting `w` of the triangles of `Gr`. -/
def load (Gr : SimpleGraph W) [DecidableRel Gr.Adj] (w : Finset W → ℝ) (u v : W) : ℝ :=
  ∑ t ∈ Gr.cliqueFinset 3 with u ∈ t ∧ v ∈ t, w t

/-- The graph `Gr - R` for a finite edge set `R`. -/
abbrev del (Gr : SimpleGraph W) (R : Finset (Sym2 W)) : SimpleGraph W :=
  Gr.deleteEdges (R : Set (Sym2 W))

/-- Extending a weighting of the triangles of `Gr - R` by zero to the triangles of `Gr`. -/
noncomputable def extendDel (Gr : SimpleGraph W) [DecidableRel Gr.Adj] (R : Finset (Sym2 W))
    (w : Finset W → ℝ) : Finset W → ℝ :=
  fun t => if t ∈ (del Gr R).cliqueFinset 3 then w t else 0

lemma cliqueFinset_del_subset (Gr : SimpleGraph W) [DecidableRel Gr.Adj]
    (R : Finset (Sym2 W)) : (del Gr R).cliqueFinset 3 ⊆ Gr.cliqueFinset 3 := by
  intro t ht
  simp only [SimpleGraph.mem_cliqueFinset_iff] at ht ⊢
  exact ht.mono (SimpleGraph.deleteEdges_le _)

lemma load_extendDel (Gr : SimpleGraph W) [DecidableRel Gr.Adj] (R : Finset (Sym2 W))
    (w : Finset W → ℝ) (u v : W) :
    load Gr (extendDel Gr R w) u v = load (del Gr R) w u v := by
  unfold load extendDel
  rw [← sum_filter_add_sum_filter_not (Gr.cliqueFinset 3 |>.filter fun t => u ∈ t ∧ v ∈ t)
    (fun t => t ∈ (del Gr R).cliqueFinset 3)]
  rw [sum_eq_zero (s := filter (fun t => t ∉ (del Gr R).cliqueFinset 3) _)
    (fun t ht => by simp only [mem_filter] at ht; simp [ht.2])]
  rw [add_zero]
  refine sum_congr ?_ (fun t ht => by rw [mem_filter] at ht; rw [if_pos ht.1])
  ext t
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨h', h⟩; exact ⟨⟨cliqueFinset_del_subset Gr R h', h⟩, h'⟩

lemma load_del_eq_zero (Gr : SimpleGraph W) [DecidableRel Gr.Adj] (R : Finset (Sym2 W))
    (w : Finset W → ℝ) {u v : W} (huv : u ≠ v) (h : s(u, v) ∈ R) :
    load (del Gr R) w u v = 0 := by
  unfold load
  refine sum_eq_zero fun t ht => ?_
  simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht
  have := ht.1.1 ht.2.1 ht.2.2 huv
  simp [SimpleGraph.deleteEdges_adj, h] at this

/-- **Proposition 11.8.** If `Gr - R'` has a fractional triangle decomposition for every
`R' ⊆ R`, then every target `φ : R → [0, 1]` is the load (on `R`) of a fractional triangle
packing of `Gr` that has load `1` on all other edges. -/
theorem prop_11_8 (R : Finset (Sym2 W)) :
    ∀ (Gr : SimpleGraph W) [DecidableRel Gr.Adj],
      (∀ R' ⊆ R, NashWilliams.HasFractionalTriangleDecomposition (del Gr R')) →
      ∀ φ : Sym2 W → ℝ, (∀ e ∈ R, 0 ≤ φ e ∧ φ e ≤ 1) →
      ∃ w : Finset W → ℝ, (∀ t, 0 ≤ w t) ∧
        ∀ u v, Gr.Adj u v → load Gr w u v = if s(u, v) ∈ R then φ s(u, v) else 1 := by
  induction R using Finset.induction_on with
  | empty =>
    intro Gr _ hR φ _
    obtain ⟨w, hw0, hw⟩ := hR ∅ (empty_subset _)
    refine ⟨w, hw0, fun u v huv => ?_⟩
    simp only [Finset.notMem_empty, if_false]
    have := hw u v (by simpa [del] using huv)
    simpa [load, del] using this
  | insert e R₀ he ih =>
    intro Gr _ hR φ hφ
    obtain ⟨w₁, hw₁0, hw₁⟩ := ih Gr (fun R' hR' => hR R' (hR'.trans (subset_insert _ _))) φ
      (fun f hf => hφ f (mem_insert_of_mem hf))
    obtain ⟨w₀, hw₀0, hw₀⟩ := ih (del Gr {e}) (fun R' hR' => by
        have h := hR (insert e R') (insert_subset_insert _ hR')
        convert h using 1
        simp only [del, SimpleGraph.deleteEdges_deleteEdges, coe_insert, coe_singleton]
        rfl) φ
      (fun f hf => hφ f (mem_insert_of_mem hf))
    obtain ⟨hφe0, hφe1⟩ := hφ e (mem_insert_self _ _)
    refine ⟨fun t => φ e * w₁ t + (1 - φ e) * extendDel Gr {e} w₀ t, fun t => ?_,
      fun u v huv => ?_⟩
    · have : 0 ≤ extendDel Gr {e} w₀ t := by
        unfold extendDel; split_ifs
        · exact hw₀0 t
        · exact le_rfl
      have := hw₁0 t
      have : 0 ≤ 1 - φ e := by linarith
      positivity
    · have hsplit : load Gr (fun t => φ e * w₁ t + (1 - φ e) * extendDel Gr {e} w₀ t) u v =
          φ e * load Gr w₁ u v + (1 - φ e) * load Gr (extendDel Gr {e} w₀) u v := by
        unfold load; rw [sum_add_distrib, mul_sum, mul_sum]
      rw [hsplit, load_extendDel, hw₁ u v huv]
      by_cases hue : s(u, v) = e
      · subst hue
        rw [load_del_eq_zero Gr _ w₀ huv.ne (mem_singleton_self _)]
        simp [he]
      · have huv' : (del Gr {e}).Adj u v := by
          simp [del, SimpleGraph.deleteEdges_adj, huv, hue]
        rw [hw₀ u v huv']
        by_cases hR : s(u, v) ∈ R₀
        · simp [hR]; ring
        · simp [hR, hue]

end NashWilliams18

namespace NashWilliams18

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- Greedy edge-partition: an edge set of maximum degree `≤ Δ` can be split into `C` classes of
maximum degree `≤ d` as soon as `2Δ ≤ C d`. (Replaces Vizing's theorem in Lemma 11.9.) -/
theorem exists_edge_partition (Δ d C : ℕ) (hC : 1 ≤ C) (hCd : 2 * Δ ≤ C * d) :
    ∀ E : Finset (Sym2 W), (∀ e ∈ E, ¬ e.IsDiag) → (∀ v, (E.filter (fun f => v ∈ f)).card ≤ Δ) →
      ∃ c : Sym2 W → Fin C, ∀ v (i : Fin C),
        (E.filter (fun f => v ∈ f ∧ c f = i)).card ≤ d := by
  intro E
  induction E using Finset.induction_on with
  | empty => intro _ _; exact ⟨fun _ => ⟨0, hC⟩, fun v i => by simp⟩
  | insert e E₀ he ih =>
    intro hdiag hdeg
    obtain ⟨c₀, hc₀⟩ := ih (fun f hf => hdiag f (mem_insert_of_mem hf)) (fun v =>
      le_trans (card_le_card (filter_subset_filter _ (subset_insert _ _))) (hdeg v))
    -- the number of saturated colours at an end `a` of `e`
    have hbad : ∀ a, a ∈ e → (univ.filter (fun i : Fin C =>
        d ≤ (E₀.filter (fun f => a ∈ f ∧ c₀ f = i)).card)).card * d + 1 ≤ Δ := by
      intro a ha
      have hfib : (E₀.filter (fun f => a ∈ f)).card =
          ∑ i : Fin C, (E₀.filter (fun f => a ∈ f ∧ c₀ f = i)).card := by
        rw [card_eq_sum_card_fiberwise (f := c₀) (t := univ) (fun _ _ => by simp)]
        refine sum_congr rfl fun i _ => ?_
        rw [filter_filter]
      have hdegE : (E₀.filter (fun f => a ∈ f)).card + 1 ≤ Δ := by
        have h := hdeg a
        rw [filter_insert, if_pos ha, card_insert_of_notMem (by simp [he])] at h
        exact h
      have hle : (univ.filter (fun i : Fin C =>
          d ≤ (E₀.filter (fun f => a ∈ f ∧ c₀ f = i)).card)).card * d ≤
          ∑ i : Fin C, (E₀.filter (fun f => a ∈ f ∧ c₀ f = i)).card := by
        calc _ = ∑ i ∈ univ.filter (fun i : Fin C =>
              d ≤ (E₀.filter (fun f => a ∈ f ∧ c₀ f = i)).card), d := by
              rw [sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ univ.filter (fun i : Fin C =>
              d ≤ (E₀.filter (fun f => a ∈ f ∧ c₀ f = i)).card),
                (E₀.filter (fun f => a ∈ f ∧ c₀ f = i)).card :=
              sum_le_sum fun i hi => (mem_filter.mp hi).2
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => Nat.zero_le _)
      omega
    induction e using Sym2.ind with
    | _ a b =>
    have hab : a ≠ b := by
      have := hdiag s(a, b) (mem_insert_self _ _); simpa using this
    have ha := hbad a (Sym2.mem_mk_left a b)
    have hb := hbad b (Sym2.mem_mk_right a b)
    set Ba := univ.filter (fun i : Fin C => d ≤ (E₀.filter (fun f => a ∈ f ∧ c₀ f = i)).card)
    set Bb := univ.filter (fun i : Fin C => d ≤ (E₀.filter (fun f => b ∈ f ∧ c₀ f = i)).card)
    have hunion : (Ba ∪ Bb).card < C := by
      have h1 := card_union_le Ba Bb
      by_contra hcon; push_neg at hcon
      have h2 : C * d ≤ (Ba.card + Bb.card) * d := Nat.mul_le_mul_right _ (hcon.trans h1)
      nlinarith
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ Ba ∪ Bb := by
      by_contra hcon; push_neg at hcon
      have : (univ : Finset (Fin C)) ⊆ Ba ∪ Bb := fun i _ => hcon i
      have := card_le_card this
      simp at this; omega
    simp only [mem_union, Ba, Bb, mem_filter, mem_univ, true_and, not_or, not_le] at hi₀
    refine ⟨Function.update c₀ s(a, b) i₀, fun v i => ?_⟩
    have hsplit : (insert s(a, b) E₀).filter (fun f => v ∈ f ∧ Function.update c₀ s(a, b) i₀ f = i)
        ⊆ insert s(a, b) (E₀.filter (fun f => v ∈ f ∧ c₀ f = i)) := by
      intro f hf
      simp only [mem_filter, mem_insert] at hf ⊢
      rcases hf with ⟨rfl | hf, hv, hc⟩
      · left; rfl
      · right
        have hne : f ≠ s(a, b) := fun h => he (h ▸ hf)
        rw [Function.update_of_ne hne] at hc
        exact ⟨hf, hv, hc⟩
    by_cases hvi : (v = a ∨ v = b) ∧ i = i₀
    · refine (card_le_card hsplit).trans ((card_insert_le _ _).trans ?_)
      obtain ⟨hv, rfl⟩ := hvi
      rcases hv with rfl | rfl <;> omega
    · have hsub : (insert s(a, b) E₀).filter
          (fun f => v ∈ f ∧ Function.update c₀ s(a, b) i₀ f = i) ⊆
          E₀.filter (fun f => v ∈ f ∧ c₀ f = i) := by
        intro f hf
        have hf' := hsplit hf
        rcases mem_insert.mp hf' with rfl | h
        · exfalso
          simp only [mem_filter, Function.update_self, Sym2.mem_iff] at hf
          exact hvi ⟨hf.2.1, hf.2.2.symm⟩
        · exact h
      exact (card_le_card hsub).trans (hc₀ v i)

/-- **Lemma 11.9** (with the edge partition given explicitly).  Suppose the edges of `Gr` are
split into `C` classes of maximum degree `≤ d`, and `Gr - H` has a fractional triangle
decomposition whenever `H` has maximum degree `≤ d`.  Then every target `φ` with values in
`[1 - 1/C, 1]` on the edges is the load of a fractional triangle packing of `Gr`. -/
theorem lemma_11_9 (Gr : SimpleGraph W) [DecidableRel Gr.Adj] (d C : ℕ) (hC : 1 ≤ C)
    (c : Sym2 W → Fin C)
    (hc : ∀ v (i : Fin C), (Gr.edgeFinset.filter (fun f => v ∈ f ∧ c f = i)).card ≤ d)
    (hfrac : ∀ H : Finset (Sym2 W), (∀ v, (H.filter (fun f => v ∈ f)).card ≤ d) →
      NashWilliams.HasFractionalTriangleDecomposition (del Gr H))
    (φ : Sym2 W → ℝ) (hφ : ∀ e ∈ Gr.edgeFinset, 1 - 1 / (C : ℝ) ≤ φ e ∧ φ e ≤ 1) :
    ∃ w : Finset W → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ u v, Gr.Adj u v → load Gr w u v = φ s(u, v) := by
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  set R : Fin C → Finset (Sym2 W) := fun i => Gr.edgeFinset.filter (fun f => c f = i)
  have hw : ∀ i : Fin C, ∃ w : Finset W → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ u v, Gr.Adj u v →
      load Gr w u v = if s(u, v) ∈ R i then 1 - C * (1 - φ s(u, v)) else 1 := by
    intro i
    refine prop_11_8 (R i) Gr (fun R' hR' => hfrac R' fun v => ?_)
      (fun e => 1 - C * (1 - φ e)) (fun e he => ?_)
    · refine (card_le_card fun f hf => ?_).trans (hc v i)
      simp only [mem_filter] at hf ⊢
      have := hR' hf.1
      simp only [R, mem_filter] at this
      exact ⟨this.1, hf.2, this.2⟩
    · simp only [R, mem_filter] at he
      obtain ⟨h1, h2⟩ := hφ e he.1
      have h3 : (C : ℝ) * (1 / C) = 1 := by field_simp
      constructor <;> nlinarith
  choose w hw0 hwload using hw
  refine ⟨fun t => (1 / (C : ℝ)) * ∑ i, w i t, fun t => ?_, fun u v huv => ?_⟩
  · have := fun i => hw0 i t
    have : 0 ≤ ∑ i, w i t := sum_nonneg fun i _ => this i
    positivity
  · have hl : load Gr (fun t => (1 / (C : ℝ)) * ∑ i, w i t) u v =
        (1 / (C : ℝ)) * ∑ i, load Gr (w i) u v := by
      unfold load; rw [← mul_sum, sum_comm]
    rw [hl]
    simp_rw [hwload _ u v huv]
    have hmem : ∀ i, (s(u, v) ∈ R i ↔ c s(u, v) = i) := by
      intro i; simp [R, huv]
    simp_rw [hmem]
    have : ∑ i : Fin C, (if c s(u, v) = i then 1 - C * (1 - φ s(u, v)) else (1 : ℝ)) =
        C + (- C * (1 - φ s(u, v))) := by
      have : ∀ i : Fin C, (if c s(u, v) = i then 1 - C * (1 - φ s(u, v)) else (1 : ℝ)) =
          1 + (if c s(u, v) = i then - C * (1 - φ s(u, v)) else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [this, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
      simp
    rw [this]
    field_simp
    ring

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Auxiliary facts for the proof of Theorem 2.6

* lifting weightings of the triangles of an induced subgraph `G[S]` to `G`;
* degrees after deleting an edge set of small maximum degree, and the stability of
  non-extremality under such deletions;
* counting `k`-sets containing a fixed set.
-/

namespace NashWilliams18

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Lifting weightings from `G[S]` to `G` -/

/-- Lift a weighting of the triangles of `G[S]` (sets of vertices of the subtype) to `G`. -/
noncomputable def liftW (S : Finset V) (w : Finset (S : Set V) → ℝ) : Finset V → ℝ :=
  fun T => if T ⊆ S then w (T.subtype (· ∈ (S : Set V))) else 0

omit [Fintype V] in
lemma liftW_nonneg (S : Finset V) {w : Finset (S : Set V) → ℝ} (hw : ∀ t, 0 ≤ w t) (T : Finset V) :
    0 ≤ liftW S w T := by
  unfold liftW; split_ifs
  · exact hw _
  · exact le_rfl

omit [Fintype V] in
lemma liftW_of_not_subset (S : Finset V) (w : Finset (S : Set V) → ℝ) {T : Finset V}
    (hT : ¬ T ⊆ S) : liftW S w T = 0 := by
  simp [liftW, hT]

omit [Fintype V] in
lemma map_subtype_eq (S : Finset V) (T : Finset V) (hT : T ⊆ S) :
    (T.subtype (· ∈ (S : Set V))).map (Function.Embedding.subtype _) = T :=
  subtype_map_of_mem (fun x hx => by simpa using hT hx)

omit [Fintype V] in
lemma subtype_map_eq (S : Finset V) (T' : Finset (S : Set V)) :
    (T'.map (Function.Embedding.subtype _)).subtype (· ∈ (S : Set V)) = T' := by
  ext x
  exact mem_subtype.trans (mem_map' (Function.Embedding.subtype _))

omit [Fintype V] [DecidableEq V] in
lemma isNClique_induce_iff (G : SimpleGraph V) (S : Finset V) (T' : Finset (S : Set V)) :
    (G.induce (S : Set V)).IsNClique 3 T' ↔
      G.IsNClique 3 (T'.map (Function.Embedding.subtype _)) := by
  constructor
  · rintro ⟨hc, hcard⟩
    refine ⟨fun x hx y hy hxy => ?_, by rw [card_map]; exact hcard⟩
    simp only [coe_map, Set.mem_image, mem_coe, Function.Embedding.coe_subtype] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact hc hx' hy' (fun h => hxy (by rw [h]))
  · rintro ⟨hc, hcard⟩
    refine ⟨fun x hx y hy hxy => ?_, by rw [card_map] at hcard; exact hcard⟩
    have := hc (mem_map_of_mem (Function.Embedding.subtype _) hx)
      (mem_map_of_mem (Function.Embedding.subtype _) hy)
      (fun h => hxy (Subtype.ext h))
    exact this

/-- Loads of a lifted weighting at an edge inside `S`. -/
lemma load_liftW (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (w : Finset (S : Set V) → ℝ) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    load G (liftW S w) u v = load (G.induce (S : Set V)) w ⟨u, by simpa using hu⟩
      ⟨v, by simpa using hv⟩ := by
  unfold load
  rw [← sum_filter_of_ne (p := fun T => T ⊆ S) (fun T _ hT => by
    by_contra h; exact hT (liftW_of_not_subset S w h))]
  symm
  refine sum_bij' (fun T' _ => T'.map (Function.Embedding.subtype _))
    (fun T _ => T.subtype (· ∈ (S : Set V))) ?_ ?_ ?_ ?_ ?_
  · intro T' hT'
    simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff] at hT' ⊢
    refine ⟨⟨(isNClique_induce_iff G S T').mp hT'.1, ?_, ?_⟩, ?_⟩
    · exact mem_map_of_mem _ hT'.2.1
    · exact mem_map_of_mem _ hT'.2.2
    · intro x hx
      simp only [mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨y, _, rfl⟩ := hx
      simp
  · intro T hT
    simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff] at hT ⊢
    obtain ⟨⟨hc, hu', hv'⟩, hTS⟩ := hT
    refine ⟨?_, by simpa using hu', by simpa using hv'⟩
    rw [isNClique_induce_iff, map_subtype_eq S T hTS]
    exact hc
  · intro T' _
    exact subtype_map_eq S T'
  · intro T hT
    simp only [mem_filter] at hT
    exact map_subtype_eq S T hT.2
  · intro T' _
    have hsub : T'.map (Function.Embedding.subtype _) ⊆ S := by
      intro x hx
      simp only [mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨y, _, rfl⟩ := hx
      simp
    simp only [liftW, if_pos hsub, subtype_map_eq]

/-- Loads of a lifted weighting at an edge not inside `S` vanish. -/
lemma load_liftW_of_not_mem (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (w : Finset (S : Set V) → ℝ) {u v : V} (h : ¬ (u ∈ S ∧ v ∈ S)) :
    load G (liftW S w) u v = 0 := by
  unfold load
  refine sum_eq_zero fun T hT => liftW_of_not_subset S w fun hTS => h ?_
  simp only [mem_filter] at hT
  exact ⟨hTS hT.2.1, hTS hT.2.2⟩

/-! ### Deleting an edge set of small maximum degree -/

omit [Fintype V] in
lemma degree_deleteEdges_ge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset (Sym2 V)) (v : V) :
    G.degree v ≤ (del G H).degree v + (H.filter (fun f => v ∈ f)).card := by
  rw [← G.card_neighborFinset_eq_degree, ← (del G H).card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset v ⊆ (del G H).neighborFinset v ∪
      (univ.filter (fun w => s(v, w) ∈ H)) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_cases hH : s(v, w) ∈ H
    · exact mem_union_right _ (by simp [hH])
    · exact mem_union_left _ (by simp [del, SimpleGraph.deleteEdges_adj, hw, hH])
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  gcongr
  apply card_le_card_of_injOn (fun w => s(v, w))
  · intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw
    simp only [coe_filter, Set.mem_setOf_eq]
    exact ⟨hw, Sym2.mem_mk_left _ _⟩
  · intro w₁ _ w₂ _ h
    rcases (by simpa using h : w₁ = w₂ ∨ v = w₂ ∧ w₁ = v) with h | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1

lemma degree_deleteEdges_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset (Sym2 V)) (v : V) : (del G H).degree v ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← (del G H).card_neighborFinset_eq_degree]
  apply card_le_card
  intro w hw
  simp only [SimpleGraph.mem_neighborFinset, del, SimpleGraph.deleteEdges_adj] at hw ⊢
  exact hw.1

lemma minDegree_deleteEdges_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset (Sym2 V)) (d : ℕ) (hH : ∀ v, (H.filter (fun f => v ∈ f)).card ≤ d) :
    G.minDegree ≤ (del G H).minDegree + d := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [SimpleGraph.minDegree, Finset.univ_eq_empty]
  obtain ⟨v, hv⟩ := (del G H).exists_minimal_degree_vertex
  rw [hv]
  calc G.minDegree ≤ G.degree v := G.minDegree_le_degree v
    _ ≤ (del G H).degree v + (H.filter (fun f => v ∈ f)).card := degree_deleteEdges_ge G H v
    _ ≤ (del G H).degree v + d := by gcongr; exact hH v

lemma cutSize_deleteEdges_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset (Sym2 V)) (S : Finset V) : cutSize (del G H) S ≤ cutSize G S := by
  unfold cutSize
  apply card_le_card
  intro e he
  simp only [mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
  refine ⟨?_, he.2⟩
  exact (SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _)) he.1

/-- Non-extremality survives the deletion of an edge set of maximum degree `≤ σ n / 4`. -/
lemma not_extremal_deleteEdges (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ} (hσ : 0 ≤ σ)
    (H : Finset (Sym2 V)) (d : ℕ) (hH : ∀ v, (H.filter (fun f => v ∈ f)).card ≤ d)
    (hd : (d : ℝ) ≤ σ * Fintype.card V / 4) (hG : ¬ IsExtremal (σ / 2) G) :
    ¬ IsExtremal (σ / 4) (del G H) := by
  rintro ⟨h1, S, h2⟩
  apply hG
  refine ⟨?_, S, ?_⟩
  · refine le_trans ?_ (le_trans h1 ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    · exact_mod_cast card_le_card (monotone_filter_right _ fun v _ hv => by
        have h := degree_deleteEdges_ge G H v
        have h' : (G.degree v : ℝ) ≤ (del G H).degree v + d := by
          exact_mod_cast h.trans (by gcongr; exact hH v)
        linarith)
  · have := cutSize_deleteEdges_le G H S
    have h3 : (cutSize (del G H) S : ℝ) ≤ cutSize G S := by exact_mod_cast this
    have : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
    nlinarith

/-! ### Counting `k`-sets through a fixed set -/

/-- At most `C(n - a, k - a)` sets of size `k` contain a fixed set of size `a`. -/
lemma card_supsets_le (A : Finset V) (k : ℕ) :
    ((univ.powersetCard k).filter (fun S => A ⊆ S)).card ≤
      (Fintype.card V - A.card).choose (k - A.card) := by
  have : ((univ.powersetCard k).filter (fun S => A ⊆ S)).card ≤
      ((univ \ A).powersetCard (k - A.card)).card := by
    apply card_le_card_of_injOn (fun S => S \ A)
    · intro S hS
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq] at hS
      rw [mem_coe, mem_powersetCard]
      refine ⟨sdiff_subset_sdiff (subset_univ _) (subset_refl A), ?_⟩
      rw [card_sdiff_of_subset hS.2, hS.1]
    · intro S hS S' hS' h
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_setOf_eq]
        at hS hS'
      have h1 := sdiff_union_of_subset hS.2
      have h2 := sdiff_union_of_subset hS'.2
      simp only at h
      rw [← h1, ← h2, h]
  refine this.trans (le_of_eq ?_)
  rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Finite glue for Lemma 11.6

Elementary counting facts relating cuts, ordered pairs and degrees of a graph on a finite type
`W` to sums over the positions of an injective sequence `ι : Fin m → W`.
-/

namespace NashWilliams18.Sampling

open Finset

section Cuts

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A cut has at most as many edges as there are ordered crossing pairs. -/
lemma cutSize_le_pairs (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) :
    (cutSize H T : ℝ) ≤ ∑ x, ∑ y, if H.Adj x y ∧ x ∈ T ∧ y ∉ T then (1 : ℝ) else 0 := by
  have hsum : (∑ x, ∑ y, if H.Adj x y ∧ x ∈ T ∧ y ∉ T then (1 : ℝ) else 0) =
      ((univ.filter fun p : W × W => H.Adj p.1 p.2 ∧ p.1 ∈ T ∧ p.2 ∉ T).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hsum]
  unfold cutSize
  exact_mod_cast card_le_card_of_surjOn (fun p : W × W => s(p.1, p.2)) (by
    intro e he
    simp only [coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨he, x, y, rfl, hx, hy⟩ := he
    refine ⟨(x, y), ?_, rfl⟩
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨he, hx, hy⟩)

/-- Ordered crossing pairs inject into crossing edges. -/
lemma pairs_le_cutSize (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) :
    (∑ x, ∑ y, if H.Adj x y ∧ x ∈ T ∧ y ∉ T then (1 : ℝ) else 0) ≤ (cutSize H T : ℝ) := by
  have hsum : (∑ x, ∑ y, if H.Adj x y ∧ x ∈ T ∧ y ∉ T then (1 : ℝ) else 0) =
      ((univ.filter fun p : W × W => H.Adj p.1 p.2 ∧ p.1 ∈ T ∧ p.2 ∉ T).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [hsum]
  unfold cutSize
  exact_mod_cast card_le_card_of_injOn (fun p : W × W => s(p.1, p.2)) (by
    intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp
    simp only [coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_edgeFinset]
    exact ⟨hp.1, p.1, p.2, rfl, hp.2.1, hp.2.2⟩) (by
    intro p hp q hq h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp hq
    have h' : s(p.1, p.2) = s(q.1, q.2) := h
    rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp.2.1) hq.2.2)

end Cuts

/-- The doubled cut value is twice the number of ordered pairs from side `true` to side
`false`. -/
lemma doubled_eq {ι : Type*} [Fintype ι] (A : ι → ι → Prop) [DecidableRel A]
    (hA : ∀ x y, A x y → A y x) (X : ι → Bool) :
    (∑ x, ∑ y, if A x y ∧ X x ≠ X y then (1 : ℝ) else 0) =
      2 * ∑ x, ∑ y, if A x y ∧ X x = true ∧ X y = false then (1 : ℝ) else 0 := by
  have hsplit : ∀ x y, (if A x y ∧ X x ≠ X y then (1 : ℝ) else 0) =
      (if A x y ∧ X x = true ∧ X y = false then 1 else 0) +
      (if A y x ∧ X y = true ∧ X x = false then 1 else 0) := by
    intro x y
    have hiff : A x y ↔ A y x := ⟨hA x y, hA y x⟩
    cases hx : X x <;> cases hy : X y <;> simp [hiff]
  simp_rw [hsplit, sum_add_distrib]
  rw [sum_comm (f := fun x y => if A y x ∧ X y = true ∧ X x = false then (1 : ℝ) else 0)]
  ring

/-- Splitting a double sum over `W` into the positions of an injective sequence and the
`card W - m` remaining points. -/
lemma sum_pairs_le_of_injective {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ}
    (ι : Fin m → W) (hι : Function.Injective ι) (hW : Fintype.card W = m + 2)
    (f : W → W → ℝ) (hf : ∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) :
    (∑ x, ∑ y, f x y) ≤ (∑ i, ∑ j, f (ι i) (ι j)) + 4 * (m + 2) := by
  set I := univ.image ι
  have hI : I.card = m := by rw [card_image_of_injective _ hι]; simp
  have hIc : (univ \ I).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hW, hI]; omega
  have hrow : ∀ x, (∑ y, f x y) ≤ (∑ y ∈ I, f x y) + 2 := by
    intro x
    rw [← sum_sdiff (subset_univ I)]
    have : (∑ y ∈ univ \ I, f x y) ≤ 2 := by
      calc (∑ y ∈ univ \ I, f x y) ≤ ∑ _y ∈ univ \ I, (1 : ℝ) :=
            sum_le_sum fun y _ => (hf x y).2
        _ = 2 := by rw [sum_const, hIc]; norm_num
    linarith
  have h1 : (∑ x, ∑ y, f x y) ≤ ∑ x, ((∑ y ∈ I, f x y) + 2) := sum_le_sum fun x _ => hrow x
  have h2 : ∑ x, ((∑ y ∈ I, f x y) + 2) = (∑ x, ∑ y ∈ I, f x y) + 2 * (m + 2) := by
    rw [sum_add_distrib, sum_const, card_univ, hW]; ring
  have h3 : (∑ x, ∑ y ∈ I, f x y) ≤ (∑ x ∈ I, ∑ y ∈ I, f x y) + 2 * m := by
    rw [← sum_sdiff (subset_univ I)]
    have : (∑ x ∈ univ \ I, ∑ y ∈ I, f x y) ≤ 2 * m := by
      calc (∑ x ∈ univ \ I, ∑ y ∈ I, f x y) ≤ ∑ _x ∈ univ \ I, ∑ _y ∈ I, (1 : ℝ) :=
            sum_le_sum fun x _ => sum_le_sum fun y _ => (hf x y).2
        _ = 2 * m := by rw [sum_const, hIc]; simp [hI]
    linarith
  have h4 : (∑ x ∈ I, ∑ y ∈ I, f x y) = ∑ i, ∑ j, f (ι i) (ι j) := by
    rw [sum_image (fun a _ b _ h => hι h)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_image (fun a _ b _ h => hι h)]
  have : (2 : ℝ) * m ≤ 2 * (m + 2) := by linarith
  linarith

section Degrees

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- The degree of `w` is at least the number of sample positions adjacent to it. -/
lemma degree_ge_count {m : ℕ} (ι : Fin m → W) (hι : Function.Injective ι) (w : W) :
    (((univ.filter fun j => H.Adj w (ι j)).card : ℕ) : ℝ) ≤ H.degree w := by
  rw [← H.card_neighborFinset_eq_degree]
  have : (univ.filter fun j => H.Adj w (ι j)).card =
      ((univ.filter fun j => H.Adj w (ι j)).image ι).card :=
    (card_image_of_injective _ hι).symm
  rw [this]
  exact_mod_cast card_le_card (by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    simpa using (mem_filter.mp hj).2)

/-- Few low-degree vertices if many sample positions have high degree. -/
lemma card_low_le {m : ℕ} (ι : Fin m → W) (hι : Function.Injective ι) (X : ℝ) :
    (((univ.filter fun w => (H.degree w : ℝ) ≤ X).card : ℕ) : ℝ) +
      (((univ.filter fun j => X < (H.degree (ι j) : ℝ)).card : ℕ) : ℝ) ≤ Fintype.card W := by
  have hdisj : Disjoint (univ.filter fun w => (H.degree w : ℝ) ≤ X)
      ((univ.filter fun j => X < (H.degree (ι j) : ℝ)).image ι) := by
    rw [disjoint_left]
    intro w hw hw'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw'
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp hj).2
    linarith
  have := card_union_of_disjoint hdisj
  rw [card_image_of_injective _ hι] at this
  have hle := card_le_univ ((univ.filter fun w => (H.degree w : ℝ) ≤ X) ∪
      (univ.filter fun j => X < (H.degree (ι j) : ℝ)).image ι)
  rw [this] at hle
  exact_mod_cast hle

end Degrees

end NashWilliams18.Sampling

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Deterministic part of Lemma 11.6

If an injective sequence `ω` of vertices (other than `u, v`) avoids the bad events
(low sampled degrees, too few sampled high-degree vertices, too large sampled cuts), then the
induced graph on `S = {u, v} ∪ {ω j}` has large minimum degree and is not `σ/2`-extremal.
-/

namespace NashWilliams18.Sampling

open Finset

/-- An elementary estimate used for all degree bounds. -/
lemma frac_ge {a F N c : ℝ} (hN : 0 < N) (ha0 : 0 ≤ a) (haN : a ≤ N) (hF : c * N - 2 ≤ F) :
    a * c - 2 ≤ a * F / N := by
  rw [le_div_iff₀ hN]
  nlinarith [mul_le_mul_of_nonneg_left hF ha0]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Restricting a predicate to the vertices other than `u, v` loses at most two of them. -/
lemma card_filter_rest_ge (u v : V) (q : V → Prop) [DecidablePred q] :
    ((univ.filter q).card : ℝ) ≤ ((univ.filter fun b : Rest u v => q b.val).card : ℝ) + 2 := by
  have hsub : univ.filter q ⊆
      ((univ.filter fun b : Rest u v => q b.val).image Subtype.val) ∪ {u, v} := by
    intro x hx
    by_cases h : x ≠ u ∧ x ≠ v
    · apply mem_union_left
      exact mem_image.mpr ⟨⟨x, h⟩, by simpa using (mem_filter.mp hx).2, rfl⟩
    · apply mem_union_right
      simp only [not_and_or, not_not] at h
      rcases h with h | h <;> simp [h]
  have h1 := card_le_card hsub
  have h2 := card_union_le ((univ.filter fun b : Rest u v => q b.val).image Subtype.val)
    ({u, v} : Finset V)
  have h3 := card_image_le (s := univ.filter fun b : Rest u v => q b.val) (f := Subtype.val)
  have h4 : ({u, v} : Finset V).card ≤ 2 := card_le_two
  have : (univ.filter q).card ≤ (univ.filter fun b : Rest u v => q b.val).card + 2 := by omega
  exact_mod_cast this

lemma degree_le_filter_rest (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V) :
    (G.degree x : ℝ) ≤ ((univ.filter fun b : Rest u v => G.Adj x b.val).card : ℝ) + 2 := by
  have := card_filter_rest_ge u v (G.Adj x)
  rwa [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

omit [Fintype V] in
lemma mem_setOf_u (u v : V) {m : ℕ} (ω : Fin m → Rest u v) : u ∈ setOf u v ω := by
  simp [setOf]

omit [Fintype V] in
lemma mem_setOf_v (u v : V) {m : ℕ} (ω : Fin m → Rest u v) : v ∈ setOf u v ω := by
  simp [setOf]

omit [Fintype V] in
lemma mem_setOf_j (u v : V) {m : ℕ} (ω : Fin m → Rest u v) (j : Fin m) :
    (ω j).val ∈ setOf u v ω := by
  simp [setOf]

omit [Fintype V] in
lemma mem_setOf_cases {u v : V} {m : ℕ} {ω : Fin m → Rest u v} {x : V}
    (hx : x ∈ setOf u v ω) : x = u ∨ x = v ∨ ∃ j, x = (ω j).val := by
  simp only [setOf, mem_insert, mem_image, mem_univ, true_and] at hx
  rcases hx with h | h | ⟨j, hj⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨j, hj.symm⟩)

/-- The sample positions as vertices of `G[S]`. -/
def embS (u v : V) {m : ℕ} (ω : Fin m → Rest u v) : Fin m → ↥(setOf u v ω : Set V) :=
  fun j => ⟨(ω j).val, mem_setOf_j u v ω j⟩

omit [Fintype V] in
lemma embS_injective (u v : V) {m : ℕ} {ω : Fin m → Rest u v} (hω : Function.Injective ω) :
    Function.Injective (embS u v ω) := by
  intro a b h
  apply hω
  apply Subtype.ext
  have := congrArg Subtype.val h
  simpa [embS] using this

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
lemma induce_degree_ge {u v : V} {m : ℕ} {ω : Fin m → Rest u v} (hω : Function.Injective ω)
    (x : V) (hx : x ∈ setOf u v ω) :
    (((univ.filter fun j => G.Adj x (ω j).val).card : ℕ) : ℝ) ≤
      ((G.induce (setOf u v ω : Set V)).degree ⟨x, by simpa using hx⟩ : ℝ) := by
  have := degree_ge_count (G.induce (setOf u v ω : Set V)) (embS u v ω) (embS_injective u v hω)
    ⟨x, by simpa using hx⟩
  convert this using 4 <;> rfl


/-- Minimum degree of `G[S]`. -/
theorem mindeg_of_events {u v : V} {m : ℕ} {ω : Fin m → Rest u v}
    (hω : Function.Injective ω) {ε t : ℝ}
    (hNpos : 0 < (Fintype.card (Rest u v) : ℝ))
    (hNn : (Fintype.card (Rest u v) : ℝ) ≤ Fintype.card V)
    (hmN : (m : ℝ) ≤ Fintype.card (Rest u v)) (hm1 : 1 ≤ m)
    (hε38 : ε < 3 / 8) (ht : t ≤ ε * m / 8) (hmε : 5 ≤ ε * m)
    (hδ : (3 / 4 - ε) * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ))
    (hdeg : ∀ i, (m - 1) * ((univ.filter fun b : Rest u v => G.Adj (ω i).val b.val).card : ℝ) /
        Fintype.card (Rest u v) - t ≤
        (((univ.filter fun j => G.Adj (ω i).val (ω j).val).card : ℕ) : ℝ))
    (hu : ∀ x, x = u ∨ x = v →
      m * ((univ.filter fun b : Rest u v => G.Adj x b.val).card : ℝ) /
        Fintype.card (Rest u v) - t ≤
        (((univ.filter fun j => G.Adj x (ω j).val).card : ℕ) : ℝ)) :
    (3 / 4 - 2 * ε) * ((m : ℝ) + 2) ≤
      ((G.induce (setOf u v ω : Set V)).minDegree : ℝ) := by
  set Nr := (Fintype.card (Rest u v) : ℝ)
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hε0 : 0 < ε := by
    by_contra h; push_neg at h; nlinarith
  haveI : Nonempty ↥(setOf u v ω : Set V) := ⟨⟨u, by simpa using mem_setOf_u u v ω⟩⟩
  have hreal : ∀ y : ↥(setOf u v ω : Set V),
      (3 / 4 - 2 * ε) * ((m : ℝ) + 2) ≤ ((G.induce (setOf u v ω : Set V)).degree y : ℝ) := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ setOf u v ω := by simpa using hx
    have hdS := induce_degree_ge G hω x hx'
    have hFx := degree_le_filter_rest G u v x
    have hdx : (G.minDegree : ℝ) ≤ G.degree x := by exact_mod_cast G.minDegree_le_degree x
    have hc : 0 ≤ 3 / 4 - ε := by linarith
    have hF : (3 / 4 - ε) * Nr - 2 ≤
        ((univ.filter fun b : Rest u v => G.Adj x b.val).card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hNn hc]
    rcases mem_setOf_cases hx' with h | h | ⟨j, rfl⟩
    · have h1 := hu x (Or.inl h)
      have h2 := frac_ge hNpos (by positivity) hmN hF
      nlinarith
    · have h1 := hu x (Or.inr h)
      have h2 := frac_ge hNpos (by positivity) hmN hF
      nlinarith
    · have h1 := hdeg j
      have h2 := frac_ge hNpos (by linarith : (0 : ℝ) ≤ m - 1) (by linarith) hF
      nlinarith
  rcases le_or_gt (3 / 4 - 2 * ε) 0 with hneg | hpos
  · have : (3 / 4 - 2 * ε) * ((m : ℝ) + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    exact this.trans (by positivity)
  have hk := SimpleGraph.le_minDegree_of_forall_le_degree (G.induce (setOf u v ω : Set V))
    ⌈(3 / 4 - 2 * ε) * ((m : ℝ) + 2)⌉₊ fun y => Nat.ceil_le.mpr (hreal y)
  exact (Nat.le_ceil _).trans (by exact_mod_cast hk)


/-- Condition (i) of `σ/2`-extremality fails for `G[S]` when `G` has many high-degree vertices. -/
theorem not_ext_i_of_events {u v : V} (huv : u ≠ v) {m : ℕ} {ω : Fin m → Rest u v}
    (hω : Function.Injective ω) {σ t : ℝ}
    (hNpos : 0 < (Fintype.card (Rest u v) : ℝ))
    (hNn : (Fintype.card (Rest u v) : ℝ) ≤ Fintype.card V)
    (hmN : (m : ℝ) ≤ Fintype.card (Rest u v)) (hm1 : 1 ≤ m)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (ht : t ≤ σ * m / 8) (hmσ : 18 ≤ σ * m)
    (hB : σ * Fintype.card V <
      ((univ.filter fun x => (3 / 4 + σ) * (Fintype.card V : ℝ) < G.degree x).card : ℝ))
    (hdeg : ∀ i, (m - 1) * ((univ.filter fun b : Rest u v => G.Adj (ω i).val b.val).card : ℝ) /
        Fintype.card (Rest u v) - t ≤
        (((univ.filter fun j => G.Adj (ω i).val (ω j).val).card : ℕ) : ℝ))
    (hcnt : m * ((univ.filter fun b : Rest u v =>
          (3 / 4 + σ) * (Fintype.card V : ℝ) < G.degree b.val).card : ℝ) /
        Fintype.card (Rest u v) - t ≤
        (((univ.filter fun j => (3 / 4 + σ) * (Fintype.card V : ℝ) < G.degree (ω j).val).card :
          ℕ) : ℝ)) :
    ¬ ((1 - σ / 2) * (Fintype.card ↥(setOf u v ω : Set V) : ℝ) ≤
      ((univ.filter fun y => ((G.induce (setOf u v ω : Set V)).degree y : ℝ) ≤
        (3 / 4 + σ / 2) * (Fintype.card ↥(setOf u v ω : Set V) : ℝ)).card : ℝ)) := by
  set Nr := (Fintype.card (Rest u v) : ℝ)
  set n := (Fintype.card V : ℝ)
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hS : (Fintype.card ↥(setOf u v ω : Set V) : ℝ) = m + 2 := by
    simp [card_setOf huv ω hω]
  rw [hS]
  set X := (3 / 4 + σ / 2) * ((m : ℝ) + 2)
  have hlow := card_low_le (G.induce (setOf u v ω : Set V)) (embS u v ω)
    (embS_injective u v hω) X
  rw [hS] at hlow
  have hc : (0 : ℝ) ≤ 3 / 4 + σ := by linarith
  have hsub : (univ.filter fun j => (3 / 4 + σ) * n < G.degree (ω j).val) ⊆
      (univ.filter fun j => X < ((G.induce (setOf u v ω : Set V)).degree (embS u v ω j) : ℝ)) := by
    intro j hj
    have hj' := (mem_filter.mp hj).2
    simp only [mem_filter, mem_univ, true_and]
    have hdS := induce_degree_ge G hω (ω j).val (mem_setOf_j u v ω j)
    have hFx := degree_le_filter_rest G u v (ω j).val
    have hF : (3 / 4 + σ) * Nr - 2 ≤
        ((univ.filter fun b : Rest u v => G.Adj (ω j).val b.val).card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hNn hc]
    have h1 := hdeg j
    have h2 := frac_ge hNpos (by linarith : (0 : ℝ) ≤ m - 1) (by linarith) hF
    have : X < ((G.induce (setOf u v ω : Set V)).degree ⟨(ω j).val, by
        simpa using mem_setOf_j u v ω j⟩ : ℝ) := by
      simp only [X]; nlinarith
    exact this
  have hsubc := card_le_card hsub
  have hgc := card_filter_rest_ge u v (fun x => (3 / 4 + σ) * n < G.degree x)
  have hF : σ * Nr - 2 ≤ ((univ.filter fun b : Rest u v =>
      (3 / 4 + σ) * n < G.degree b.val).card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hNn hσ0.le]
  have h2 := frac_ge hNpos (by positivity) hmN hF
  have hsubr : (((univ.filter fun j => (3 / 4 + σ) * n < G.degree (ω j).val).card : ℕ) : ℝ) ≤
      (((univ.filter fun j => X <
        ((G.induce (setOf u v ω : Set V)).degree (embS u v ω j) : ℝ)).card : ℕ) : ℝ) := by
    exact_mod_cast hsubc
  intro hcon
  nlinarith

/-- Condition (ii) of `σ/2`-extremality fails for `G[S]` when all sampled cuts are small. -/
theorem not_ext_ii_of_events {u v : V} (huv : u ≠ v) {m : ℕ} {ω : Fin m → Rest u v}
    (hω : Function.Injective ω) {σ η K : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hη : η ≤ σ / 16) (hm4 : 4 ≤ m) (hmσ : 96 ≤ σ * m)
    (hKN : K / (Fintype.card (Rest u v) : ℝ) ^ 2 ≤ (1 - σ) * (1 + σ / 4) / 2)
    (hmc : ∀ a : Fin m → Bool, cutQ (G.comap (Subtype.val : Rest u v → V)) ω a <
      (m : ℝ) ^ 2 * (K / (Fintype.card (Rest u v) : ℝ) ^ 2) + η * (m : ℝ) ^ 2) :
    ¬ ∃ T : Finset ↥(setOf u v ω : Set V),
      (1 - σ / 2) * (Fintype.card ↥(setOf u v ω : Set V) : ℝ) ^ 2 / 4 ≤
        (cutSize (G.induce (setOf u v ω : Set V)) T : ℝ) := by
  rintro ⟨T, hT⟩
  have hSn : Fintype.card ↥(setOf u v ω : Set V) = m + 2 := by
    simp [card_setOf huv ω hω]
  have hS : (Fintype.card ↥(setOf u v ω : Set V) : ℝ) = m + 2 := by
    rw [hSn]; push_cast; ring
  rw [hS] at hT
  set X : ↥(setOf u v ω : Set V) → Bool := fun x => decide (x ∈ T)
  have h1 := cutSize_le_pairs (G.induce (setOf u v ω : Set V)) T
  have h2 := doubled_eq (fun x y => (G.induce (setOf u v ω : Set V)).Adj x y)
    (fun x y h => h.symm) X
  have hpairs : (∑ x, ∑ y, if (G.induce (setOf u v ω : Set V)).Adj x y ∧ x ∈ T ∧ y ∉ T
      then (1 : ℝ) else 0) = ∑ x, ∑ y, if (G.induce (setOf u v ω : Set V)).Adj x y ∧
        X x = true ∧ X y = false then (1 : ℝ) else 0 := by
    simp [X]
  have h3 := sum_pairs_le_of_injective (embS u v ω) (embS_injective u v hω) hSn
    (fun x y => if (G.induce (setOf u v ω : Set V)).Adj x y ∧ X x ≠ X y then (1 : ℝ) else 0)
    (fun x y => by constructor <;> split_ifs <;> norm_num)
  have h4 : (∑ i, ∑ j, if (G.induce (setOf u v ω : Set V)).Adj (embS u v ω i) (embS u v ω j) ∧
      X (embS u v ω i) ≠ X (embS u v ω j) then (1 : ℝ) else 0) =
      cutQ (G.comap (Subtype.val : Rest u v → V)) ω (fun j => X (embS u v ω j)) := by
    unfold cutQ; rfl
  have h5 := hmc (fun j => X (embS u v ω j))
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  have hKm := mul_le_mul_of_nonneg_left hKN hm0
  have hm4r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hmm := mul_le_mul_of_nonneg_right hmσ (by positivity : (0 : ℝ) ≤ m)
  have hηm := mul_le_mul_of_nonneg_right hη hm0
  nlinarith [sq_nonneg (σ * m)]

omit [DecidableEq V] in
lemma sum_subtype_le {p : V → Prop} [DecidablePred p] (φ : V → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    (∑ a : {x // p x}, φ a.val) ≤ ∑ x, φ x := by
  classical
  rw [← sum_image (s := (univ : Finset {x // p x})) (g := Subtype.val)
    (fun a _ b _ h => Subtype.ext h)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hφ x

/-- If every cut of `G` is small, every doubled cut of `G - u - v` is small. -/
lemma doubled_cut_rest_le (u v : V) {K : ℝ}
    (hcut : ∀ T : Finset V, (cutSize G T : ℝ) < K / 2) (X : Rest u v → Bool) :
    (∑ a, ∑ b, if (G.comap (Subtype.val : Rest u v → V)).Adj a b ∧ X a ≠ X b then (1 : ℝ)
      else 0) ≤ K := by
  set X' : V → Bool := fun x => if h : x ≠ u ∧ x ≠ v then X ⟨x, h⟩ else false
  have hX' : ∀ a : Rest u v, X' a.val = X a := fun a => by simp [X', a.2]
  have h0 : (∑ a, ∑ b, if (G.comap (Subtype.val : Rest u v → V)).Adj a b ∧ X a ≠ X b then
      (1 : ℝ) else 0) = ∑ a : Rest u v, ∑ b : Rest u v,
        (if G.Adj a.val b.val ∧ X' a.val ≠ X' b.val then (1 : ℝ) else 0) := by
    simp only [hX']; rfl
  have h1 : (∑ a : Rest u v, ∑ b : Rest u v,
      (if G.Adj a.val b.val ∧ X' a.val ≠ X' b.val then (1 : ℝ) else 0)) ≤
      ∑ x, ∑ y, (if G.Adj x y ∧ X' x ≠ X' y then (1 : ℝ) else 0) := by
    refine (sum_le_sum fun a _ => sum_subtype_le
      (fun y => if G.Adj a.val y ∧ X' a.val ≠ X' y then (1 : ℝ) else 0)
      (fun y => by split_ifs <;> norm_num)).trans ?_
    exact sum_subtype_le (fun x => ∑ y, if G.Adj x y ∧ X' x ≠ X' y then (1 : ℝ) else 0)
      (fun x => sum_nonneg fun y _ => by split_ifs <;> norm_num)
  have h2 := doubled_eq (fun x y => G.Adj x y) (fun x y h => h.symm) X'
  set T := univ.filter fun x => X' x = true
  have h3 : (∑ x, ∑ y, if G.Adj x y ∧ X' x = true ∧ X' y = false then (1 : ℝ) else 0) =
      ∑ x, ∑ y, if G.Adj x y ∧ x ∈ T ∧ y ∉ T then (1 : ℝ) else 0 := by
    simp [T]
  have h4 := pairs_le_cutSize G T
  have h5 := hcut T
  rw [h0]
  linarith

end NashWilliams18.Sampling

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Lemma 11.6 (random induced subgraphs of a non-extremal graph)

Proof of Lemma 11.6 of the paper, in counting form.  A uniformly random sequence `ω` of `m`
vertices (other than `u, v`) is considered; with probability at least `1 - ρ/2`
* every sampled vertex keeps about the expected number of sampled neighbours
  (`deg_lower`), and so do `u` and `v` (`count_lower`);
* if `G` has many vertices of degree above `(3/4 + σ) n`, the sample contains many of them
  (`count_lower`);
* if every cut of `G` is small, every cut of the sample is small (`maxcut_sample`, the direction
  of the estimability of max-cut, Theorem 11.4 of the paper, that the proof uses).

On these events the set `S = {u, v} ∪ {ω j}` is good (`mindeg_of_events`,
`not_ext_i_of_events`, `not_ext_ii_of_events`), and the conversion from sequences to sets is
`card_sets_ge`.
-/

namespace NashWilliams18

open Finset Pseudorandom NashWilliams18.Sampling

/-- A vertex set `S` is *good* (for `ε, σ`) if `G[S]` has minimum degree at least
`(3/4 - 2ε)|S|` and is not `σ/2`-extremal. -/
def IsGoodSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε σ : ℝ) (S : Finset V) : Prop :=
  (3 / 4 - 2 * ε) * (S.card : ℝ) ≤ ((G.induce (S : Set V)).minDegree : ℝ) ∧
    ¬ IsExtremal (σ / 2) (G.induce (S : Set V))

lemma isExtremal_of_one_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {σ : ℝ} (hσ : 1 ≤ σ) : IsExtremal σ G := by
  refine ⟨le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    (by positivity), ∅, le_trans ?_ (by positivity)⟩
  have : (1 - σ) * (Fintype.card V : ℝ) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Lemma 11.6** (counting form), proof. -/
theorem lemma_11_6_proof :
    ∀ ε ρ σ : ℝ, 0 < ε → 0 < ρ → 0 < σ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ n₁ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₁ ≤ Fintype.card V → (3 / 4 - ε) * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ) →
        ¬ IsExtremal σ G → ∀ u v, G.Adj u v →
        (1 - ρ) * ((Fintype.card V - 2).choose (k - 2) : ℝ) ≤
          ((((univ : Finset V).powersetCard k).filter
            (fun S => u ∈ S ∧ v ∈ S ∧ IsGoodSet G ε σ S)).card : ℝ) := by
  intro ε ρ σ hε hρ hσ
  rcases le_or_gt 1 σ with hσ1 | hσ1
  · exact ⟨0, fun k _ => ⟨0, fun V _ _ G _ _ _ hext => absurd (isExtremal_of_one_le G hσ1) hext⟩⟩
  set c := min ε σ / 8 with hc
  have hc0 : 0 < c := by positivity
  set η := min (ρ / 8) (σ / 16) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨m₀, N₀, hmc⟩ := maxcut_sample hη0
  obtain ⟨M₁, hM₁⟩ := eventually_pow_mul_exp_le 1 (c := c ^ 2 / (2 * (1 + c))) (by positivity)
    (ε := ρ / 16) (by positivity)
  refine ⟨⌈96 / σ⌉₊ + ⌈5 / ε⌉₊ + m₀ + M₁ + 6, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hmk : ⌈96 / σ⌉₊ + ⌈5 / ε⌉₊ + m₀ + M₁ + 4 ≤ m := by omega
  refine ⟨N₀ + 2 * m ^ 2 + ⌈20 / σ⌉₊ + 3, fun V _ _ G _ hn hδ hext u v huv => ?_⟩
  classical
  have huv' : u ≠ v := G.ne_of_adj huv
  have hN : Fintype.card (Rest u v) = Fintype.card V - 2 := card_rest huv'
  set n := Fintype.card V with hndef
  set N := Fintype.card (Rest u v) with hNdef
  have hNbig : N₀ + 2 * m ^ 2 + ⌈20 / σ⌉₊ + 1 ≤ N := by omega
  have hNr : (n : ℝ) = N + 2 := by
    have : N + 2 = n := by omega
    rw [← this]; push_cast; ring
  haveI : Nonempty (Rest u v) := Fintype.card_pos_iff.mp (by omega)
  have hm1 : 1 ≤ m := by omega
  have hm4 : 4 ≤ m := by omega
  have hσm : 96 ≤ σ * m := by
    have h1 : 96 / σ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈96 / σ⌉₊ ≤ m))
    rw [div_le_iff₀ hσ] at h1; linarith
  have hεm : 5 ≤ ε * m := by
    have h1 : 5 / ε ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈5 / ε⌉₊ ≤ m))
    rw [div_le_iff₀ hε] at h1; linarith
  have hσN : 20 ≤ σ * N := by
    have h1 : 20 / σ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈20 / σ⌉₊ ≤ N))
    rw [div_le_iff₀ hσ] at h1; linarith
  have h2m : 2 * m ^ 2 ≤ Fintype.card V - 2 := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNn : (N : ℝ) ≤ n := by rw [hNr]; linarith
  have hmN : (m : ℝ) ≤ N := by
    have : m ≤ N := by nlinarith
    exact_mod_cast this
  have hN4 : (4 : ℝ) ≤ N := by
    have : 4 ≤ N := by nlinarith
    exact_mod_cast this
  have hnN2 : (n : ℝ) ^ 2 ≤ (1 + σ / 4) * (N : ℝ) ^ 2 := by
    rw [hNr]; nlinarith [mul_le_mul_of_nonneg_right hσN hNpos.le]
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set t := c * (m : ℝ) with htdef
  have ht0 : 0 < t := by positivity
  have htε : t ≤ ε * m / 8 := by
    have : c ≤ ε / 8 := by rw [hc]; have := min_le_left ε σ; linarith
    nlinarith
  have htσ : t ≤ σ * m / 8 := by
    have : c ≤ σ / 8 := by rw [hc]; have := min_le_right ε σ; linarith
    nlinarith
  have hEeq : t ^ 2 / (2 * (m + t)) = c ^ 2 / (2 * (1 + c)) * m := by
    rw [htdef]; field_simp
  have hmE : (m : ℝ) * Real.exp (-(t ^ 2 / (2 * (m + t)))) ≤ ρ / 32 := by
    have := hM₁ m (by omega)
    rw [hEeq]
    rw [pow_one] at this
    linarith
  have hE : Real.exp (-(t ^ 2 / (2 * (m + t)))) ≤ ρ / 32 :=
    le_trans (le_mul_of_one_le_left (Real.exp_pos _).le hmr) hmE
  have hP := unif_isPMF (ι := Fin m) (α := Rest u v)
  have hcardS : ∀ ω : Fin m → Rest u v, Function.Injective ω →
      ((setOf u v ω).card : ℝ) = m + 2 := fun ω hω => by
    rw [card_setOf huv' ω hω]; push_cast; ring
  have hmindeg : ∀ ω : Fin m → Rest u v, Function.Injective ω →
      (∀ i, (m - 1) * ((univ.filter fun b : Rest u v => G.Adj (ω i).val b.val).card : ℝ) /
        Fintype.card (Rest u v) - t ≤
        (((univ.filter fun j => G.Adj (ω i).val (ω j).val).card : ℕ) : ℝ)) →
      (m * ((univ.filter fun b : Rest u v => G.Adj u b.val).card : ℝ) /
        Fintype.card (Rest u v) - t ≤
        (((univ.filter fun j => G.Adj u (ω j).val).card : ℕ) : ℝ)) →
      (m * ((univ.filter fun b : Rest u v => G.Adj v b.val).card : ℝ) /
        Fintype.card (Rest u v) - t ≤
        (((univ.filter fun j => G.Adj v (ω j).val).card : ℕ) : ℝ)) →
      (3 / 4 - 2 * ε) * ((setOf u v ω).card : ℝ) ≤
        ((G.induce (setOf u v ω : Set V)).minDegree : ℝ) := by
    intro ω hω hd hu hv
    rw [hcardS ω hω]
    rcases lt_or_ge ε (3 / 8) with h38 | h38
    · refine mindeg_of_events G hω ?_ ?_ ?_ hm1 h38 htε hεm ?_ ?_ ?_
      · exact hNpos
      · exact hNn
      · exact hmN
      · exact hδ
      · exact hd
      · rintro x (rfl | rfl) <;> assumption
    · have : (3 / 4 - 2 * ε) * ((m : ℝ) + 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith only [h38]) (by linarith only [hmr])
      exact this.trans (Nat.cast_nonneg _)
  have hfinal : ∀ (Bad : (Fin m → Rest u v) → Prop),
      pProb (unif (Fin m) (Rest u v)) Bad ≤ ρ / 2 →
      (∀ ω : Fin m → Rest u v, Function.Injective ω → ¬ Bad ω → IsGoodSet G ε σ (setOf u v ω)) →
      (1 - ρ) * ((Fintype.card V - 2).choose (m + 2 - 2) : ℝ) ≤
        ((((univ : Finset V).powersetCard (m + 2)).filter
          (fun S => u ∈ S ∧ v ∈ S ∧ IsGoodSet G ε σ S)).card : ℝ) := by
    intro Bad hBad hgood
    have := card_sets_ge huv' m h2m (fun S => IsGoodSet G ε σ S) Bad (ρ / 2) hBad hgood
    rw [show m + 2 - 2 = m by omega]
    convert this using 2
    ring
  unfold IsExtremal at hext
  rw [not_and_or] at hext
  rcases hext with hi | hii
  · -- many high-degree vertices
    have hB : σ * n < ((univ.filter fun x => (3 / 4 + σ) * (n : ℝ) < G.degree x).card : ℝ) := by
      push_neg at hi
      have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
        (fun x => (G.degree x : ℝ) ≤ (3 / 4 + σ) * n)
      have h2 : (univ.filter fun x => ¬ ((G.degree x : ℝ) ≤ (3 / 4 + σ) * n)) =
          univ.filter fun x => (3 / 4 + σ) * (n : ℝ) < G.degree x := by
        ext x; simp
      rw [h2, card_univ] at h1
      have h3 : ((univ.filter fun x => (G.degree x : ℝ) ≤ (3 / 4 + σ) * n).card : ℝ) +
          ((univ.filter fun x => (3 / 4 + σ) * (n : ℝ) < G.degree x).card : ℝ) = n := by
        exact_mod_cast h1
      linarith
    have hBP := count_lower (α := Rest u v) m
      (fun b : Rest u v => (3 / 4 + σ) * (n : ℝ) < G.degree b.val) t ht0
    refine hfinal (fun ω => (∃ i, (((univ.filter fun j => G.Adj (ω i).val (ω j).val).card : ℕ) : ℝ) <
        (m - 1) * ((univ.filter (fun b : Rest u v => G.Adj (ω i).val b.val)).card : ℝ) /
          Fintype.card (Rest u v) - t) ∨
      ((((univ.filter fun j => G.Adj u (ω j).val).card : ℕ) : ℝ) <
        m * ((univ.filter fun b : Rest u v => G.Adj u b.val).card : ℝ) /
          Fintype.card (Rest u v) - t) ∨
      ((((univ.filter fun j => G.Adj v (ω j).val).card : ℕ) : ℝ) <
        m * ((univ.filter fun b : Rest u v => G.Adj v b.val).card : ℝ) /
          Fintype.card (Rest u v) - t) ∨
      ((((univ.filter fun j => (3 / 4 + σ) * (n : ℝ) < G.degree (ω j).val).card : ℕ) : ℝ) <
        m * ((univ.filter fun b : Rest u v => (3 / 4 + σ) * (n : ℝ) < G.degree b.val).card : ℝ) /
          Fintype.card (Rest u v) - t)) ?_ ?_
    · have hdegP := deg_lower (α := Rest u v) m (fun a b => G.Adj a.val b.val)
        (fun a => G.loopless.irrefl _) t ht0
      have huP := count_lower (α := Rest u v) m (fun b => G.Adj u b.val) t ht0
      have hvP := count_lower (α := Rest u v) m (fun b => G.Adj v b.val) t ht0
      refine (pProb_or_le hP _ _).trans ?_
      refine (add_le_add hdegP ((pProb_or_le hP _ _).trans (add_le_add huP
        ((pProb_or_le hP _ _).trans (add_le_add hvP hBP))))).trans ?_
      linarith only [hmE, hE, hρ]
    · intro ω hω hnb
      simp only [not_or, not_exists, not_lt] at hnb
      obtain ⟨hd, hu, hv, hb⟩ := hnb
      refine ⟨hmindeg ω hω hd hu hv, fun hX => ?_⟩
      exact not_ext_i_of_events G huv' hω hNpos hNn hmN hm1 hσ hσ1 htσ (by linarith) hB hd hb
        hX.1
  · -- all cuts are small
    have hcut : ∀ T : Finset V, (cutSize G T : ℝ) < ((1 - σ) * (n : ℝ) ^ 2 / 2) / 2 := by
      intro T
      push_neg at hii
      have := hii T
      linarith only [this]
    have hKX := doubled_cut_rest_le G u v hcut
    have hσ' : 0 ≤ 1 - σ := by linarith only [hσ1]
    have hK0 : 0 ≤ (1 - σ) * (n : ℝ) ^ 2 / 2 := by positivity
    have hmcP := hmc m (by omega) (Rest u v) (G.comap (Subtype.val : Rest u v → V)) _
      (by omega) hK0 hKX
    have hKN : (1 - σ) * (n : ℝ) ^ 2 / 2 / (Fintype.card (Rest u v) : ℝ) ^ 2 ≤
        (1 - σ) * (1 + σ / 4) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hnN2 hσ']
    have hηρ : η ≤ ρ / 8 := min_le_left _ _
    have hησ : η ≤ σ / 16 := min_le_right _ _
    refine hfinal (fun ω => (∃ i, (((univ.filter fun j => G.Adj (ω i).val (ω j).val).card : ℕ) : ℝ) <
        (m - 1) * ((univ.filter (fun b : Rest u v => G.Adj (ω i).val b.val)).card : ℝ) /
          Fintype.card (Rest u v) - t) ∨
      ((((univ.filter fun j => G.Adj u (ω j).val).card : ℕ) : ℝ) <
        m * ((univ.filter fun b : Rest u v => G.Adj u b.val).card : ℝ) /
          Fintype.card (Rest u v) - t) ∨
      ((((univ.filter fun j => G.Adj v (ω j).val).card : ℕ) : ℝ) <
        m * ((univ.filter fun b : Rest u v => G.Adj v b.val).card : ℝ) /
          Fintype.card (Rest u v) - t) ∨
      (∃ a : Fin m → Bool, (m : ℝ) ^ 2 * ((1 - σ) * (n : ℝ) ^ 2 / 2 /
          (Fintype.card (Rest u v) : ℝ) ^ 2) + η * (m : ℝ) ^ 2 ≤
        cutQ (G.comap (Subtype.val : Rest u v → V)) ω a)) ?_ ?_
    · have hdegP := deg_lower (α := Rest u v) m (fun a b => G.Adj a.val b.val)
        (fun a => G.loopless.irrefl _) t ht0
      have huP := count_lower (α := Rest u v) m (fun b => G.Adj u b.val) t ht0
      have hvP := count_lower (α := Rest u v) m (fun b => G.Adj v b.val) t ht0
      refine (pProb_or_le hP _ _).trans ?_
      refine (add_le_add hdegP ((pProb_or_le hP _ _).trans (add_le_add huP
        ((pProb_or_le hP _ _).trans (add_le_add hvP hmcP))))).trans ?_
      linarith only [hmE, hE, hρ, hηρ]
    · intro ω hω hnb
      simp only [not_or, not_exists, not_lt, not_le] at hnb
      obtain ⟨hd, hu, hv, hb⟩ := hnb
      refine ⟨hmindeg ω hω hd hu hv, fun hX => ?_⟩
      exact not_ext_ii_of_events G huv' hω hσ hσ1 hησ hm4 hσm hKN hb hX.2


end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# The end of the proof of Theorem 10.9

`finish`: if some pair `(u₂, v₂) ∈ E₂` has both endpoints in about `n/2` pairs of `E₂ ∩ H`, then
`G` is `σ`-extremal.  Indeed the two neighbourhoods are disjoint (triangle-covering), all their
vertices have small degree, and the neighbourhood of `u₂` spans few edges by Proposition 10.8,
so that it is one side of a large cut.
-/

namespace NashWilliams.Frac

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (φ : Sym2 V → ℝ)

/-- Number of neighbours of `x` inside `X`, versus the degree. -/
lemma degree_split (x : V) (X : Finset V) :
    (G.degree x : ℝ) = ((univ.filter fun y => G.Adj x y ∧ y ∈ X).card : ℝ) +
      ((univ.filter fun y => G.Adj x y ∧ y ∉ X).card : ℝ) := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  have h := card_filter_add_card_filter_not (s := univ.filter (G.Adj x)) (fun y => y ∈ X)
  rw [filter_filter, filter_filter] at h
  exact_mod_cast h.symm

/-- The crossing pairs of a cut, counted from one side. -/
lemma cutSize_ge_sum (X : Finset V) :
    (∑ x ∈ X, ((univ.filter fun y => G.Adj x y ∧ y ∉ X).card : ℝ)) ≤
      (NashWilliams18.cutSize G X : ℝ) := by
  refine le_trans (le_of_eq ?_) (NashWilliams18.Sampling.pairs_le_cutSize G X)
  have : ∀ x, (∑ y, if G.Adj x y ∧ x ∈ X ∧ y ∉ X then (1 : ℝ) else 0) =
      if x ∈ X then ((univ.filter fun y => G.Adj x y ∧ y ∉ X).card : ℝ) else 0 := by
    intro x
    split_ifs with hx
    · rw [card_filter]; push_cast; simp [hx]
    · simp [hx]
  rw [sum_congr rfl fun x _ => this x, sum_ite_mem, univ_inter]

/-- **End of the proof of Theorem 10.9.** -/
theorem finish {ε t α r κ s ζ F₀ : ℝ} (H : Setting G φ ε t α r κ s ζ F₀) {σ ι L : ℝ}
    (hn1 : 1 ≤ ι * Fintype.card V) (hdeg : 2 * t + ε ≤ σ) (hi : 1 - σ ≤ 2 * L - ι)
    (hM : 0 ≤ 3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι)
    (hcut : (1 - σ) / 4 ≤ (L - ι) * (3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι))
    {u₂ v₂ : V} (h : (u₂, v₂) ∈ E2 G φ t)
    (hX : L * Fintype.card V - 1 / 2 ≤ ((nbr2 G φ t F₀ (3 / 4) u₂).card : ℝ))
    (hY : L * Fintype.card V - 1 / 2 ≤ ((nbr2 G φ t F₀ (3 / 4) v₂).card : ℝ)) :
    NashWilliams18.IsExtremal σ G := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set X := nbr2 G φ t F₀ (3 / 4) u₂
  set Y := nbr2 G φ t F₀ (3 / 4) v₂
  have hF := H.F₀pos
  obtain ⟨huv, hneg⟩ := (mem_negPairs G φ).1 (E2_subset G φ t h)
  simp (config := { failIfUnchanged := false }) only at huv hneg
  have memX : ∀ x ∈ X, (u₂, x) ∈ E2 G φ t ∧ 3 / 4 * F₀ ≤ negW φ (u₂, x) := by
    intro x hx; simp only [X, nbr2, mem_filter, mem_univ, true_and] at hx; exact hx
  have memY : ∀ x ∈ Y, (v₂, x) ∈ E2 G φ t ∧ 3 / 4 * F₀ ≤ negW φ (v₂, x) := by
    intro x hx; simp only [Y, nbr2, mem_filter, mem_univ, true_and] at hx; exact hx
  have hdisj : Disjoint X Y := by
    rw [disjoint_left]; intro x hx hy
    obtain ⟨h1, h2⟩ := (mem_negPairs G φ).1 (E2_subset G φ t (memX x hx).1)
    obtain ⟨h3, h4⟩ := (mem_negPairs G φ).1 (E2_subset G φ t (memY x hy).1)
    simp (config := { failIfUnchanged := false }) only at h1 h2 h3 h4
    have := H.hφ.cov u₂ v₂ x huv h1 h3
    linarith
  refine ⟨?_, X, ?_⟩
  · -- many vertices of small degree
    have hsub : X ∪ Y ⊆ univ.filter (fun v => (G.degree v : ℝ) ≤ (3 / 4 + σ) * Fintype.card V) := by
      intro x hx
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      rcases mem_union.1 hx with hx | hx
      · have := degree_le_of_E2 G φ H (Or.inr (memX x hx).1)
        nlinarith
      · have := degree_le_of_E2 G φ H (Or.inr (memY x hx).1)
        nlinarith
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at this
    have h' : (X.card : ℝ) + Y.card ≤
        ((univ.filter (fun v => (G.degree v : ℝ) ≤ (3 / 4 + σ) * Fintype.card V)).card : ℝ) := by
      exact_mod_cast this
    have : (1 - σ) * n ≤ (2 * L - ι) * n := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
    linarith
  · -- the cut `(X, V ∖ X)`
    have hper : ∀ x ∈ X, (3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι) * n ≤
        ((univ.filter fun y => G.Adj x y ∧ y ∉ X).card : ℝ) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := memX x hx
      obtain ⟨A, hA⟩ := H.bip _ hx1 (mem_HH_of_E2 G φ le_rfl hF hx1 hx2)
      simp (config := { failIfUnchanged := false }) only at hA
      have hob := card_obtuse_le G φ H.hφ H.hr.le H.hαr hA u₂ (fun y hy => ((mem_cn G).1 hy).1)
      have hsub : (univ.filter fun y => G.Adj x y ∧ y ∈ X) ⊆
          (cn G u₂ x).filter fun y => φ s(u₂, y) < 0 := by
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        obtain ⟨h1, h2⟩ := (mem_negPairs G φ).1 (E2_subset G φ t (memX y hy.2).1)
        simp (config := { failIfUnchanged := false }) only at h1 h2
        rw [mem_filter, mem_cn G]
        exact ⟨⟨h1, hy.1⟩, h2⟩
      have hs := card_le_card hsub
      have hs' : ((univ.filter fun y => G.Adj x y ∧ y ∈ X).card : ℝ) ≤
          (((cn G u₂ x).filter fun y => φ s(u₂, y) < 0).card : ℝ) := by exact_mod_cast hs
      have hc := H.cn_le _ hx1
      simp (config := { failIfUnchanged := false }) only at hc
      have hsplit := degree_split G x X
      have hdeg : (G.minDegree : ℝ) ≤ G.degree x := by exact_mod_cast G.minDegree_le_degree x
      have hδ := H.δ
      have hr := H.hr
      have : (1 / 2 + r) * ((cn G u₂ x).card : ℝ) ≤ (1 / 2 + r) * ((1 / 2 + 2 * t) * n) :=
        mul_le_mul_of_nonneg_left hc (by linarith)
      nlinarith
    have hsum : ∑ x ∈ X, (3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι) * n ≤
        ∑ x ∈ X, ((univ.filter fun y => G.Adj x y ∧ y ∉ X).card : ℝ) := sum_le_sum hper
    rw [sum_const, nsmul_eq_mul] at hsum
    have hcs := cutSize_ge_sum G X
    set M := 3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hXc : (L - ι) * n ≤ X.card := by nlinarith
    have : (L - ι) * n * (M * n) ≤ X.card * (M * n) :=
      mul_le_mul_of_nonneg_right hXc (mul_nonneg hM hn0)
    have : (1 - σ) / 4 * n ^ 2 ≤ (L - ι) * M * n ^ 2 :=
      mul_le_mul_of_nonneg_right hcut (sq_nonneg _)
    have e : (1 - σ) * n ^ 2 / 4 = (1 - σ) / 4 * n ^ 2 := by ring
    rw [e]
    nlinarith

end NashWilliams.Frac

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Theorem 10.9, Case II (Claims 10.9.5, 10.9.7 and 10.9.8)

One side `A₀` of the balanced bipartition of the heaviest pair `f₀ = (u₀, v₀) ∈ E₂` spans at least
`β n²/2` edges.  We find successively

* `u₁ ∈ A₀` with many neighbours in `A₀` and a partner `v₁` with `f₁ = (u₁, v₁) ∈ E₂`
  (`step_u1v1`);
* a `u₁`-obtuse vertex `u₂` of `f₁` to which the gadget applies (`step_u2`);
* a `v₁`-obtuse vertex `v₂` of `f₂ = (v₁, u₂)` to which the gadget applies (`step_v2`),

so that `(u₂, v₂)` satisfies the hypotheses of `finish`.
-/

namespace NashWilliams.Frac

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (φ : Sym2 V → ℝ)

omit [Fintype V] in
lemma exists_mem_not_mem_of_card_lt {T U : Finset V} (h : (U.card : ℝ) < T.card) :
    ∃ x ∈ T, x ∉ U := by
  by_contra hc
  push_neg at hc
  have := card_le_card (show T ⊆ U from hc)
  have : (T.card : ℝ) ≤ U.card := by exact_mod_cast this
  linarith

omit [Fintype V] in
lemma card_union3_le (A B C : Finset V) :
    ((A ∪ B ∪ C).card : ℝ) ≤ A.card + B.card + C.card := by
  have h1 := card_union_le (A ∪ B) C
  have h2 := card_union_le A B
  have : (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := by omega
  exact_mod_cast this

omit [Fintype V] in
lemma card_union4_le (A B C D : Finset V) :
    ((A ∪ B ∪ C ∪ D).card : ℝ) ≤ A.card + B.card + C.card + D.card := by
  have h1 := card_union_le (A ∪ B ∪ C) D
  have h2 := card_union_le (A ∪ B) C
  have h3 := card_union_le A B
  have : (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by omega
  exact_mod_cast this

omit [DecidableEq V] in
lemma card_pos_of_iota {ι : ℝ} (hn1 : 1 ≤ ι * Fintype.card V) : (0 : ℝ) < Fintype.card V := by
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card V)).eq_or_lt with h | h
  · rw [← h] at hn1; simp at hn1; linarith
  · exact h

open Classical in
/-- Claim 10.9.5, first part: the pair `f₁ = (u₁, v₁)`. -/
lemma step_u1v1 {ε t α r κ s ζ F₀ : ℝ} (H : Setting G φ ε t α r κ s ζ F₀) {β ι : ℝ}
    {u0 v0 : V} {A0 : Finset V} (hF0 : F₀ ≤ negW φ (u0, v0)) (hA0 : IsBalBip G φ α u0 v0 A0)
    (hin : β * (Fintype.card V : ℝ) ^ 2 ≤ ∑ x ∈ A0, ((A0.filter (G.Adj x)).card : ℝ))
    (hn1 : 1 ≤ ι * Fintype.card V)
    (C1 : α / (2 * r) + ζ < β / 2) (C2 : α / (2 * r) + ζ + ι / 2 < 1 / 4 - ε - r - s) :
    ∃ u1 v1, u1 ∈ A0 ∧ β / 2 * Fintype.card V ≤ ((A0.filter (G.Adj u1)).card : ℝ) ∧
      u1 ∉ SS G φ t F₀ s ∧ v1 ∉ SS G φ t F₀ s ∧ IsNormalV G φ α r u0 v0 A0 v1 ∧
      v1 ∉ A0 ∧ (u1, v1) ∈ E2 G φ t ∧ (1 - α) * F₀ ≤ negW φ (u1, v1) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnpos : 0 < n := card_pos_of_iota hn1
  have hF := H.F₀pos
  have hα := H.hα
  have hα0 := H.hα0
  have hr := H.hr
  have hε0 := H.hε0
  have hS : ((SS G φ t F₀ s).card : ℝ) ≤ ζ * n := H.S_le
  have hζ : 0 ≤ ζ := by
    by_contra h; push_neg at h
    have : ζ * n < 0 := mul_neg_of_neg_of_pos h hnpos
    have : (0 : ℝ) ≤ (SS G φ t F₀ s).card := Nat.cast_nonneg _
    linarith
  have hν : 0 ≤ α / (2 * r) := by positivity
  have hβ : 0 ≤ β := by linarith
  -- the set `U` of vertices with many neighbours in `A₀`
  set U := A0.filter fun w => β / 2 * n ≤ ((A0.filter (G.Adj w)).card : ℝ)
  have hU : β / 2 * n ≤ U.card := by
    have hsplit := sum_filter_add_sum_filter_not A0
      (fun w => β / 2 * n ≤ ((A0.filter (G.Adj w)).card : ℝ))
      (fun x => ((A0.filter (G.Adj x)).card : ℝ))
    have h1 : ∑ x ∈ U, ((A0.filter (G.Adj x)).card : ℝ) ≤ U.card * n := by
      have : ∀ x ∈ U, ((A0.filter (G.Adj x)).card : ℝ) ≤ n := fun x _ => by
        rw [hn]; exact_mod_cast card_le_univ _
      have := sum_le_sum this
      rw [sum_const, nsmul_eq_mul] at this; exact this
    have h2 : ∑ x ∈ A0.filter (fun w => ¬ (β / 2 * n ≤ ((A0.filter (G.Adj w)).card : ℝ))),
        ((A0.filter (G.Adj x)).card : ℝ) ≤ n * (β / 2 * n) := by
      have : ∀ x ∈ A0.filter (fun w => ¬ (β / 2 * n ≤ ((A0.filter (G.Adj w)).card : ℝ))),
          ((A0.filter (G.Adj x)).card : ℝ) ≤ β / 2 * n := fun x hx => by
        rw [mem_filter] at hx; push_neg at hx; exact hx.2.le
      have h3 := sum_le_sum this
      rw [sum_const, nsmul_eq_mul] at h3
      have h4 : ((A0.filter (fun w => ¬ (β / 2 * n ≤ ((A0.filter (G.Adj w)).card : ℝ)))).card : ℝ)
          ≤ n := by rw [hn]; exact_mod_cast card_le_univ _
      have := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ β / 2 * n)
      linarith
    have : β * n ^ 2 ≤ U.card * n + n * (β / 2 * n) := by linarith
    have : β / 2 * n * n ≤ U.card * n := by nlinarith
    exact le_of_mul_le_mul_right this hnpos
  -- choose `u₁`
  set NN0 := nnSet G φ α r u0 v0 A0
  have hNN0 : (NN0.card : ℝ) ≤ α / (2 * r) * n := card_NN_le G φ H hA0
  obtain ⟨u1, hu1U, hu1bad⟩ := exists_mem_not_mem_of_card_lt (T := U) (U := NN0 ∪ SS G φ t F₀ s) (by
    have := card_union_le NN0 (SS G φ t F₀ s)
    have : ((NN0 ∪ SS G φ t F₀ s).card : ℝ) ≤ NN0.card + (SS G φ t F₀ s).card := by
      exact_mod_cast this
    have : (α / (2 * r) + ζ) * n < β / 2 * n := mul_lt_mul_of_pos_right C1 hnpos
    linarith)
  rw [mem_union, not_or] at hu1bad
  obtain ⟨hu1A, hu1d⟩ := mem_filter.1 hu1U
  have hu1cn : u1 ∈ cn G u0 v0 := hA0.1 hu1A
  have hu1N := isNormalV_of_not_mem_nnSet G φ hu1cn hu1bad.1
  -- choose `v₁`
  have hgood := card_good_partners G φ hA0 hu1N hu1bad.2
  have hc0 : (1 / 2 - 2 * ε) * n ≤ (cn G u0 v0).card := (cn_bounds_of_minDegree G H.δ u0 v0).1
  have hcle : ((cn G u0 v0).card : ℝ) ≤ n := card_cn_le G u0 v0
  have hrc : r * ((cn G u0 v0).card : ℝ) ≤ r * n := mul_le_mul_of_nonneg_left hcle hr.le
  obtain ⟨v1, hv1T, hv1bad⟩ := exists_mem_not_mem_of_card_lt
    (T := (otherSide G u0 v0 A0 u1).filter fun b =>
      NormalPair G φ α u0 v0 u1 b ∧ b ∉ qpAt G φ t F₀ u1) (U := NN0 ∪ SS G φ t F₀ s) (by
    have := card_union_le NN0 (SS G φ t F₀ s)
    have : ((NN0 ∪ SS G φ t F₀ s).card : ℝ) ≤ NN0.card + (SS G φ t F₀ s).card := by
      exact_mod_cast this
    have : (α / (2 * r) + ζ + ι / 2) * n < (1 / 4 - ε - r - s) * n :=
      mul_lt_mul_of_pos_right C2 hnpos
    nlinarith)
  rw [mem_union, not_or] at hv1bad
  rw [mem_filter] at hv1T
  have hv1o : v1 ∈ cn G u0 v0 \ A0 := by
    have := hv1T.1; unfold otherSide at this; rwa [if_pos hu1A] at this
  have hv1cn := (mem_sdiff.1 hv1o).1
  have hv1N := isNormalV_of_not_mem_nnSet G φ hv1cn hv1bad.1
  have hlam : 3 / 4 * F₀ ≤ (1 - α) * (1 * F₀) := by nlinarith
  obtain ⟨hE, hw⟩ := mem_E2_of_normal G φ H hlam (by linarith) hv1T.2.1 hv1T.2.2
  exact ⟨u1, v1, hu1A, hu1d, hu1bad.2, hv1bad.2, hv1N, (mem_sdiff.1 hv1o).2, hE, by linarith⟩

lemma aux_rho1 {α : ℝ} (h0 : 0 ≤ α) (h : α ≤ 1 / 100) : 9 / 10 ≤ (1 - α) * (1 - α) := by
  nlinarith

lemma aux_rho2 {α κ : ℝ} (h0 : 0 ≤ α) (h : α ≤ 1 / 100) (k0 : 0 ≤ κ) (k : κ ≤ 1 / 100) :
    9 / 10 ≤ (1 - κ) * ((1 - α) + (1 - α)) - 1 := by
  nlinarith

lemma aux_rho3 {α : ℝ} (h0 : 0 ≤ α) (h : α ≤ 1 / 100) : 3 / 4 ≤ (1 - α) * (1 - α) := by
  nlinarith

lemma aux_rho4 {α κ : ℝ} (h0 : 0 ≤ α) (h : α ≤ 1 / 100) (k0 : 0 ≤ κ) (k : κ ≤ 1 / 100) :
    3 / 4 ≤ (1 - κ) * ((1 - α) + 9 / 10) - 1 := by
  nlinarith

open Classical in
/-- Claims 10.9.5 (second part) and 10.9.7: the vertex `u₂`. -/
lemma step_u2 {ε t α r κ s ζ F₀ : ℝ} (H : Setting G φ ε t α r κ s ζ F₀) {β ι : ℝ}
    {u0 v0 : V} {A0 : Finset V} (hF0 : F₀ ≤ negW φ (u0, v0)) (hn1 : 1 ≤ ι * Fintype.card V)
    {u1 v1 : V} (hu1d : β / 2 * Fintype.card V ≤ ((A0.filter (G.Adj u1)).card : ℝ))
    (hu1S : u1 ∉ SS G φ t F₀ s) (hv1N : IsNormalV G φ α r u0 v0 A0 v1) (hv1A : v1 ∉ A0)
    (hv1S : v1 ∉ SS G φ t F₀ s) (hf1 : (u1, v1) ∈ E2 G φ t) (hw1 : (1 - α) * F₀ ≤ negW φ (u1, v1))
    (C3 : α / (2 * r) + κ + ζ + s < β / 2 - r) :
    ∃ u2, u2 ∉ SS G φ t F₀ s ∧ (v1, u2) ∈ E2 G φ t ∧ (1 - α) * F₀ ≤ negW φ (v1, u2) ∧
      (1 / 2 - ε - t - r - 3 * s - κ) * Fintype.card V - 1 / 2 ≤
        ((nbr2 G φ t F₀ (9 / 10) u2).card : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnpos : 0 < n := card_pos_of_iota hn1
  have hF := H.F₀pos
  have hα := H.hα
  have hα0 := H.hα0
  have hκ := H.hκ
  have hκ0 := H.hκ0
  have hr := H.hr
  -- the bipartition of `f₁`
  obtain ⟨A1, hA1⟩ := H.bip _ hf1 (mem_HH_of_E2 G φ (ρ := 1 - α) (by linarith) hF hf1 hw1)
  simp (config := { failIfUnchanged := false }) only at hA1
  -- normal partners of `v₁` in `A₀`
  have hoth : otherSide G u0 v0 A0 v1 = A0 := by unfold otherSide; rw [if_neg hv1A]
  have hbadv1 : ((A0.filter fun b => ¬ NormalPair G φ α u0 v0 v1 b).card : ℝ) ≤ r * n := by
    have h := hv1N; unfold IsNormalV at h; rw [hoth] at h
    have hcle : ((cn G u0 v0).card : ℝ) ≤ n := card_cn_le G u0 v0
    have := mul_le_mul_of_nonneg_left hcle hr.le
    linarith
  set T := (A0.filter (G.Adj u1)).filter fun b => NormalPair G φ α u0 v0 v1 b
  have hT : (β / 2 - r) * n ≤ T.card := by
    have hsub : A0.filter (G.Adj u1) ⊆ T ∪ A0.filter fun b => ¬ NormalPair G φ α u0 v0 v1 b := by
      intro x hx
      by_cases h : NormalPair G φ α u0 v0 v1 x
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨(mem_filter.1 hx).1, h⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have : ((A0.filter (G.Adj u1)).card : ℝ) ≤ T.card +
        ((A0.filter fun b => ¬ NormalPair G φ α u0 v0 v1 b).card : ℝ) := by exact_mod_cast this
    linarith
  -- the bad vertices
  set NN1 := nnSet G φ α r u1 v1 A1
  have hNN1 : (NN1.card : ℝ) ≤ α / (2 * r) * n := card_NN_le G φ H hA1
  have hUC1 := H.clean _ hf1
  simp (config := { failIfUnchanged := false }) only at hUC1
  have hS : ((SS G φ t F₀ s).card : ℝ) ≤ ζ * n := H.S_le
  have hQ : ((qpAt G φ t F₀ v1).card : ℝ) < s * n := card_qpAt_lt G φ hv1S
  obtain ⟨u2, hu2T, hu2bad⟩ := exists_mem_not_mem_of_card_lt (T := T)
    (U := NN1 ∪ (ucSet G φ κ u1 v1) ∪ SS G φ t F₀ s ∪ qpAt G φ t F₀ v1) (by
      have := card_union4_le NN1 (ucSet G φ κ u1 v1) (SS G φ t F₀ s) (qpAt G φ t F₀ v1)
      have : (α / (2 * r) + κ + ζ + s) * n < (β / 2 - r) * n := mul_lt_mul_of_pos_right C3 hnpos
      linarith)
  simp only [mem_union, not_or] at hu2bad
  obtain ⟨⟨⟨hu2NN, hu2UC⟩, hu2S⟩, hu2Q⟩ := hu2bad
  simp only [T, mem_filter] at hu2T
  obtain ⟨⟨-, hu1u2⟩, hNP⟩ := hu2T
  have hNP' := hNP
  obtain ⟨hv1u2, hneg2, hw2⟩ := hNP'
  obtain ⟨huv1, hneg1⟩ := (mem_negPairs G φ).1 (E2_subset G φ t hf1)
  simp (config := { failIfUnchanged := false }) only at huv1 hneg1
  have hu2cn : u2 ∈ cn G u1 v1 := (mem_cn G).2 ⟨hu1u2, hv1u2⟩
  have hu2N := isNormalV_of_not_mem_nnSet G φ hu2cn hu2NN
  have hu2c : ¬ IsUnclean G φ κ u1 v1 u2 := fun h => hu2UC ((mem_ucSet G φ).2 ⟨hu2cn, Or.inl h⟩)
  have hpos : 0 < φ s(u1, u2) := by
    have := H.hφ.cov u1 v1 u2 huv1 hu1u2 hv1u2
    linarith
  have hF0' : (1 - α) * F₀ ≤ -φ s(v1, u2) := by
    unfold negW at hF0; simp (config := { failIfUnchanged := false }) only at hF0
    have := mul_le_mul_of_nonneg_left hF0 (by linarith : (0:ℝ) ≤ 1 - α)
    linarith
  have hαF : α * F₀ ≤ 1 / 100 * F₀ := mul_le_mul_of_nonneg_right hα hF.le
  have hg := gadget G φ H (lam := 1 - α) (μ := 1 - α) (ρ := 9 / 10) (aux_rho1 hα0 hα)
    (aux_rho2 hα0 hα hκ0 hκ) (by norm_num) hf1 hw1 hA1 hu2cn hu2S hu1S hu2N hu2c hpos hF0'
  have hlam : 3 / 4 * F₀ ≤ (1 - α) * (1 * F₀) := by linarith
  obtain ⟨hE2, hwE2⟩ := mem_E2_of_normal G φ H hlam (by linarith) hNP hu2Q
  exact ⟨u2, hu2S, hE2, by linarith, hg⟩

open Classical in
/-- Claim 10.9.8: the vertex `v₂`. -/
lemma step_v2 {ε t α r κ s ζ F₀ : ℝ} (H : Setting G φ ε t α r κ s ζ F₀) {ι : ℝ}
    (hn1 : 1 ≤ ι * Fintype.card V) {v1 u2 : V} (hv1S : v1 ∉ SS G φ t F₀ s) (hf2 : (v1, u2) ∈ E2 G φ t)
    (hw2 : (1 - α) * F₀ ≤ negW φ (v1, u2))
    (hX : (1 / 2 - ε - t - r - 3 * s - κ) * Fintype.card V - 1 / 2 ≤
        ((nbr2 G φ t F₀ (9 / 10) u2).card : ℝ))
    (C4 : α / (2 * r) + κ + ζ + 1 / 4 + ε + ι / 2 < 1 / 2 - ε - t - r - 3 * s - κ) :
    ∃ v2, (u2, v2) ∈ E2 G φ t ∧ (1 / 2 - ε - t - r - 3 * s - κ) * Fintype.card V - 1 / 2 ≤
        ((nbr2 G φ t F₀ (3 / 4) v2).card : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnpos : 0 < n := card_pos_of_iota hn1
  have hF := H.F₀pos
  have hα := H.hα
  have hα0 := H.hα0
  have hκ := H.hκ
  have hκ0 := H.hκ0
  obtain ⟨A2, hA2⟩ := H.bip _ hf2 (mem_HH_of_E2 G φ (ρ := 1 - α) (by linarith) hF hf2 hw2)
  simp (config := { failIfUnchanged := false }) only at hA2
  obtain ⟨hvu, hneg⟩ := (mem_negPairs G φ).1 (E2_subset G φ t hf2)
  simp (config := { failIfUnchanged := false }) only at hvu hneg
  set X := nbr2 G φ t F₀ (9 / 10) u2
  set T := X ∩ G.neighborFinset v1
  have hT : ((1 / 2 - ε - t - r - 3 * s - κ) - (1 / 4 + ε)) * n - 1 / 2 ≤ T.card := by
    have h1 := card_inter_add_card_union X (G.neighborFinset v1)
    have h2 : (X ∪ G.neighborFinset v1).card ≤ Fintype.card V := card_le_univ _
    have h3 : (G.neighborFinset v1).card = G.degree v1 := G.card_neighborFinset_eq_degree v1
    have hdeg : (G.minDegree : ℝ) ≤ G.degree v1 := by exact_mod_cast G.minDegree_le_degree v1
    have hδ : (3 / 4 - ε) * n ≤ G.minDegree := H.δ
    have : (T.card : ℝ) + (X ∪ G.neighborFinset v1).card = X.card + G.degree v1 := by
      rw [← h3]; exact_mod_cast h1
    have : ((X ∪ G.neighborFinset v1).card : ℝ) ≤ n := by rw [hn]; exact_mod_cast h2
    linarith
  set NN2 := nnSet G φ α r v1 u2 A2
  have hNN2 : (NN2.card : ℝ) ≤ α / (2 * r) * n := card_NN_le G φ H hA2
  have hUC2 := H.clean _ hf2
  simp (config := { failIfUnchanged := false }) only at hUC2
  have hS : ((SS G φ t F₀ s).card : ℝ) ≤ ζ * n := H.S_le
  obtain ⟨v2, hv2T, hv2bad⟩ := exists_mem_not_mem_of_card_lt (T := T)
    (U := NN2 ∪ (ucSet G φ κ v1 u2) ∪ SS G φ t F₀ s) (by
      have := card_union3_le NN2 (ucSet G φ κ v1 u2) (SS G φ t F₀ s)
      have : (α / (2 * r) + κ + ζ) * n <
          ((1 / 2 - ε - t - r - 3 * s - κ) - (1 / 4 + ε) - ι / 2) * n :=
        mul_lt_mul_of_pos_right (by linarith) hnpos
      have : ι / 2 * n = (ι * n) / 2 := by ring
      linarith)
  simp only [mem_union, not_or] at hv2bad
  obtain ⟨⟨hv2NN, hv2UC⟩, hv2S⟩ := hv2bad
  rw [mem_inter, SimpleGraph.mem_neighborFinset] at hv2T
  obtain ⟨hv2X, hv1v2⟩ := hv2T
  simp only [X, nbr2, mem_filter, mem_univ, true_and] at hv2X
  obtain ⟨hE, hw⟩ := hv2X
  obtain ⟨hu2v2, hneg2⟩ := (mem_negPairs G φ).1 (E2_subset G φ t hE)
  simp (config := { failIfUnchanged := false }) only at hu2v2 hneg2
  have hv2cn : v2 ∈ cn G v1 u2 := (mem_cn G).2 ⟨hv1v2, hu2v2⟩
  have hv2N := isNormalV_of_not_mem_nnSet G φ hv2cn hv2NN
  have hv2c : ¬ IsUnclean G φ κ v1 u2 v2 := fun h => hv2UC ((mem_ucSet G φ).2 ⟨hv2cn, Or.inl h⟩)
  have hpos : 0 < φ s(v1, v2) := by
    have := H.hφ.cov v1 u2 v2 hvu hv1v2 hu2v2
    linarith
  have hw' : 9 / 10 * F₀ ≤ -φ s(u2, v2) := hw
  have hg := gadget G φ H (lam := 1 - α) (μ := 9 / 10) (ρ := 3 / 4) (aux_rho3 hα0 hα)
    (aux_rho4 hα0 hα hκ0 hκ) le_rfl hf2 hw2 hA2 hv2cn hv2S hv1S hv2N hv2c hpos hw'
  exact ⟨v2, hE, hg⟩

/-- **Case II of Theorem 10.9**: if one side `A₀` of the balanced bipartition of the heaviest
pair spans many edges, then `G` is `σ`-extremal. -/
theorem caseII {ε t α r κ s ζ F₀ : ℝ} (H : Setting G φ ε t α r κ s ζ F₀) {β ι σ : ℝ}
    {u0 v0 : V} {A0 : Finset V} (hF0 : F₀ ≤ negW φ (u0, v0)) (hA0 : IsBalBip G φ α u0 v0 A0)
    (hin : β * (Fintype.card V : ℝ) ^ 2 ≤ ∑ x ∈ A0, ((A0.filter (G.Adj x)).card : ℝ))
    (hn1 : 1 ≤ ι * Fintype.card V)
    (C1 : α / (2 * r) + ζ < β / 2) (C2 : α / (2 * r) + ζ + ι / 2 < 1 / 4 - ε - r - s)
    (C3 : α / (2 * r) + κ + ζ + s < β / 2 - r)
    (C4 : α / (2 * r) + κ + ζ + 1 / 4 + ε + ι / 2 < 1 / 2 - ε - t - r - 3 * s - κ)
    (hdeg : 2 * t + ε ≤ σ) (hi : 1 - σ ≤ 2 * (1 / 2 - ε - t - r - 3 * s - κ) - ι)
    (hM : 0 ≤ 3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι)
    (hcut : (1 - σ) / 4 ≤ ((1 / 2 - ε - t - r - 3 * s - κ) - ι) *
      (3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι)) :
    NashWilliams18.IsExtremal σ G := by
  obtain ⟨u1, v1, -, hu1d, hu1S, hv1S, hv1N, hv1A, hf1, hw1⟩ :=
    step_u1v1 G φ H hF0 hA0 hin hn1 C1 C2
  obtain ⟨u2, -, hf2, hw2, hX⟩ :=
    step_u2 G φ H hF0 hn1 hu1d hu1S hv1N hv1A hv1S hf1 hw1 C3
  obtain ⟨v2, hE, hY⟩ := step_v2 G φ H hn1 hv1S hf2 hw2 hX C4
  have hmono : nbr2 G φ t F₀ (9 / 10) u2 ⊆ nbr2 G φ t F₀ (3 / 4) u2 := by
    intro x hx
    simp only [nbr2, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, le_trans (by nlinarith [H.F₀pos]) hx.2⟩
  have hX' : (1 / 2 - ε - t - r - 3 * s - κ) * Fintype.card V - 1 / 2 ≤
      ((nbr2 G φ t F₀ (3 / 4) u2).card : ℝ) :=
    le_trans hX (by exact_mod_cast card_le_card hmono)
  exact finish G φ H hn1 hdeg hi hM hcut hE hX' hY

end NashWilliams.Frac

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Theorem 10.9, Case I (Claim 10.9.4)

Both sides `A₀`, `B₀` of the balanced bipartition of the heaviest pair `f₀ = (u₀, v₀) ∈ E₂`
span few edges.  Then the common neighbourhood `N(u₀) ∩ N(v₀)` is one side of a large cut, and
almost all vertices have small degree: those of `N(u₀) ∩ N(v₀)` because they are normal for `f₀`,
and almost all of the others because they lie in the common neighbourhood of a second pair
`f₀' = (u₀', v₀')` with `u₀' ∈ A₀`, `v₀' ∈ B₀` having few neighbours on their own sides.
-/

namespace NashWilliams.Frac

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (φ : Sym2 V → ℝ)

lemma half_minus_bound {c n ε r : ℝ} (hc0 : (1 / 2 - 2 * ε) * n ≤ c) (hn : 0 ≤ n) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 2) (hε : 0 ≤ ε) : (1 / 4 - ε - r) * n ≤ c / 2 - r * c := by
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c - (1 / 2 - 2 * ε) * n) (by linarith : (0:ℝ) ≤ 1 / 2 - r),
    mul_nonneg (mul_nonneg hε hr0) hn]

open Classical in
/-- A normal vertex outside `S` of a heavy pair of `E₂` lies in a pair of `E₂`. -/
lemma exists_E2_of_normal {ε t α r κ s ζ F₀ lam : ℝ} (H : Setting G φ ε t α r κ s ζ F₀)
    {ι : ℝ} (hn1 : 1 ≤ ι * Fintype.card V) (hlam : 3 / 4 * F₀ ≤ (1 - α) * (lam * F₀))
    (C : ι / 2 ≤ 1 / 4 - ε - r - s)
    {u v : V} (hw : lam * F₀ ≤ negW φ (u, v)) {A : Finset V} (hA : IsBalBip G φ α u v A)
    {x : V} (hxN : IsNormalV G φ α r u v A x) (hxS : x ∉ SS G φ t F₀ s) :
    ∃ b, (x, b) ∈ E2 G φ t := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnpos : 0 < n := card_pos_of_iota hn1
  have hgood := card_good_partners G φ hA hxN hxS
  have hc0 : (1 / 2 - 2 * ε) * n ≤ (cn G u v).card := (cn_bounds_of_minDegree G H.δ u v).1
  have hb := half_minus_bound hc0 hnpos.le H.hr.le (by linarith [H.hε0, H.hs, H.ht0, card_pos_of_iota hn1, (show 0 ≤ ι by
    by_contra h; push_neg at h; nlinarith)]) H.hε0
  have hpos : (0 : ℝ) < ((otherSide G u v A x).filter fun b =>
      NormalPair G φ α u v x b ∧ b ∉ qpAt G φ t F₀ x).card := by
    have : ι / 2 * n = (ι * n) / 2 := by ring
    have : (ι / 2) * n ≤ (1 / 4 - ε - r - s) * n := mul_le_mul_of_nonneg_right C hnpos.le
    linarith
  obtain ⟨b, hb⟩ := card_pos.1 (by exact_mod_cast hpos)
  rw [mem_filter] at hb
  exact ⟨b, (mem_E2_of_normal G φ H hlam hw hb.2.1 hb.2.2).1⟩

/-- The cut of Case I. -/
lemma cut_caseI {ε t α r κ s ζ F₀ : ℝ} (H : Setting G φ ε t α r κ s ζ F₀) {β : ℝ}
    {u0 v0 : V} (hf0 : (u0, v0) ∈ E2 G φ t) {A0 : Finset V} (hA0 : A0 ⊆ cn G u0 v0)
    (hin1 : ∑ x ∈ A0, ((A0.filter (G.Adj x)).card : ℝ) ≤ β * (Fintype.card V : ℝ) ^ 2)
    (hin2 : ∑ x ∈ cn G u0 v0 \ A0, (((cn G u0 v0 \ A0).filter (G.Adj x)).card : ℝ) ≤
      β * (Fintype.card V : ℝ) ^ 2) :
    (1 / 4 - ε - 2 * β) * (Fintype.card V : ℝ) ^ 2 ≤
      (NashWilliams18.cutSize G (cn G u0 v0) : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set C := cn G u0 v0
  set B0 := C \ A0
  have hcut := cutSize_ge_sum G C
  -- inner degrees
  have hinner : ∀ x ∈ C, ((univ.filter fun y => G.Adj x y ∧ y ∈ C).card : ℝ) ≤
      (A0.filter (G.Adj x)).card + (B0.filter (G.Adj x)).card := by
    intro x _
    have : (univ.filter fun y => G.Adj x y ∧ y ∈ C) ⊆ A0.filter (G.Adj x) ∪ B0.filter (G.Adj x) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      by_cases h : y ∈ A0
      · exact mem_union_left _ (mem_filter.2 ⟨h, hy.1⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hy.2, h⟩, hy.1⟩)
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  have hdeg : ∀ x ∈ C, (3 / 4 - ε) * n - (A0.filter (G.Adj x)).card - (B0.filter (G.Adj x)).card ≤
      ((univ.filter fun y => G.Adj x y ∧ y ∉ C).card : ℝ) := by
    intro x hx
    have h1 := degree_split G x C
    have h2 := hinner x hx
    have h3 : (G.minDegree : ℝ) ≤ G.degree x := by exact_mod_cast G.minDegree_le_degree x
    have h4 : (3 / 4 - ε) * n ≤ G.minDegree := H.δ
    linarith
  have hsum := sum_le_sum hdeg
  -- split the sums over `C = A₀ ∪ B₀`
  have hsplit : ∀ g : V → ℝ, ∑ x ∈ C, g x = ∑ x ∈ A0, g x + ∑ x ∈ B0, g x := by
    intro g
    rw [← sum_sdiff hA0 (f := g)]; ring
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  have hAB : ∑ x ∈ C, ((B0.filter (G.Adj x)).card : ℝ) ≤ A0.card * B0.card + β * n ^ 2 := by
    rw [hsplit]
    have : ∑ x ∈ A0, ((B0.filter (G.Adj x)).card : ℝ) ≤ A0.card * B0.card := by
      have : ∀ x ∈ A0, ((B0.filter (G.Adj x)).card : ℝ) ≤ B0.card := fun x _ => by
        exact_mod_cast card_filter_le _ _
      have := sum_le_sum this
      rw [sum_const, nsmul_eq_mul] at this; exact this
    linarith
  have hBA : ∑ x ∈ C, ((A0.filter (G.Adj x)).card : ℝ) ≤ A0.card * B0.card + β * n ^ 2 := by
    rw [hsplit]
    have : ∑ x ∈ B0, ((A0.filter (G.Adj x)).card : ℝ) ≤ B0.card * A0.card := by
      have : ∀ x ∈ B0, ((A0.filter (G.Adj x)).card : ℝ) ≤ A0.card := fun x _ => by
        exact_mod_cast card_filter_le _ _
      have := sum_le_sum this
      rw [sum_const, nsmul_eq_mul] at this; exact this
    linarith
  have hcard : (A0.card : ℝ) + B0.card = C.card := by
    have := card_sdiff_add_card_eq_card hA0
    have : (B0.card : ℝ) + A0.card = C.card := by exact_mod_cast this
    linarith
  have hprod : (A0.card : ℝ) * B0.card ≤ (C.card : ℝ) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((A0.card : ℝ) - B0.card)]
  have hc0 : (1 / 2 - 2 * ε) * n ≤ C.card := (cn_bounds_of_minDegree G H.δ u0 v0).1
  have hc1 : (C.card : ℝ) ≤ (1 / 2 + 2 * t) * n := H.cn_le _ hf0
  have ht := H.ht
  have hε0 := H.hε0
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have key : (1 / 4 - ε) * n ^ 2 ≤ C.card * ((3 / 4 - ε) * n) - (C.card : ℝ) ^ 2 / 2 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ C.card - (1 / 2 - 2 * ε) * n)
      (by nlinarith : (0:ℝ) ≤ (3 / 2 - 2 * ε) * n - C.card - (1 / 2 - 2 * ε) * n)]
  nlinarith

open Classical in
omit [DecidableEq V] in
/-- Vertices of `A` with more than `16 β n` neighbours in `A` are few. -/
lemma card_heavy_lt {β : ℝ} (hβ : 0 < β) (hn : (0 : ℝ) < Fintype.card V) (A : Finset V)
    (hin : ∑ x ∈ A, ((A.filter (G.Adj x)).card : ℝ) < β * (Fintype.card V : ℝ) ^ 2) :
    ((A.filter fun x => 16 * β * Fintype.card V < ((A.filter (G.Adj x)).card : ℝ)).card : ℝ) <
      Fintype.card V / 16 := by
  set n : ℝ := (Fintype.card V : ℝ)
  set T := A.filter fun x => 16 * β * n < ((A.filter (G.Adj x)).card : ℝ)
  have h1 : ∑ x ∈ T, 16 * β * n ≤ ∑ x ∈ A, ((A.filter (G.Adj x)).card : ℝ) := by
    calc ∑ x ∈ T, 16 * β * n ≤ ∑ x ∈ T, ((A.filter (G.Adj x)).card : ℝ) :=
          sum_le_sum fun x hx => (mem_filter.1 hx).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  rw [sum_const, nsmul_eq_mul] at h1
  have : (T.card : ℝ) * (16 * β * n) < n / 16 * (16 * β * n) := by nlinarith
  exact lt_of_mul_lt_mul_right this (by positivity)

open Classical in
/-- **Case I of Theorem 10.9** (Claim 10.9.4). -/
theorem caseI {ε t α r κ s ζ F₀ : ℝ} (H : Setting G φ ε t α r κ s ζ F₀) {β ι σ : ℝ}
    (hβ : 0 < β) {u0 v0 : V} (hf0 : (u0, v0) ∈ E2 G φ t) (hF0 : F₀ ≤ negW φ (u0, v0))
    {A0 : Finset V} (hA0 : IsBalBip G φ α u0 v0 A0)
    (hin1 : ∑ x ∈ A0, ((A0.filter (G.Adj x)).card : ℝ) < β * (Fintype.card V : ℝ) ^ 2)
    (hin2 : ∑ x ∈ cn G u0 v0 \ A0, (((cn G u0 v0 \ A0).filter (G.Adj x)).card : ℝ) <
      β * (Fintype.card V : ℝ) ^ 2)
    (hn1 : 1 ≤ ι * Fintype.card V)
    (E1 : (1 - σ) / 4 ≤ 1 / 4 - ε - 2 * β) (E2' : 2 * t + ε ≤ σ)
    (E3 : 2 * (α / (2 * r)) + 2 * ζ + 4 * ε + 32 * β ≤ σ)
    (E4 : α / (2 * r) + ζ + 1 / 16 + ε + ι / 2 < 1 / 4)
    (E5 : 1 / 16 + ε + r + s + ι / 2 ≤ 1 / 4) :
    NashWilliams18.IsExtremal σ G := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnpos : 0 < n := card_pos_of_iota hn1
  have hF := H.F₀pos
  have hα := H.hα
  have hα0 := H.hα0
  have hr := H.hr
  have hε0 := H.hε0
  have hs0 := H.hs
  have hS : ((SS G φ t F₀ s).card : ℝ) ≤ ζ * n := H.S_le
  have hζ : 0 ≤ ζ := by
    by_contra h; push_neg at h
    have : ζ * n < 0 := mul_neg_of_neg_of_pos h hnpos
    have : (0 : ℝ) ≤ (SS G φ t F₀ s).card := Nat.cast_nonneg _
    linarith
  have hι : 0 < ι := by
    by_contra h; push_neg at h; nlinarith
  set C := cn G u0 v0
  set B0 := C \ A0
  refine ⟨?_, C, ?_⟩
  swap
  · -- the cut
    have := cut_caseI G φ H hf0 hA0.1 hin1.le hin2.le
    have e : (1 - σ) * n ^ 2 / 4 = (1 - σ) / 4 * n ^ 2 := by ring
    rw [e]
    exact le_trans (mul_le_mul_of_nonneg_right E1 (sq_nonneg _)) this
  -- choose `u₀'`
  set TA := A0.filter fun x => 16 * β * n < ((A0.filter (G.Adj x)).card : ℝ)
  set TB := B0.filter fun x => 16 * β * n < ((B0.filter (G.Adj x)).card : ℝ)
  have hTA : (TA.card : ℝ) < n / 16 := card_heavy_lt G hβ hnpos A0 hin1
  have hTB : (TB.card : ℝ) < n / 16 := card_heavy_lt G hβ hnpos B0 hin2
  have hNN0 : ((nnSet G φ α r u0 v0 A0).card : ℝ) ≤ α / (2 * r) * n := card_NN_le G φ H hA0
  have hc0 : (1 / 2 - 2 * ε) * n ≤ C.card := (cn_bounds_of_minDegree G H.δ u0 v0).1
  have hcle : (C.card : ℝ) ≤ n := card_cn_le G u0 v0
  have hA0card : (1 / 4 - ε - ι / 2) * n ≤ A0.card := by
    have h2 := hA0.2.2.1
    have hs := card_sdiff_of_subset hA0.1
    have h2' : (2 * (C \ A0).card : ℝ) ≤ C.card + 1 := by exact_mod_cast h2
    rw [hs, Nat.cast_sub (card_le_card hA0.1)] at h2'
    have : ι / 2 * n = (ι * n) / 2 := by ring
    linarith
  obtain ⟨u0', hu0'A, hu0'bad⟩ := exists_mem_not_mem_of_card_lt (T := A0)
    (U := nnSet G φ α r u0 v0 A0 ∪ SS G φ t F₀ s ∪ TA) (by
      have := card_union3_le (nnSet G φ α r u0 v0 A0) (SS G φ t F₀ s) TA
      have : (α / (2 * r) + ζ + 1 / 16) * n < (1 / 4 - ε - ι / 2) * n :=
        mul_lt_mul_of_pos_right (by linarith) hnpos
      linarith)
  simp only [mem_union, not_or] at hu0'bad
  obtain ⟨⟨hu0'NN, hu0'S⟩, hu0'T⟩ := hu0'bad
  have hu0'cn : u0' ∈ C := hA0.1 hu0'A
  have hu0'N := isNormalV_of_not_mem_nnSet G φ hu0'cn hu0'NN
  have hu0'deg : ((A0.filter (G.Adj u0')).card : ℝ) ≤ 16 * β * n := by
    by_contra h; push_neg at h; exact hu0'T (mem_filter.2 ⟨hu0'A, h⟩)
  -- choose `v₀'`
  have hgood := card_good_partners G φ hA0 hu0'N hu0'S
  have hb := half_minus_bound hc0 hnpos.le hr.le (by linarith) hε0
  obtain ⟨v0', hv0'T, hv0'bad⟩ := exists_mem_not_mem_of_card_lt
    (T := (otherSide G u0 v0 A0 u0').filter fun b =>
      NormalPair G φ α u0 v0 u0' b ∧ b ∉ qpAt G φ t F₀ u0') (U := TB) (by
      have : ι / 2 * n = (ι * n) / 2 := by ring
      have : (1 / 16 : ℝ) * n ≤ (1 / 4 - ε - r - s - ι / 2) * n :=
        mul_le_mul_of_nonneg_right (by linarith) hnpos.le
      linarith)
  rw [mem_filter] at hv0'T
  have hv0'B : v0' ∈ B0 := by
    have := hv0'T.1; unfold otherSide at this; rwa [if_pos hu0'A] at this
  have hv0'deg : ((B0.filter (G.Adj v0')).card : ℝ) ≤ 16 * β * n := by
    by_contra h; push_neg at h; exact hv0'bad (mem_filter.2 ⟨hv0'B, h⟩)
  have hlam1 : 3 / 4 * F₀ ≤ (1 - α) * (1 * F₀) := by nlinarith
  obtain ⟨hf0', hw0'⟩ := mem_E2_of_normal G φ H hlam1 (by linarith) hv0'T.2.1 hv0'T.2.2
  obtain ⟨A0', hA0'⟩ := H.bip _ hf0' (mem_HH_of_E2 G φ (ρ := 1 - α) (by linarith) hF hf0'
    (by linarith))
  simp (config := { failIfUnchanged := false }) only at hA0'
  set C' := cn G u0' v0'
  have hc0' : (1 / 2 - 2 * ε) * n ≤ C'.card := (cn_bounds_of_minDegree G H.δ u0' v0').1
  have hNN0' : ((nnSet G φ α r u0' v0' A0').card : ℝ) ≤ α / (2 * r) * n := card_NN_le G φ H hA0'
  -- the intersection of the two common neighbourhoods is small
  have hinter : ((C ∩ C').card : ℝ) ≤ 32 * β * n := by
    have : C ∩ C' ⊆ A0.filter (G.Adj u0') ∪ B0.filter (G.Adj v0') := by
      intro x hx
      rw [mem_inter] at hx
      have hx2 := (mem_cn G).1 hx.2
      by_cases h : x ∈ A0
      · exact mem_union_left _ (mem_filter.2 ⟨h, hx2.1⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hx.1, h⟩, hx2.2⟩)
    have := (card_le_card this).trans (card_union_le _ _)
    have : ((C ∩ C').card : ℝ) ≤ (A0.filter (G.Adj u0')).card + (B0.filter (G.Adj v0')).card := by
      exact_mod_cast this
    linarith
  have hunion : (n - ((C ∪ C').card : ℝ)) ≤ (4 * ε + 32 * β) * n := by
    have := card_union_add_card_inter C C'
    have : ((C ∪ C').card : ℝ) + (C ∩ C').card = C.card + C'.card := by exact_mod_cast this
    linarith
  -- low degree vertices
  have hlow : ∀ x, x ∉ nnSet G φ α r u0 v0 A0 ∪ nnSet G φ α r u0' v0' A0' ∪ SS G φ t F₀ s ∪
      (univ \ (C ∪ C')) → (G.degree x : ℝ) ≤ (3 / 4 + σ) * n := by
    intro x hx
    simp only [mem_union, not_or, mem_sdiff, mem_univ, true_and] at hx
    obtain ⟨⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ := hx
    have hEx : ∃ b, (x, b) ∈ E2 G φ t := by
      by_cases h : x ∈ C
      · exact exists_E2_of_normal G φ H hn1 hlam1 (by linarith) (by linarith : 1 * F₀ ≤ negW φ (u0, v0)) hA0
          (isNormalV_of_not_mem_nnSet G φ h hx1) hx3
      · have h : x ∈ C' := by
          by_contra h'; exact hx4 ⟨h, h'⟩
        have hlam2 : 3 / 4 * F₀ ≤ (1 - α) * ((1 - α) * F₀) := by
          have := mul_le_mul_of_nonneg_right (aux_rho3 hα0 hα) hF.le
          linarith
        exact exists_E2_of_normal G φ H hn1 hlam2 (by linarith) (by linarith : (1 - α) * F₀ ≤ negW φ (u0', v0')) hA0'
          (isNormalV_of_not_mem_nnSet G φ h hx2) hx3
    obtain ⟨b, hb⟩ := hEx
    have hd1 := degree_le_of_E2 G φ H (Or.inl hb)
    have hd2 : (3 / 4 + 2 * t + ε) * n ≤ (3 / 4 + σ) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hnpos.le
    exact hd1.trans hd2
  set Bad := nnSet G φ α r u0 v0 A0 ∪ nnSet G φ α r u0' v0' A0' ∪ SS G φ t F₀ s ∪ (univ \ (C ∪ C'))
  have hsub : univ \ Bad ⊆ univ.filter (fun v => (G.degree v : ℝ) ≤ (3 / 4 + σ) * Fintype.card V) := by
    intro x hx
    rw [mem_sdiff] at hx
    exact mem_filter.2 ⟨mem_univ _, hlow x hx.2⟩
  have h1 := card_le_card hsub
  have h2 : ((univ \ Bad).card : ℝ) = n - Bad.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _)]
  have h3 := card_union4_le (nnSet G φ α r u0 v0 A0) (nnSet G φ α r u0' v0' A0') (SS G φ t F₀ s)
    (univ \ (C ∪ C'))
  have h4 : ((univ \ (C ∪ C')).card : ℝ) = n - (C ∪ C').card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _)]
  have h1' : ((univ \ Bad).card : ℝ) ≤
      ((univ.filter (fun v => (G.degree v : ℝ) ≤ (3 / 4 + σ) * Fintype.card V)).card : ℝ) := by
    exact_mod_cast h1
  have hE3 : (2 * (α / (2 * r)) + 2 * ζ + 4 * ε + 32 * β) * n ≤ σ * n :=
    mul_le_mul_of_nonneg_right E3 hnpos.le
  have hgoal : (1 - σ) * n ≤ ((univ.filter (fun v => (G.degree v : ℝ) ≤ (3 / 4 + σ) * Fintype.card V)).card : ℝ) := by
    linarith only [h1', h2, h3, h4, hNN0, hNN0', hS, hunion, hE3]
  exact hgoal

end NashWilliams.Frac

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# The global part of Theorem 10.9, assembled

`global_main`: in the `Setting` (with all small parameters bounded by `r ≤ σ / 4000`), a pair
`f₀ ∈ E₂` of maximal weight `F₀` forces `G` to be `σ`-extremal.  We distinguish whether one side of
the balanced bipartition of `f₀` spans many edges (Case II) or not (Case I).
-/

namespace NashWilliams.Frac

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (φ : Sym2 V → ℝ)

/-- The complement of a balanced bipartition is a balanced bipartition. -/
lemma isBalBip_compl {α : ℝ} {u v : V} {A : Finset V} (hA : IsBalBip G φ α u v A) :
    IsBalBip G φ α u v (cn G u v \ A) := by
  obtain ⟨h1, h2, h3, h4⟩ := hA
  have e : cn G u v \ (cn G u v \ A) = A := Finset.sdiff_sdiff_eq_self h1
  refine ⟨sdiff_subset, h3, by rw [e]; exact h2, ?_⟩
  rw [e, normalCount_comm]
  exact h4

/-- **Global part of Theorem 10.9.** -/
theorem global_main {ε t α r κ s ζ F₀ : ℝ} (H : Setting G φ ε t α r κ s ζ F₀) {ι σ : ℝ}
    {u0 v0 : V} (hf0 : (u0, v0) ∈ E2 G φ t) (hF0 : F₀ ≤ negW φ (u0, v0))
    (hn1 : 1 ≤ ι * Fintype.card V) (hσ : 4000 * r ≤ σ) (hα2 : α ≤ 2 * r ^ 2)
    (hεr : ε ≤ r) (htr : t ≤ r) (hκr : κ ≤ r) (hsr : s ≤ r) (hζr : ζ ≤ r) (hιr : ι ≤ r)
    (hr1 : r ≤ 1 / 400000) :
    NashWilliams18.IsExtremal σ G := by
  have hF := H.F₀pos
  have hr := H.hr
  have hε0 := H.hε0
  have ht0 := H.ht0
  have hκ0 := H.hκ0
  have hs0 := H.hs
  have hα0 := H.hα0
  have hnpos := card_pos_of_iota hn1
  have hζ : 0 ≤ ζ := by
    have hS : ((SS G φ t F₀ s).card : ℝ) ≤ ζ * Fintype.card V := H.S_le
    by_contra h; push_neg at h
    have : ζ * (Fintype.card V : ℝ) < 0 := mul_neg_of_neg_of_pos h hnpos
    have : (0 : ℝ) ≤ (SS G φ t F₀ s).card := Nat.cast_nonneg _
    linarith
  have hι : 0 < ι := by
    by_contra h; push_neg at h; nlinarith
  have hν : α / (2 * r) ≤ r := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hν0 : 0 ≤ α / (2 * r) := by positivity
  -- the bipartition of `f₀`
  obtain ⟨A0, hA0⟩ := H.bip _ hf0 (mem_HH_of_E2 G φ (ρ := 1) (by norm_num) hF hf0 (by linarith))
  simp (config := { failIfUnchanged := false }) only at hA0
  set β : ℝ := 40 * r
  have hβ : 0 < β := by positivity
  -- numerical facts
  have hrt : r * t ≤ r * r := mul_le_mul_of_nonneg_left htr hr.le
  have hMb : 1 / 2 - 4 * r ≤ 3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι := by nlinarith
  have hLb : 1 / 2 - 8 * r ≤ (1 / 2 - ε - t - r - 3 * s - κ) - ι := by linarith
  have hcut : (1 - σ) / 4 ≤ ((1 / 2 - ε - t - r - 3 * s - κ) - ι) *
      (3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι) := by
    have h1 : (1 / 2 - 8 * r) * (1 / 2 - 4 * r) ≤ ((1 / 2 - ε - t - r - 3 * s - κ) - ι) *
        (3 / 4 - ε - (1 / 2 + r) * (1 / 2 + 2 * t) - ι) :=
      mul_le_mul hLb hMb (by linarith) (by linarith)
    nlinarith
  by_cases hA : β * (Fintype.card V : ℝ) ^ 2 ≤ ∑ x ∈ A0, ((A0.filter (G.Adj x)).card : ℝ)
  · exact caseII G φ H hF0 hA0 hA hn1 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hcut
  by_cases hB : β * (Fintype.card V : ℝ) ^ 2 ≤
      ∑ x ∈ cn G u0 v0 \ A0, (((cn G u0 v0 \ A0).filter (G.Adj x)).card : ℝ)
  · exact caseII G φ H hF0 (isBalBip_compl G φ hA0) hB hn1 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hcut
  push_neg at hA hB
  exact caseI G φ H hβ hf0 hF0 hA0 hA hB hn1 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)

end NashWilliams.Frac

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Establishing the `Setting` of the global part of Theorem 10.9

`setting_of` derives all the facts collected in `Setting` from Claims 10.9.1 and 10.9.2, the
cleaning lemma and the bound on `S`, for the parameters `α = r²`, `κ = s = ζ = r`.
-/

namespace NashWilliams.Frac

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (φ : Sym2 V → ℝ)

/-- `σ`-extremality is monotone in `σ`. -/
lemma isExtremal_mono {σ σ' : ℝ} (h : σ' ≤ σ) (hG : NashWilliams18.IsExtremal σ' G) :
    NashWilliams18.IsExtremal σ G := by
  obtain ⟨h1, S, h2⟩ := hG
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  refine ⟨?_, S, ?_⟩
  · refine le_trans (by nlinarith) (le_trans h1 ?_)
    exact_mod_cast card_le_card (monotone_filter_right _ fun v _ hv => by nlinarith)
  · exact le_trans (by nlinarith [sq_nonneg (Fintype.card V : ℝ)]) h2

/-- The facts of the global part of Theorem 10.9. -/
theorem setting_of (hφ : GoodWeighting G φ) {ε t γ r F₀ : ℝ}
    (hδ : (3 / 4 - ε) * (Fintype.card V : ℝ) ≤ G.minDegree)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 400000) (hε0 : 0 ≤ ε) (hεt : ε ≤ t ^ 2) (hε12 : ε ≤ 1 / 12)
    (ht0 : 0 < t) (ht : t ≤ 1 / 20) (htγ : t ≤ γ) (hγ2 : t + 4 * ε ≤ γ ^ 2)
    (hclean : t ≤ 4 * r ^ 3 - 4 * ε) (hF₀ : 0 < F₀) (hmax : ∀ g ∈ E2 G φ t, negW φ g ≤ F₀)
    (hQ : ((Qp G φ t F₀).card : ℝ) < 32 / 3 * (ε / t) * (Fintype.card V : ℝ) ^ 2)
    (hQa : 32 / 3 * (ε / t) ≤ 1 / 45) (hQb : 32 / 3 * (ε / t) ≤ γ / 100)
    (hQc : 32 / 3 * (ε / t) ≤ r ^ 2)
    (hLS1 : ∀ u v, G.Adj u v → φ s(u, v) < 0 → chNeg G φ u v ≤ γ * (-φ s(u, v)) →
      LocallySmall G φ (4 * γ) u v ∨ IsBip G φ ((r ^ 2) ^ 2 / 2) u v)
    (hLS2 : ∀ u v, G.Adj u v → φ s(u, v) < 0 → chNeg G φ u v ≤ 2 * γ * (-φ s(u, v)) →
      LocallySmall G φ (1 / 200) u v ∨ IsBip G φ (1 / 5) u v) :
    Setting G φ ε t (r ^ 2) r r r r F₀ := by
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hr2 : r ^ 2 ≤ 1 / 100 := by nlinarith
  have hQ1 : ((Qp G φ t F₀).card : ℝ) < (Fintype.card V : ℝ) ^ 2 / 45 := by
    have := mul_le_mul_of_nonneg_right hQa (sq_nonneg (Fintype.card V : ℝ)); linarith
  have hQ2 : ((Qp G φ t F₀).card : ℝ) < γ * (Fintype.card V : ℝ) ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_right hQb (sq_nonneg (Fintype.card V : ℝ)); linarith
  refine
    { hφ := hφ
      δ := hδ
      F₀pos := hF₀
      max := hmax
      cn_le := fun f hf => claim2_cn G φ hφ hε0 hεt ht0 ht hδ hf
      bip := fun f hf hfH => claim2_bip G φ hφ hε12 ht0 htγ hγ2 (sq_nonneg r) (by linarith) hF₀ hδ
        hmax hQ1 hQ2 hLS1 hLS2 hf hfH
      clean := ?_
      S_le := ?_
      hr := hr0
      hαr := by nlinarith
      hα0 := sq_nonneg r
      hα := hr2
      hε0 := hε0
      ht0 := ht0.le
      ht := ht
      hκ0 := hr0.le
      hκ := by linarith
      hs := hr0.le }
  · intro f hf
    by_contra hc
    push_neg at hc
    obtain ⟨u, v⟩ := f
    have hf' := hf
    simp only [E2, mem_sdiff, mem_union, not_or] at hf'
    obtain ⟨hfN, hf0, -⟩ := hf'
    obtain ⟨huv, hneg⟩ := (mem_negPairs G φ).1 hfN
    simp (config := { failIfUnchanged := false }) only at huv hneg hc
    have hch : chNeg G φ u v < t * (-φ s(u, v)) := by
      simp only [E0, mem_filter, not_and, not_le] at hf0
      exact hf0 hfN
    unfold ucSet at hc
    have := chNeg_cleaning G φ hφ hr0.le (by linarith) hδ huv hneg hc
    have : (-φ s(u, v)) * t ≤ (-φ s(u, v)) * (4 * r ^ 3 - 4 * ε) :=
      mul_le_mul_of_nonneg_left hclean (by linarith)
    linarith
  · have h1 := card_SS_mul_le G φ t F₀ r
    rcases hn0.eq_or_lt with h0 | hpos
    · have : (SS G φ t F₀ r).card = 0 := by
        have := card_le_univ (SS G φ t F₀ r)
        have h0' : Fintype.card V = 0 := by exact_mod_cast h0.symm
        omega
      rw [this, ← h0]; simp
    · have h2 : ((SS G φ t F₀ r).card : ℝ) * (r * Fintype.card V) <
          (r * Fintype.card V) * (r * Fintype.card V) := by
        have := mul_le_mul_of_nonneg_right hQc (sq_nonneg (Fintype.card V : ℝ))
        nlinarith
      have := lt_of_mul_lt_mul_right h2 (by positivity)
      linarith

end NashWilliams.Frac

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Farkas' lemma for triangle decompositions, for arbitrary graphs

`exists_fractional_weights_of_dual` is the dual form of Lemma 2.2 / Lemma 4.4 of the paper
without any degree assumption; `hasFrac_of_good` combines it with the perturbation of
Proposition 4.7: if every nonzero untied triangle-covered weighting has nonnegative value, the
graph has a fractional triangle decomposition.
-/

namespace NashWilliams.Frac
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Dual form via Farkas, for an arbitrary graph: if every triangle-covered edge weighting has
nonnegative value, then there are nonnegative triangle weights giving every edge total weight
`1`. -/
theorem exists_fractional_weights_of_dual
    (hdual : ∀ φ : Sym2 V → ℝ, (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      0 ≤ φ s(a, b) + φ s(a, c) + φ s(b, c)) →
      0 ≤ ∑ a, ∑ b, (if G.Adj a b then φ s(a, b) else 0)) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      ∀ u v, G.Adj u v → ∑ t ∈ G.cliqueFinset 3 with u ∈ t ∧ v ∈ t, w t = 1 := by
  set A : {t // t ∈ G.cliqueFinset 3} → V × V → ℝ :=
    fun t p => if G.Adj p.1 p.2 ∧ p.1 ∈ t.1 ∧ p.2 ∈ t.1 then 1 else 0 with hA
  set b : V × V → ℝ := fun p => if G.Adj p.1 p.2 then 1 else 0 with hb
  obtain ⟨x, hx, hxb⟩ := farkas A b (by
    intro y hy
    set φ : Sym2 V → ℝ := Sym2.lift ⟨fun a b => y (a, b) + y (b, a), fun a b => add_comm _ _⟩
    have hcov : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
        0 ≤ φ s(a, b) + φ s(a, c) + φ s(b, c) := by
      intro a b c hab hac hbc
      have hmem : ({a, b, c} : Finset V) ∈ G.cliqueFinset 3 := by
        rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
        exact ⟨hab, hac, hbc⟩
      have := hy ⟨_, hmem⟩
      simp only [hA] at this
      rw [triangle_ordered_sum G y hab hac hbc] at this
      simpa [φ] using this
    have hc := hdual φ hcov
    have hsym : ∑ a, ∑ c, (if G.Adj a c then y (c, a) else 0) =
        ∑ a, ∑ c, (if G.Adj a c then y (a, c) else 0) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
      simp only [G.adj_comm]
    have hsplit : ∑ a, ∑ c, (if G.Adj a c then φ s(a, c) else 0) =
        ∑ a, ∑ c, (if G.Adj a c then y (a, c) else 0) +
          ∑ a, ∑ c, (if G.Adj a c then y (c, a) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      split_ifs <;> simp [φ]
    have hgoal : ∑ k, b k * y k = ∑ a, ∑ c, (if G.Adj a c then y (a, c) else 0) := by
      rw [Fintype.sum_prod_type]
      simp [hb, ite_mul]
    rw [hgoal]
    linarith)
  refine ⟨fun t => if h : t ∈ G.cliqueFinset 3 then x ⟨t, h⟩ else 0,
    fun t => by dsimp (config := { failIfUnchanged := false }) only; split_ifs; exacts [hx _, le_rfl], fun u v huv => ?_⟩
  have hev := congrFun hxb (u, v)
  simp only [hA, hb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, huv, true_and,
    if_true] at hev
  rw [← hev, sum_filter, ← sum_coe_sort (G.cliqueFinset 3)]
  refine sum_congr rfl fun t _ => ?_
  simp only [t.2, dite_true]
  split_ifs <;> simp

/-- If every good (nonzero, untied, triangle-covered) weighting has nonnegative value, then
`G` has a fractional triangle decomposition. -/
theorem hasFrac_of_good
    (h : ∀ φ : Sym2 V → ℝ, GoodWeighting G φ →
      0 ≤ ∑ a, ∑ b, (if G.Adj a b then φ s(a, b) else 0)) :
    NashWilliams.HasFractionalTriangleDecomposition G := by
  obtain ⟨w, hw0, hw⟩ := exists_fractional_weights_of_dual G (fun φ hcov => by
    by_contra hneg
    push_neg at hneg
    obtain ⟨ψ, hψ, hψneg⟩ := exists_good_perturbation G φ hcov hneg
    exact absurd (h ψ hψ) (not_le.2 hψneg))
  exact ⟨w, hw0, hw⟩

end NashWilliams.Frac

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Theorem 1.6 (fractional stability) from Theorem 10.9

`rules_nonneg` is the core of Theorem 10.9 of the paper: if `G` has `δ(G) ≥ (3/4 - ε) n` and is
not `σ`-extremal, then after the Demand Proportional rule and the two additional rules every
negative pair has nonnegative charge.  Since all three rules preserve the total charge and
positive edges keep a nonnegative charge, every good weighting has nonnegative value
(`frac_stability`), and Theorem 1.6 follows from Farkas' lemma (`theorem_1_6_proof`).
-/

namespace NashWilliams.Frac

open Finset

lemma aux_bip {γ r : ℝ} (h : γ ≤ r ^ 4 / 600) : 36 * (4 * γ) + (r ^ 2) ^ 2 / 4 ≤ (r ^ 2) ^ 2 / 2 := by
  have e : (r ^ 2) ^ 2 = r ^ 4 := by ring
  rw [e]
  nlinarith [pow_two_nonneg (r ^ 2)]

set_option maxHeartbeats 1000000 in
/-- **Theorem 10.9 (core).** For every `σ > 0` there are `ε > 0`, a threshold `t` and `n₀` such
that, if `G` has `n ≥ n₀` vertices, `δ(G) ≥ (3/4 - ε) n` and is not `σ`-extremal, then every
negative pair has nonnegative charge after the additional rules. -/
theorem rules_nonneg (σ : ℝ) (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t : ℝ, ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (φ : Sym2 V → ℝ),
      n₀ ≤ Fintype.card V → (3 / 4 - ε) * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ) →
      GoodWeighting G φ → ¬ NashWilliams18.IsExtremal σ G →
      ∀ g ∈ negPairs G φ, 0 ≤ ch2 G φ t g := by
  set p := min σ (1 / 100) with hp
  have hp0 : 0 < p := lt_min hσ (by norm_num)
  have hpσ : p ≤ σ := min_le_left _ _
  have hp1 : p ≤ 1 / 100 := min_le_right _ _
  set r := p / 4000 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 400000 := by rw [hr]; linarith
  obtain ⟨γ₁, hγ₁, hLS₁⟩ := local_structure ((r ^ 2) ^ 2 / 4) (by positivity)
  obtain ⟨γ₂, hγ₂, hLS₂⟩ := local_structure (1 / 50) (by norm_num)
  set γ := min (min γ₁ (γ₂ / 2)) (r ^ 4 / 600) with hγ
  have hγ0 : 0 < γ := lt_min (lt_min hγ₁ (by linarith)) (by positivity)
  have hγa : γ ≤ γ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hγb : γ ≤ γ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hγc : γ ≤ r ^ 4 / 600 := min_le_right _ _
  have hr4 : r ^ 4 ≤ 1 := by
    have : r ≤ 1 := by linarith
    calc r ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hr0.le this 4
      _ = 1 := by norm_num
  have hγ1 : γ ≤ 1 / 600 := by linarith
  obtain ⟨n₁, hn₁⟩ := hLS₁ γ hγ0 hγa
  obtain ⟨n₂, hn₂⟩ := hLS₂ (2 * γ) (by positivity) (by linarith)
  set t := min (γ ^ 2 / 2) (2 * r ^ 3) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have hta : t ≤ γ ^ 2 / 2 := min_le_left _ _
  have htb : t ≤ 2 * r ^ 3 := min_le_right _ _
  have hr3 : r ^ 3 ≤ r := by
    have h1 : r ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have htr : t ≤ r := by
    have : 2 * r ^ 3 ≤ r := by
      have : r ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith
    linarith
  have ht1 : t ≤ 1 / 20 := by linarith
  have hγγ : γ ^ 2 ≤ γ := by nlinarith
  have htγ : t ≤ γ := by linarith
  set ε := t ^ 2 * r ^ 2 * γ / 1000 with hε
  have hε0 : 0 < ε := by positivity
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hεt2 : ε ≤ t ^ 2 / 1000 := by
    rw [hε]
    have : r ^ 2 * γ ≤ 1 := by nlinarith
    have : t ^ 2 * (r ^ 2 * γ) ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left this (sq_nonneg t)
    nlinarith
  have htt : t ^ 2 ≤ t := by nlinarith
  have hεt' : ε / t = t * r ^ 2 * γ / 1000 := by rw [hε]; field_simp
  have hεγ : ε ≤ γ ^ 2 := by linarith
  clear_value ε t γ r p
  refine ⟨ε, hε0, t, max (max n₁ n₂) ⌈1 / r⌉₊, ?_⟩
  intro V _ _ G _ φ hn hδ hφ hext g hg
  have hn₁' : n₁ ≤ Fintype.card V := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂' : n₂ ≤ Fintype.card V := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ r * Fintype.card V := by
    have h1 : (⌈1 / r⌉₊ : ℝ) ≤ Fintype.card V := by
      exact_mod_cast le_trans (le_max_right _ _) hn
    have h2 : 1 / r ≤ (⌈1 / r⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : 1 / r ≤ (Fintype.card V : ℝ) := h2.trans h1
    rw [div_le_iff₀ hr0] at h3
    linarith only [h3]
  clear hn
  by_contra hneg
  push_neg at hneg
  have hg_neg := hg
  have hg_bad := hneg
  have hgE : g ∉ E0 G φ t ∪ E1 G φ t := fun h => by
    exact absurd (ch2_nonneg_of_mem G φ ht0.le (mem_union.1 h)) (not_le.2 hg_bad)
  have hgE2 : g ∈ E2 G φ t := mem_sdiff.2 ⟨hg_neg, hgE⟩
  obtain ⟨f0, hf0, hmax⟩ := exists_max_image (E2 G φ t) (negW φ) ⟨g, hgE2⟩
  have hF₀ : 0 < negW φ f0 := by
    obtain ⟨-, h⟩ := (mem_negPairs G φ).1 (E2_subset G φ t hf0); unfold negW; exact neg_pos.2 h
  have hQ := card_Qp_lt G φ hφ hε0.le ht0 hF₀ hδ hg_neg hgE (hmax g hgE2) hg_bad
  have hLS1 : ∀ u v, G.Adj u v → φ s(u, v) < 0 → chNeg G φ u v ≤ γ * (-φ s(u, v)) →
      LocallySmall G φ (4 * γ) u v ∨ IsBip G φ ((r ^ 2) ^ 2 / 2) u v := by
    intro u v huv hneg' hch
    rcases hn₁ ε hε0.le hεγ (4 * γ) (by positivity) (by linarith only [hγ1]) V G φ hn₁' hφ hδ u v
      huv hneg' hch with h | h
    · exact Or.inl h
    · exact Or.inr (isBip_mono G φ (aux_bip hγc) hneg' h)
  have hLS2 : ∀ u v, G.Adj u v → φ s(u, v) < 0 → chNeg G φ u v ≤ 2 * γ * (-φ s(u, v)) →
      LocallySmall G φ (1 / 200) u v ∨ IsBip G φ (1 / 5) u v := by
    intro u v huv hneg' hch
    rcases hn₂ ε hε0.le (by linarith only [hεγ, sq_nonneg γ]) (1 / 200) (by norm_num) (by norm_num)
      V G φ hn₂' hφ hδ u v huv hneg' hch with h | h
    · exact Or.inl h
    · exact Or.inr (isBip_mono G φ (by norm_num) hneg' h)
  have hQe : 32 / 3 * (ε / t) = 32 / 3 * (t * r ^ 2 * γ / 1000) := by rw [hεt']
  have htr2 : t * r ^ 2 ≤ 1 / 20 := by
    have : t * r ^ 2 ≤ 1 / 20 * 1 := mul_le_mul ht1 hr2 (sq_nonneg r) (by norm_num)
    linarith only [this]
  have htrγ : t * r ^ 2 * γ ≤ 1 / 600 := by
    have h2 : t * r ^ 2 * γ ≤ 1 / 20 * γ := mul_le_mul_of_nonneg_right htr2 hγ0.le
    linarith only [h2, hγ1, hγ0]
  have htγ1 : t * γ ≤ 1 := by
    have : t * γ ≤ 1 * 1 := mul_le_mul (by linarith only [ht1]) (by linarith only [hγ1]) hγ0.le
      zero_le_one
    linarith only [this]
  have hQa : 32 / 3 * (ε / t) ≤ 1 / 45 := by rw [hQe]; linarith only [htrγ]
  have hQb : 32 / 3 * (ε / t) ≤ γ / 100 := by
    rw [hQe]
    have h2 : t * r ^ 2 * γ ≤ 1 / 20 * γ := mul_le_mul_of_nonneg_right htr2 hγ0.le
    linarith only [h2, hγ0]
  have hQc : 32 / 3 * (ε / t) ≤ r ^ 2 := by
    rw [hQe]
    have e : t * r ^ 2 * γ = r ^ 2 * (t * γ) := by ring
    have h2 : r ^ 2 * (t * γ) ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left htγ1 (sq_nonneg r)
    linarith only [e, h2, sq_nonneg r]
  have hr3pos : 0 < r ^ 3 := pow_pos hr0 3
  have H := setting_of G φ hφ hδ hr0 hr1 hε0.le (by linarith only [hεt2, sq_nonneg t])
    (by linarith only [hεt2, htt, ht1]) ht0 ht1 htγ
    (by linarith only [hta, hεt2, htt, htγ, hγγ, sq_nonneg γ])
    (by linarith only [htb, hεt2, htt, hr3pos]) hF₀ hmax hQ hQa hQb hQc hLS1 hLS2
  have hext' := global_main G φ H (u0 := f0.1) (v0 := f0.2) hf0 le_rfl hn1 (σ := p)
    (le_of_eq (by rw [hr]; ring)) (by linarith only [sq_nonneg r]) (by linarith only [hεt2, htt, htr, hr0])
    htr le_rfl le_rfl le_rfl le_rfl hr1
  exact hext (isExtremal_mono G hpσ hext')

/-- **Fractional stability, dual form.** Every good weighting of a graph with
`δ(G) ≥ (3/4 - ε) n` which is not `σ`-extremal has nonnegative value. -/
theorem frac_stability (σ : ℝ) (hσ : 0 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V → (3 / 4 - ε) * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ) →
      ¬ NashWilliams18.IsExtremal σ G → ∀ φ : Sym2 V → ℝ, GoodWeighting G φ →
      0 ≤ ∑ a, ∑ b, (if G.Adj a b then φ s(a, b) else 0) := by
  obtain ⟨ε, hε, t, n₀, h⟩ := rules_nonneg σ hσ
  refine ⟨ε, hε, n₀, fun V _ _ G _ hn hδ hext φ hφ => ?_⟩
  have h2 := h V G φ hn hδ hφ hext
  have hs := sum_ch2 G φ t
  have hle := sum_chNeg_le G φ hφ
  have h0 : 0 ≤ ∑ g ∈ negPairs G φ, ch2 G φ t g := sum_nonneg h2
  linarith

/-- **Theorem 1.6** (Fractional stability), in the form of `NashWilliams18.theorem_1_6`. -/
theorem theorem_1_6_proof :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ (W : Type) [Fintype W] [DecidableEq W] (Gr : SimpleGraph W) [DecidableRel Gr.Adj],
        n₀ ≤ Fintype.card W → (3 / 4 - ε) * (Fintype.card W : ℝ) ≤ (Gr.minDegree : ℝ) →
        ¬ NashWilliams.HasFractionalTriangleDecomposition Gr →
        NashWilliams18.IsExtremal σ Gr := by
  refine ⟨1, one_pos, fun σ hσ _ => ?_⟩
  obtain ⟨ε, hε, n₀, h⟩ := frac_stability σ hσ
  refine ⟨ε, hε, n₀, fun W _ _ Gr _ hn hδ hno => ?_⟩
  by_contra hext
  exact hno (hasFrac_of_good Gr fun φ hφ => h W Gr hn hδ hext φ hφ)

end NashWilliams.Frac

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Theorem 2.6 (robust regular fractional decompositions), from Theorem 1.6

Following §11 of the paper, Theorem 2.6 is derived from
* `theorem_1_6` — Theorem 1.6, the stability version of the Fractional Nash-Williams
  Conjecture (main result of Part II of the paper), and
* `lemma_11_6` — Lemma 11.6 (random induced subgraphs of a non-extremal graph are, with high
  probability, non-extremal with high minimum degree), stated in counting form; the paper derives
  it from the estimability of max-cut (Theorem 11.4, a result from the property-testing
  literature) and Chernoff bounds; it is proved in `RequestProject.NW18.Lemma116`,

together with the deterministic averaging argument of Lemmas 11.8–11.10, which is fully proved
here (`prop_11_8`, `lemma_11_9`, `exists_edge_partition`, `good_set_achievable` and the proof of
`theorem_2_6`).

**Status:** fully proved. `lemma_11_6` is proved (`lemma_11_6_proof`); `theorem_1_6` is proved in
`RequestProject.FracStab.Main` (`theorem_1_6_proof`) from Theorem 10.9 of the paper
(`NashWilliams.Frac.rules_nonneg`, proved, together with Lemma 9.6 `local_structure`).
-/

namespace NashWilliams18

open Finset

/-- **Theorem 1.6** (Fractional stability). For each sufficiently small `σ > 0` there is
`ε > 0` such that for all large `n`: every graph `G` on `n` vertices with
`δ(G) ≥ (3/4 - ε) n` and no fractional triangle decomposition is `σ`-extremal.
(Main result of Part II of the paper; proved in `RequestProject.FracStab.Main` from
`NashWilliams.Frac.rules_nonneg`, the core of Theorem 10.9.) -/
theorem theorem_1_6 :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ,
      ∀ (W : Type) [Fintype W] [DecidableEq W] (Gr : SimpleGraph W) [DecidableRel Gr.Adj],
        n₀ ≤ Fintype.card W → (3 / 4 - ε) * (Fintype.card W : ℝ) ≤ (Gr.minDegree : ℝ) →
        ¬ NashWilliams.HasFractionalTriangleDecomposition Gr → IsExtremal σ Gr :=
  NashWilliams.Frac.theorem_1_6_proof

open Classical in
/-- **Lemma 11.6** (counting form). For all `ε, ρ, σ > 0` and all large `k`, for all large `n`:
if `G` has `n` vertices, `δ(G) ≥ (3/4 - ε) n` and `G` is not `σ`-extremal, then for every edge
`uv` at least a `(1 - ρ)`-fraction of the `k`-sets containing `u, v` are good.
(Proved in `RequestProject.NW18.Lemma116`, following the paper: Chernoff-type bounds and the
estimability of max-cut, Theorem 11.4, for uniformly random samples.) -/
theorem lemma_11_6 :
    ∀ ε ρ σ : ℝ, 0 < ε → 0 < ρ → 0 < σ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ n₁ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₁ ≤ Fintype.card V → (3 / 4 - ε) * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ) →
        ¬ IsExtremal σ G → ∀ u v, G.Adj u v →
        (1 - ρ) * ((Fintype.card V - 2).choose (k - 2) : ℝ) ≤
          ((((univ : Finset V).powersetCard k).filter
            (fun S => u ∈ S ∧ v ∈ S ∧ IsGoodSet G ε σ S)).card : ℝ) :=
  lemma_11_6_proof

lemma card_filter_mem_edgeFinset {W : Type*} [Fintype W] [DecidableEq W] (Gr : SimpleGraph W)
    [DecidableRel Gr.Adj] (v : W) :
    (Gr.edgeFinset.filter (fun e => v ∈ e)).card = Gr.degree v := by
  rw [← Gr.card_incidenceFinset_eq_degree, Gr.incidenceFinset_eq_filter]

/-- Lemma 11.10, the part concerning one good set: on a good set `S`, every target `φ` with
values in `[1 - 1/C', 1]` is the load of a fractional triangle packing of `G[S]` (lifted to
`G`), provided Theorem 1.6 holds for `σ/4`. -/
theorem good_set_achievable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {σ ε ε₁ : ℝ} (hσ : 0 ≤ σ) {n₁ : ℕ}
    (h16 : ∀ (W : Type) [Fintype W] [DecidableEq W] (Gr : SimpleGraph W) [DecidableRel Gr.Adj],
      n₁ ≤ Fintype.card W → (3 / 4 - ε₁) * (Fintype.card W : ℝ) ≤ (Gr.minDegree : ℝ) →
      ¬ NashWilliams.HasFractionalTriangleDecomposition Gr → IsExtremal (σ / 4) Gr)
    (S : Finset V) (hS : IsGoodSet G ε σ S) (hk : n₁ ≤ S.card)
    (d C' : ℕ) (hd : 2 * ε * S.card + d ≤ ε₁ * S.card) (hdσ : (d : ℝ) ≤ σ * S.card / 4)
    (hC' : 1 ≤ C') (hC'd : 2 * S.card ≤ C' * d)
    (φ : Sym2 V → ℝ) (hφ : ∀ u v, u ∈ S → v ∈ S → G.Adj u v →
      1 - 1 / (C' : ℝ) ≤ φ s(u, v) ∧ φ s(u, v) ≤ 1) :
    ∃ ψ : Finset V → ℝ, (∀ T, 0 ≤ ψ T) ∧ (∀ T, ¬ T ⊆ S → ψ T = 0) ∧
      (∀ T ∈ G.cliqueFinset 3, ψ T ≤ 1) ∧
      ∀ u v, G.Adj u v → load G ψ u v = if u ∈ S ∧ v ∈ S then φ s(u, v) else 0 := by
  set Gs := G.induce (S : Set V)
  have hcard : Fintype.card (S : Set V) = S.card := by simp
  -- robustness of `G[S]` under deletions, by Theorem 1.6
  have hfrac : ∀ H : Finset (Sym2 (S : Set V)), (∀ v, (H.filter (fun f => v ∈ f)).card ≤ d) →
      NashWilliams.HasFractionalTriangleDecomposition (del Gs H) := by
    intro H hH
    by_contra hno
    have hmin := minDegree_deleteEdges_ge Gs H d hH
    have hmin' : ((Gs.minDegree : ℕ) : ℝ) ≤ (del Gs H).minDegree + d := by exact_mod_cast hmin
    have hδ : (3 / 4 - ε₁) * (Fintype.card (S : Set V) : ℝ) ≤ ((del Gs H).minDegree : ℝ) := by
      rw [hcard]; have := hS.1; linarith
    refine not_extremal_deleteEdges Gs hσ H d hH (by rw [hcard]; exact hdσ) hS.2
      (h16 _ (del Gs H) (by rw [hcard]; exact hk) hδ hno)
  -- an edge partition of `G[S]`
  obtain ⟨c, hc⟩ := exists_edge_partition S.card d C' hC' hC'd Gs.edgeFinset
    (fun e he => Gs.not_isDiag_of_mem_edgeSet (by simpa using he)) (fun v => by
      rw [card_filter_mem_edgeFinset, ← hcard]
      exact (Gs.degree_lt_card_verts v).le)
  -- Lemma 11.9 on `G[S]`
  obtain ⟨ψ', hψ'0, hψ'⟩ := lemma_11_9 Gs d C' hC' c hc hfrac (fun e => φ (e.map Subtype.val))
    (fun e he => by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : Gs.Adj a b := by simpa using he
        simpa using hφ a b (by simp) (by simp) hab)
  refine ⟨liftW S ψ', liftW_nonneg S hψ'0, fun T hT => liftW_of_not_subset S ψ' hT,
    fun T hT => ?_, fun u v huv => ?_⟩
  · by_cases hTS : T ⊆ S
    · simp only [liftW, if_pos hTS]
      set T' := T.subtype (· ∈ (S : Set V))
      have hT' : Gs.IsNClique 3 T' := by
        rw [isNClique_induce_iff, map_subtype_eq S T hTS]
        simpa using hT
      obtain ⟨x, y, z, hxy, hxz, hyz, hT'eq⟩ := card_eq_three.mp hT'.2
      have hxy' : Gs.Adj x y := hT'.1 (by simp [hT'eq]) (by simp [hT'eq]) hxy
      have hload := hψ' x y hxy'
      have hle : ψ' T' ≤ load Gs ψ' x y := by
        unfold load
        refine single_le_sum (f := ψ') (fun t _ => hψ'0 t) ?_
        simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff]
        exact ⟨hT', by simp [hT'eq], by simp [hT'eq]⟩
      have := (hφ x.1 y.1 (by simp) (by simp) hxy').2
      simp only [Sym2.map_mk] at hload
      linarith
    · simp [liftW, hTS]
  · by_cases h : u ∈ S ∧ v ∈ S
    · rw [if_pos h, load_liftW G S ψ' h.1 h.2, hψ' ⟨u, by simpa using h.1⟩ ⟨v, by simpa using h.2⟩ huv]
      simp
    · rw [if_neg h, load_liftW_of_not_mem G S ψ' h]

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Proof of Theorem 2.6 from Theorem 1.6 and Lemma 11.6 (Lemma 11.10, averaging)
-/

namespace NashWilliams18

open Finset

lemma choose_ratio (n k : ℕ) (hn : 3 ≤ n) (hk : 3 ≤ k) :
    (n - 2).choose (k - 2) * (k - 2) = (n - 2) * (n - 3).choose (k - 3) := by
  have h1 : n - 2 = (n - 3) + 1 := by omega
  have h2 : k - 2 = (k - 3) + 1 := by omega
  rw [h1, h2, Nat.add_one_mul_choose_eq]

/-- At most `n - 2` triangles contain two given distinct vertices. -/
lemma card_triangles_through_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    ((G.cliqueFinset 3).filter (fun T => u ∈ T ∧ v ∈ T)).card ≤ Fintype.card V := by
  calc ((G.cliqueFinset 3).filter (fun T => u ∈ T ∧ v ∈ T)).card
      ≤ ((univ.powersetCard 3).filter (fun T => ({u, v} : Finset V) ⊆ T)).card := by
        apply card_le_card
        intro T hT
        simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff] at hT
        simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
        refine ⟨hT.1.2, ?_⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hT.2.1
        · exact hT.2.2
    _ ≤ (Fintype.card V - ({u, v} : Finset V).card).choose (3 - ({u, v} : Finset V).card) :=
        card_supsets_le _ 3
    _ ≤ Fintype.card V := by rw [card_pair huv]; simp

/-- **Lemma 11.10** (averaging), in the form used for Theorem 2.6.  Let `Good` be a family of
`k`-sets such that every edge lies in at least `(1 - ρ) C(n-2, k-2)` of them, and on every
`S ∈ Good` every target with values in `[1 - θ, 1]` (where `ε₀ + ρ ≤ θ`) is the load of a
fractional triangle packing of `G[S]`.  Then `G` has a `(1/ε₀ + 4k + 1)`-regular fractional
triangle decomposition. -/
theorem averaging_regular {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (Good : Finset (Finset V)) (k : ℕ) (hk3 : 3 ≤ k)
    (hGood : ∀ S ∈ Good, S.card = k) (hn : k + 4 ≤ Fintype.card V)
    {ρ ε₀ θ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hθ : ε₀ + ρ ≤ θ)
    (hcnt : ∀ u v, G.Adj u v → (1 - ρ) * ((Fintype.card V - 2).choose (k - 2) : ℝ) ≤
      ((Good.filter (fun S => u ∈ S ∧ v ∈ S)).card : ℝ))
    (hach : ∀ S ∈ Good, ∀ φ : Sym2 V → ℝ,
      (∀ u v, u ∈ S → v ∈ S → G.Adj u v → 1 - θ ≤ φ s(u, v) ∧ φ s(u, v) ≤ 1) →
      ∃ ψ : Finset V → ℝ, (∀ T, 0 ≤ ψ T) ∧ (∀ T, ¬ T ⊆ S → ψ T = 0) ∧
        (∀ T ∈ G.cliqueFinset 3, ψ T ≤ 1) ∧
        ∀ u v, G.Adj u v → load G ψ u v = if u ∈ S ∧ v ∈ S then φ s(u, v) else 0) :
    ∃ w, IsRegularFracDecomp G (1 / ε₀ + 4 * k + 1) w := by
  classical
  obtain ⟨n, hn_def⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hn_def] at hn hcnt
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  obtain ⟨B, hB_def⟩ : ∃ B, B = (n - 2).choose (k - 2) := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = (n - 3).choose (k - 3) := ⟨_, rfl⟩
  rw [← hB_def] at hcnt
  have hBpos : 0 < B := by rw [hB_def]; exact Nat.choose_pos (by omega)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  obtain ⟨h₀, hh₀_def⟩ : ∃ h₀ : ℝ, h₀ = (1 - ρ) * B := ⟨_, rfl⟩
  rw [← hh₀_def] at hcnt
  have hh₀ : 0 < h₀ := by
    have : 0 < 1 - ρ := by linarith
    rw [hh₀_def]; positivity
  obtain ⟨w₀, hw₀_def⟩ : ∃ w₀ : ℝ, w₀ = ε₀ / n := ⟨_, rfl⟩
  obtain ⟨cntF, hcntF_def⟩ : ∃ f : V → V → ℕ,
      ∀ u v, f u v = ((G.cliqueFinset 3).filter (fun T => u ∈ T ∧ v ∈ T)).card :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨cntH, hcntH_def⟩ : ∃ f : V → V → ℕ,
      ∀ u v, f u v = (Good.filter (fun S => u ∈ S ∧ v ∈ S)).card := ⟨_, fun _ _ => rfl⟩
  have hcntF_symm : ∀ u v, cntF u v = cntF v u := by
    intro u v; rw [hcntF_def, hcntF_def]; simp only [and_comm]
  have hcntH_symm : ∀ u v, cntH u v = cntH v u := by
    intro u v; rw [hcntH_def, hcntH_def]; simp only [and_comm]
  have hcntF_le : ∀ u v, u ≠ v → cntF u v ≤ n := by
    intro u v huv; rw [hcntF_def, hn_def]; exact card_triangles_through_le G huv
  have hcntH_le : ∀ u v, u ≠ v → cntH u v ≤ B := by
    intro u v huv
    rw [hcntH_def]
    calc (Good.filter (fun S => u ∈ S ∧ v ∈ S)).card
        ≤ ((univ.powersetCard k).filter (fun S => ({u, v} : Finset V) ⊆ S)).card := by
          apply card_le_card
          intro S hS
          simp only [mem_filter] at hS
          simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
          refine ⟨hGood S hS.1, ?_⟩
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hS.2.1
          · exact hS.2.2
      _ ≤ (Fintype.card V - ({u, v} : Finset V).card).choose (k - ({u, v} : Finset V).card) :=
          card_supsets_le _ k
      _ = B := by rw [card_pair huv, hB_def, hn_def]
  have hcntH_ge : ∀ u v, G.Adj u v → h₀ ≤ cntH u v := by
    intro u v huv; rw [hcntH_def]; exact hcnt u v huv
  -- the target loads
  obtain ⟨φ, hφuv⟩ : ∃ φ : Sym2 V → ℝ,
      ∀ u v, φ s(u, v) = (1 - w₀ * cntF u v) * h₀ / cntH u v :=
    ⟨Sym2.lift ⟨fun u v => (1 - w₀ * cntF u v) * h₀ / cntH u v, fun u v => by
      dsimp (config := { failIfUnchanged := false }) only; rw [hcntF_symm u v, hcntH_symm u v]⟩, fun _ _ => rfl⟩
  have hφ_bounds : ∀ u v, G.Adj u v → 1 - θ ≤ φ s(u, v) ∧ φ s(u, v) ≤ 1 := by
    intro u v huv
    rw [hφuv]
    have hF : (cntF u v : ℝ) ≤ n := by exact_mod_cast hcntF_le u v huv.ne
    have hH1 := hcntH_ge u v huv
    have hH2 : (cntH u v : ℝ) ≤ B := by exact_mod_cast hcntH_le u v huv.ne
    have hHpos : (0 : ℝ) < cntH u v := lt_of_lt_of_le hh₀ hH1
    have hwF : w₀ * cntF u v ≤ ε₀ := by
      rw [hw₀_def, div_mul_eq_mul_div, div_le_iff₀ hnpos]
      exact mul_le_mul_of_nonneg_left hF hε₀.le
    have hwF0 : 0 ≤ w₀ * cntF u v := by rw [hw₀_def]; positivity
    have hratio1 : h₀ / cntH u v ≤ 1 := by rw [div_le_one hHpos]; exact hH1
    have hratio2 : 1 - ρ ≤ h₀ / cntH u v := by
      rw [le_div_iff₀ hHpos, hh₀_def]
      have : 0 ≤ 1 - ρ := by linarith
      exact mul_le_mul_of_nonneg_left hH2 this
    rw [mul_div_assoc]
    constructor
    · have : (1 - ε₀) * (1 - ρ) ≤ (1 - w₀ * cntF u v) * (h₀ / cntH u v) :=
        mul_le_mul (by linarith) hratio2 (by linarith) (by linarith)
      nlinarith
    · calc (1 - w₀ * cntF u v) * (h₀ / cntH u v) ≤ 1 * 1 :=
            mul_le_mul (by linarith) hratio1 (by positivity) (by norm_num)
        _ = 1 := by norm_num
  have hach' : ∀ S ∈ Good, ∃ ψ : Finset V → ℝ, (∀ T, 0 ≤ ψ T) ∧ (∀ T, ¬ T ⊆ S → ψ T = 0) ∧
      (∀ T ∈ G.cliqueFinset 3, ψ T ≤ 1) ∧
      ∀ u v, G.Adj u v → load G ψ u v = if u ∈ S ∧ v ∈ S then φ s(u, v) else 0 :=
    fun S hS => hach S hS φ (fun u v _ _ huv => hφ_bounds u v huv)
  choose! ψ hψ0 hψS hψ1 hψload using hach'
  -- the averaged weighting
  refine ⟨fun T => w₀ + (1 / h₀) * ∑ S ∈ Good, ψ S T, ⟨fun T => ?_, fun u v huv => ?_⟩,
    fun T hT => ?_⟩
  · have : 0 ≤ ∑ S ∈ Good, ψ S T := sum_nonneg fun S hS => hψ0 S hS T
    have : 0 ≤ w₀ := by rw [hw₀_def]; positivity
    positivity
  · -- the loads are all `1`
    have hsplit : ∑ t ∈ G.cliqueFinset 3 with u ∈ t ∧ v ∈ t,
        (w₀ + (1 / h₀) * ∑ S ∈ Good, ψ S t) =
        w₀ * cntF u v + (1 / h₀) * ∑ S ∈ Good, load G (ψ S) u v := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hcntF_def, mul_comm]
      congr 2
      unfold load
      rw [sum_comm]
    rw [hsplit]
    have hsum : ∑ S ∈ Good, load G (ψ S) u v = cntH u v * φ s(u, v) := by
      rw [sum_congr rfl fun S hS => hψload S hS u v huv, ← sum_filter, sum_const,
        nsmul_eq_mul, hcntH_def]
    rw [hsum, hφuv]
    have hHpos : (0 : ℝ) < cntH u v := lt_of_lt_of_le hh₀ (hcntH_ge u v huv)
    field_simp
    ring
  · -- regularity
    rw [← hn_def]
    have hTsum : ∑ S ∈ Good, ψ S T ≤ M := by
      have hT3 : T.card = 3 := (SimpleGraph.mem_cliqueFinset_iff.mp hT).2
      have hcard : (Good.filter (fun S => T ⊆ S)).card ≤ M := by
        calc (Good.filter (fun S => T ⊆ S)).card ≤
            ((univ.powersetCard k).filter (fun S => T ⊆ S)).card := by
              apply card_le_card
              intro S hS
              simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
              exact ⟨hGood S hS.1, hS.2⟩
          _ ≤ (Fintype.card V - T.card).choose (k - T.card) := card_supsets_le T k
          _ = M := by rw [hT3, hM_def, hn_def]
      calc ∑ S ∈ Good, ψ S T = ∑ S ∈ Good.filter (fun S => T ⊆ S), ψ S T := by
            rw [sum_filter_of_ne]
            intro S hS hne
            by_contra h
            exact hne (hψS S hS T h)
        _ ≤ ∑ S ∈ Good.filter (fun S => T ⊆ S), (1 : ℝ) :=
            sum_le_sum fun S hS => hψ1 S (mem_filter.mp hS).1 T hT
        _ = (Good.filter (fun S => T ⊆ S)).card := by simp
        _ ≤ M := by exact_mod_cast hcard
    have hTnonneg : 0 ≤ ∑ S ∈ Good, ψ S T := sum_nonneg fun S hS => hψ0 S hS T
    have hrest : 0 ≤ (1 / h₀) * ∑ S ∈ Good, ψ S T := by positivity
    constructor
    · have h1 : 1 / ((1 / ε₀ + 4 * k + 1) * n) ≤ ε₀ / n := by
        rw [div_le_div_iff₀ (by positivity) hnpos]
        have h2 : 1 ≤ ε₀ * (1 / ε₀ + 4 * k + 1) := by
          rw [mul_add, mul_add, mul_one_div_cancel hε₀.ne']
          have : 0 ≤ ε₀ * (4 * k) := by positivity
          linarith
        nlinarith
      rw [← hw₀_def] at h1
      linarith
    · -- `M / h₀ ≤ 4k/n`
      have hratio : (B : ℝ) * (k - 2) = (n - 2) * M := by
        have := choose_ratio n k (by omega) hk3
        rw [← hB_def, ← hM_def] at this
        have h' : ((B * (k - 2) : ℕ) : ℝ) = (((n - 2) * M : ℕ) : ℝ) := by rw [this]
        push_cast [Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_sub (show 2 ≤ n by omega)] at h'
        linarith
      have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have hMh : (M : ℝ) / h₀ ≤ 4 * k / n := by
        rw [div_le_div_iff₀ hh₀ hnpos, hh₀_def]
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        have h1 : (M : ℝ) * (n - 2) ≤ B * k := by nlinarith
        have h3 : (1 : ℝ) / 2 ≤ 1 - ρ := by linarith
        have h4 : (M : ℝ) * n ≤ 2 * (B * k) := by nlinarith
        nlinarith
      have hstep : (1 / h₀) * ∑ S ∈ Good, ψ S T ≤ M / h₀ := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right hTsum hh₀.le
      calc w₀ + (1 / h₀) * ∑ S ∈ Good, ψ S T ≤ ε₀ / n + 4 * k / n := by
            rw [hw₀_def]; linarith
        _ ≤ (1 / ε₀ + 4 * k + 1) / n := by
            rw [← add_div]
            apply div_le_div_of_nonneg_right _ hnpos.le
            have : 1 ≤ 1 / ε₀ := by rw [le_div_iff₀ hε₀]; linarith
            linarith

/-- **Theorem 2.6.** For each sufficiently small `σ > 0` there are `ε > 0` and `C ≥ 1` such that
for all large `n`: every graph `G` on `n` vertices with `δ(G) ≥ (3/4 - ε) n` that has no
`C`-regular fractional triangle decomposition is `σ`-extremal.
Proved from Theorem 1.6 and Lemma 11.6 by the averaging argument of Lemma 11.10. -/
theorem theorem_2_6 :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V → (3 / 4 - ε) * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ) →
        (¬ ∃ w, IsRegularFracDecomp G C w) → IsExtremal σ G := by
  classical
  obtain ⟨σ₀, hσ₀, h16⟩ := theorem_1_6
  refine ⟨4 * σ₀, by positivity, fun σ hσ hσσ₀ => ?_⟩
  obtain ⟨ε₁, hε₁, n₁, h16'⟩ := h16 (σ / 4) (by positivity) (by linarith)
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min (ε₁ / 2) (σ / 4) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; exact lt_min (by positivity) (by positivity)
  have hηε : η ≤ ε₁ / 2 := by rw [hη_def]; exact min_le_left _ _
  have hησ : η ≤ σ / 4 := by rw [hη_def]; exact min_le_right _ _
  obtain ⟨C', hC'_def⟩ : ∃ C' : ℕ, C' = ⌈8 / η⌉₊ + 1 := ⟨_, rfl⟩
  have hC'1 : 1 ≤ C' := by omega
  have hC'R : (1 : ℝ) ≤ C' := by exact_mod_cast hC'1
  have hC'η : 8 / η ≤ (C' : ℝ) := by
    calc 8 / η ≤ ⌈8 / η⌉₊ := Nat.le_ceil _
      _ ≤ (C' : ℝ) := by rw [hC'_def]; push_cast; linarith
  have hρ : (0 : ℝ) < 1 / (2 * C') := by positivity
  have hρ2 : 1 / (2 * (C' : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε₀1 : 1 / (2 * (C' : ℝ)) ≤ 1 := by linarith
  have hθ : 1 / (2 * (C' : ℝ)) + 1 / (2 * C') ≤ 1 / C' := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  obtain ⟨k₀, hk₀⟩ := lemma_11_6 (η / 4) (1 / (2 * C')) σ (by positivity) hρ hσ
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = max k₀ (max n₁ (max 3 ⌈4 / η⌉₊)) := ⟨_, rfl⟩
  have hkk₀ : k₀ ≤ k := by rw [hk_def]; exact le_max_left _ _
  have hkn₁ : n₁ ≤ k := by rw [hk_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hk3 : 3 ≤ k := by
    rw [hk_def]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hkη : 4 / η ≤ (k : ℝ) := by
    calc 4 / η ≤ ⌈4 / η⌉₊ := Nat.le_ceil _
      _ ≤ (k : ℝ) := by
        rw [hk_def]
        exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
          (le_max_right _ _)
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨n₂, hn₂⟩ := hk₀ k hkk₀
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = ⌊η * k / 2⌋₊ := ⟨_, rfl⟩
  have hηk : 2 ≤ η * k / 2 := by
    rw [div_le_iff₀ hη] at hkη
    linarith
  have hd_le : (d : ℝ) ≤ η * k / 2 := by rw [hd_def]; exact Nat.floor_le (by positivity)
  have hd_ge : η * k / 4 ≤ (d : ℝ) := by
    have := Nat.lt_floor_add_one (η * k / 2)
    rw [← hd_def] at this
    linarith
  have hd_main : 2 * (η / 4) * k + d ≤ ε₁ * k := by nlinarith
  have hd_σ : (d : ℝ) ≤ σ * k / 4 := by nlinarith
  have hC'd : 2 * k ≤ C' * d := by
    have h1 : (2 * k : ℝ) ≤ C' * d := by
      have : 8 / η * (η * k / 4) = 2 * k := by field_simp; ring
      calc (2 * k : ℝ) = 8 / η * (η * k / 4) := this.symm
        _ ≤ C' * d := mul_le_mul hC'η hd_ge (by positivity) (by positivity)
    exact_mod_cast h1
  refine ⟨η / 4, by positivity, 1 / (1 / (2 * C')) + 4 * k + 1, ?_, max n₂ (k + 4),
    fun V _ _ G _ hn hδ hno => ?_⟩
  · have : 0 < 1 / (1 / (2 * (C' : ℝ))) := by positivity
    have : (0 : ℝ) ≤ 4 * k := by positivity
    linarith
  by_contra hnx
  apply hno
  refine averaging_regular G (((univ : Finset V).powersetCard k).filter
      (fun S => IsGoodSet G (η / 4) σ S)) k hk3 (fun S hS => ?_) (le_trans (le_max_right _ _) hn)
    hρ hρ2 hρ hε₀1 hθ (fun u v huv => ?_) (fun S hS φ hφ => ?_)
  · simp only [mem_filter, mem_powersetCard] at hS; exact hS.1.2
  · refine (hn₂ V G (le_trans (le_max_left _ _) hn) hδ hnx u v huv).trans (le_of_eq ?_)
    congr 2
    ext S
    simp only [mem_filter]
    tauto
  · simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    obtain ⟨hSk, hSgood⟩ := hS
    exact good_set_achievable G hσ.le h16' S hSgood (by rw [hSk]; exact hkn₁) d C'
      (by rw [hSk]; exact hd_main) (by rw [hSk]; exact hd_σ) hC'1 (by rw [hSk]; exact hC'd) φ hφ

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Explicit `K₃`-hinges on eight vertices (towards Lemma 14.4)

For two triangles `T₁ = u₁u₂v₁` and `T₂ = u₁u₂v₂` sharing the edge `u₁u₂`, the paper's hinges
in Lemma 14.4 are *bipyramids over a 6-cycle* with `T₁ ∪ T₂` removed:

* type 1: poles `v₁, v₂` over the cycle `u₁ x₁ x₂ x₃ x₄ u₂` (a path of length 5 from `u₁` to
  `u₂` in the common neighbourhood of `v₁, v₂`);
* type 2: poles `u₂, w` over the cycle `u₁ v₁ a b c v₂` (`w` a common neighbour of
  `u₁, v₁, v₂`, and `v₁ a b c v₂` a path in the common neighbourhood of `w, u₂`).

Both are verified once on the vertex set `Fin 8` (by `decide`) and transported into the host
graph along the injective map given by the eight vertices.
-/

namespace NashWilliams18

open Finset PartitionedTriangleAbsorption

/-! ### The models on `Fin 8`
Vertices: `0 = u₁, 1 = u₂, 2 = v₁, 3 = v₂`, and `4, 5, 6, 7` are `x₁, …, x₄` (type 1) or
`w, a, b, c` (type 2). -/

/-- Model of `T₁ = u₁u₂v₁`. -/
def mT1 : Finset (Fin 8) := {0, 1, 2}
/-- Model of `T₂ = u₁u₂v₂`. -/
def mT2 : Finset (Fin 8) := {0, 1, 3}

/-- Model hinge of type 1. -/
def mH1 : Finset (Sym2 (Fin 8)) :=
  {s(2, 4), s(2, 5), s(2, 6), s(2, 7), s(3, 4), s(3, 5), s(3, 6), s(3, 7),
    s(0, 4), s(4, 5), s(5, 6), s(6, 7), s(7, 1)}

/-- Model hinge of type 2. -/
def mH2 : Finset (Sym2 (Fin 8)) :=
  {s(1, 5), s(1, 6), s(1, 7), s(4, 0), s(4, 2), s(4, 5), s(4, 6), s(4, 7), s(4, 3),
    s(2, 5), s(5, 6), s(6, 7), s(7, 3)}

lemma isDecomp_onePart_of {W : Type*} [Fintype W] [DecidableEq W] (E : Finset (Sym2 W))
    (D : Finset (Finset W)) (h1 : ∀ s ∈ D, s.card = 3)
    (h2 : ∀ s ∈ D, ∀ t ∈ D, s ≠ t → Disjoint (triEdges s) (triEdges t))
    (h3 : D.biUnion triEdges = E) : IsDecomp onePart K3fam E D :=
  ⟨fun s hs => ⟨h1 s hs, by rw [map_onePart (h1 s hs)]; simp [K3fam]⟩,
    fun s hs t ht hst => h2 s hs t ht hst, h3⟩

lemma model_hinge1 : IsHinge onePart K3fam mT1 mT2 mH1 := by
  refine ⟨by decide +kernel, ⟨{{2, 0, 4}, {3, 4, 5}, {2, 5, 6}, {3, 6, 7}, {2, 7, 1}},
    isDecomp_onePart_of _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
    ⟨{{3, 0, 4}, {2, 4, 5}, {3, 5, 6}, {2, 6, 7}, {3, 7, 1}},
    isDecomp_onePart_of _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩⟩

lemma model_hinge2 : IsHinge onePart K3fam mT1 mT2 mH2 := by
  refine ⟨by decide +kernel, ⟨{{4, 0, 2}, {1, 2, 5}, {4, 5, 6}, {1, 6, 7}, {4, 7, 3}},
    isDecomp_onePart_of _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
    ⟨{{4, 2, 5}, {1, 5, 6}, {4, 6, 7}, {1, 7, 3}, {4, 3, 0}},
    isDecomp_onePart_of _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩⟩

lemma vertSet_mH1 : vertSet mH1 = univ := by decide +kernel
lemma vertSet_mH2 : vertSet mH2 = univ := by decide +kernel

/-! ### Transport along an injective map -/

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

omit [Fintype W] [Fintype V] in
lemma triEdges_map (f : W ↪ V) (s : Finset W) :
    triEdges (s.map f) = (triEdges s).map f.sym2Map := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [mk_mem_triEdges]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_map.mpr
        ⟨s(a, b), mk_mem_triEdges.mpr ⟨ha, hb, fun h => hxy (by rw [h])⟩, rfl⟩
    · intro h
      obtain ⟨e, he, hee⟩ := Finset.mem_map.mp h
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := mk_mem_triEdges.mp he
        simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at hee
        rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨mem_map_of_mem f ha, mem_map_of_mem f hb, fun h => hab (f.injective h)⟩
        · exact ⟨mem_map_of_mem f hb, mem_map_of_mem f ha, fun h => hab (f.injective h).symm⟩

/-- The embedding `s ↦ f '' s` on finite sets. -/
def finsetMapEmb (f : W ↪ V) : Finset W ↪ Finset V := ⟨fun s => s.map f, map_injective f⟩

omit [Fintype W] [Fintype V] in
lemma isDecomp_map (f : W ↪ V) {E : Finset (Sym2 W)} {D : Finset (Finset W)}
    (h : IsDecomp onePart K3fam E D) :
    IsDecomp onePart K3fam (E.map f.sym2Map) (D.map (finsetMapEmb f)) := by
  obtain ⟨hT, hdisj, hU⟩ := h
  refine ⟨fun s hs => ?_, fun s hs t ht hst => ?_, ?_⟩
  · simp only [mem_map, finsetMapEmb, Function.Embedding.coeFn_mk] at hs
    obtain ⟨s, hs, rfl⟩ := hs
    have h3 : (s.map f).card = 3 := by rw [card_map]; exact (hT s hs).1
    exact ⟨h3, by rw [map_onePart h3]; simp [K3fam]⟩
  · simp only [coe_map, Set.mem_image, mem_coe, finsetMapEmb, Function.Embedding.coeFn_mk]
      at hs ht
    obtain ⟨s, hs, rfl⟩ := hs
    obtain ⟨t, ht, rfl⟩ := ht
    have hst' : s ≠ t := fun h => hst (by rw [h])
    show Disjoint (triEdges (s.map f)) (triEdges (t.map f))
    rw [triEdges_map, triEdges_map, disjoint_map]
    exact hdisj hs ht hst'
  · rw [← hU]
    ext e
    simp only [mem_biUnion, mem_map, finsetMapEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, he⟩
      rw [triEdges_map, mem_map] at he
      obtain ⟨e', he', rfl⟩ := he
      exact ⟨e', ⟨s, hs, he'⟩, rfl⟩
    · rintro ⟨e', ⟨s, hs, he'⟩, rfl⟩
      exact ⟨s.map f, ⟨s, hs, rfl⟩, by rw [triEdges_map]; exact mem_map_of_mem _ he'⟩

omit [Fintype W] [Fintype V] in
lemma isHinge_map (f : W ↪ V) {S S' : Finset W} {H : Finset (Sym2 W)}
    (h : IsHinge onePart K3fam S S' H) :
    IsHinge onePart K3fam (S.map f) (S'.map f) (H.map f.sym2Map) := by
  obtain ⟨hd, ⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩⟩ := h
  refine ⟨?_, ⟨D₁.map (finsetMapEmb f), ?_⟩, ⟨D₂.map (finsetMapEmb f), ?_⟩⟩
  · rw [triEdges_map, triEdges_map, ← map_union, disjoint_map]; exact hd
  · rw [triEdges_map, triEdges_map, ← Finset.map_sdiff, ← map_union]; exact isDecomp_map f hD₁
  · rw [triEdges_map, triEdges_map, ← Finset.map_sdiff, ← map_union]; exact isDecomp_map f hD₂

omit [Fintype W] in
lemma vertSet_map (f : W ↪ V) (H : Finset (Sym2 W)) [Fintype W] :
    vertSet (H.map f.sym2Map) = (vertSet H).map f := by
  ext v
  simp only [vertSet, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sym2Map_apply]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
    rw [Sym2.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, ⟨e, he, hw⟩, rfl⟩
  · rintro ⟨w, ⟨e, he, hw⟩, rfl⟩
    exact ⟨_, ⟨e, he, rfl⟩, Sym2.mem_map.mpr ⟨w, hw, rfl⟩⟩

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Hinge configurations for Lemma 14.4

The eight vertices `u₁, u₂, v₁, v₂, x₁, x₂, x₃, x₄` of a configuration, configurations of a
model hinge, and their number.
-/

namespace NashWilliams18

open Finset PartitionedTriangleAbsorption

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The eight vertices of a configuration, as a map `Fin 8 → V`. -/
def cfgVec (u₁ u₂ v₁ v₂ : V) (x : V × V × V × V) : Fin 8 → V :=
  ![u₁, u₂, v₁, v₂, x.1, x.2.1, x.2.2.1, x.2.2.2]

section cfgVecValues
omit [Fintype V] [DecidableEq V]
variable (u₁ u₂ v₁ v₂ x₁ x₂ x₃ x₄ : V)
@[simp] lemma cfgVec_0 : cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) 0 = u₁ := rfl
@[simp] lemma cfgVec_1 : cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) 1 = u₂ := rfl
@[simp] lemma cfgVec_2 : cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) 2 = v₁ := rfl
@[simp] lemma cfgVec_3 : cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) 3 = v₂ := rfl
@[simp] lemma cfgVec_4 : cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) 4 = x₁ := rfl
@[simp] lemma cfgVec_5 : cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) 5 = x₂ := rfl
@[simp] lemma cfgVec_6 : cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) 6 = x₃ := rfl
@[simp] lemma cfgVec_7 : cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) 7 = x₄ := rfl
end cfgVecValues

/-- A **configuration** for the model hinge `M` (`mH1` or `mH2`) and the triangles `u₁u₂v₁`,
`u₁u₂v₂`: four further vertices such that all eight vertices are distinct and every edge of the
model hinge is an edge of `G`.  For `M = mH1` this says that `x₁, …, x₄` are common neighbours
of `v₁, v₂` and `u₁ x₁ x₂ x₃ x₄ u₂` is a path; for `M = mH2` (with `x = (w, a, b, c)`) that `w`
is adjacent to `u₁, v₁, v₂, a, b, c`, that `u₂` is adjacent to `a, b, c`, and that `v₁ a b c v₂`
is a path. -/
def IsCfg (M : Finset (Sym2 (Fin 8))) (G : SimpleGraph V) (u₁ u₂ v₁ v₂ : V)
    (x : V × V × V × V) : Prop :=
  Function.Injective (cfgVec u₁ u₂ v₁ v₂ x) ∧
    ∀ i j : Fin 8, s(i, j) ∈ M → G.Adj (cfgVec u₁ u₂ v₁ v₂ x i) (cfgVec u₁ u₂ v₁ v₂ x j)

open Classical in
/-- The number of configurations of type `M`. -/
noncomputable def cfgCount (M : Finset (Sym2 (Fin 8))) (G : SimpleGraph V) (u₁ u₂ v₁ v₂ : V) :
    ℕ :=
  ((univ : Finset (V × V × V × V)).filter (fun x => IsCfg M G u₁ u₂ v₁ v₂ x)).card

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Configurations versus walks

The number of configurations of a model hinge differs from the number of homomorphic copies
(where the four new vertices need not be distinct) by `O(n³)`.  The homomorphic copies of the
two model hinges are counted through walks of length four (`walk4`).
-/

namespace NashWilliams18

open Finset PartitionedTriangleAbsorption

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Homomorphic copies of the model hinge `M` on `u₁, u₂, v₁, v₂` (the four new vertices need
not be distinct). -/
noncomputable def homCount (M : Finset (Sym2 (Fin 8))) (G : SimpleGraph V) [DecidableRel G.Adj]
    (u₁ u₂ v₁ v₂ : V) : ℕ :=
  ((univ : Finset (V × V × V × V)).filter (fun x =>
    ∀ i j : Fin 8, s(i, j) ∈ M → G.Adj (cfgVec u₁ u₂ v₁ v₂ x i) (cfgVec u₁ u₂ v₁ v₂ x j))).card

omit [Fintype V] [DecidableEq V] in
lemma cfgVec_injective_of {u₁ u₂ v₁ v₂ x₁ x₂ x₃ x₄ : V}
    (h4 : Function.Injective ![u₁, u₂, v₁, v₂])
    (h1 : x₁ ∉ ({u₁, u₂, v₁, v₂} : Set V)) (h2 : x₂ ∉ ({u₁, u₂, v₁, v₂} : Set V))
    (h3 : x₃ ∉ ({u₁, u₂, v₁, v₂} : Set V)) (h5 : x₄ ∉ ({u₁, u₂, v₁, v₂} : Set V))
    (d12 : x₁ ≠ x₂) (d13 : x₁ ≠ x₃) (d14 : x₁ ≠ x₄) (d23 : x₂ ≠ x₃) (d24 : x₂ ≠ x₄)
    (d34 : x₃ ≠ x₄) :
    Function.Injective (cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄)) := by
  have e01 : u₁ ≠ u₂ := fun h => absurd (h4 (a₁ := 0) (a₂ := 1) (by simpa using h)) (by decide)
  have e02 : u₁ ≠ v₁ := fun h => absurd (h4 (a₁ := 0) (a₂ := 2) (by simpa using h)) (by decide)
  have e03 : u₁ ≠ v₂ := fun h => absurd (h4 (a₁ := 0) (a₂ := 3) (by simpa using h)) (by decide)
  have e12 : u₂ ≠ v₁ := fun h => absurd (h4 (a₁ := 1) (a₂ := 2) (by simpa using h)) (by decide)
  have e13 : u₂ ≠ v₂ := fun h => absurd (h4 (a₁ := 1) (a₂ := 3) (by simpa using h)) (by decide)
  have e23 : v₁ ≠ v₂ := fun h => absurd (h4 (a₁ := 2) (a₂ := 3) (by simpa using h)) (by decide)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1 h2 h3 h5
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [cfgVec] at h ⊢ <;> tauto

/-- Homomorphic copies exceed configurations by at most `22 n³`. -/
lemma homCount_le (M : Finset (Sym2 (Fin 8))) (G : SimpleGraph V) [DecidableRel G.Adj]
    {u₁ u₂ v₁ v₂ : V} (h4 : Function.Injective ![u₁, u₂, v₁, v₂]) :
    homCount M G u₁ u₂ v₁ v₂ ≤ cfgCount M G u₁ u₂ v₁ v₂ + 22 * Fintype.card V ^ 3 := by
  classical
  set S : Finset V := {u₁, u₂, v₁, v₂}
  -- the "bad" tuples
  let B : Finset (V × V × V × V) :=
    (S ×ˢ univ ×ˢ univ ×ˢ univ) ∪ (univ ×ˢ S ×ˢ univ ×ˢ univ) ∪ (univ ×ˢ univ ×ˢ S ×ˢ univ) ∪
    (univ ×ˢ univ ×ˢ univ ×ˢ S) ∪
    ((univ : Finset (V × V × V)).image (fun y => (y.1, y.1, y.2.1, y.2.2))) ∪
    ((univ : Finset (V × V × V)).image (fun y => (y.1, y.2.1, y.1, y.2.2))) ∪
    ((univ : Finset (V × V × V)).image (fun y => (y.1, y.2.1, y.2.2, y.1))) ∪
    ((univ : Finset (V × V × V)).image (fun y => (y.1, y.2.1, y.2.1, y.2.2))) ∪
    ((univ : Finset (V × V × V)).image (fun y => (y.1, y.2.1, y.2.2, y.2.1))) ∪
    ((univ : Finset (V × V × V)).image (fun y => (y.1, y.2.1, y.2.2, y.2.2)))
  have hS : S.card ≤ 4 := card_le_four
  have hB : B.card ≤ 22 * Fintype.card V ^ 3 := by
    have hi : ∀ g : V × V × V → V × V × V × V,
        ((univ : Finset (V × V × V)).image g).card ≤ Fintype.card V ^ 3 := fun g => by
      refine card_image_le.trans ?_
      simp [card_univ, Fintype.card_prod]; ring_nf; rfl
    have hp1 : (S ×ˢ (univ : Finset V) ×ˢ (univ : Finset V) ×ˢ (univ : Finset V)).card ≤
        4 * Fintype.card V ^ 3 := by
      simp only [card_product, card_univ]
      calc _ ≤ 4 * (Fintype.card V * (Fintype.card V * Fintype.card V)) :=
            Nat.mul_le_mul_right _ hS
        _ = _ := by ring
    have hp2 : ((univ : Finset V) ×ˢ S ×ˢ (univ : Finset V) ×ˢ (univ : Finset V)).card ≤
        4 * Fintype.card V ^ 3 := by
      simp only [card_product, card_univ]
      calc _ ≤ Fintype.card V * (4 * (Fintype.card V * Fintype.card V)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hS)
        _ = _ := by ring
    have hp3 : ((univ : Finset V) ×ˢ (univ : Finset V) ×ˢ S ×ˢ (univ : Finset V)).card ≤
        4 * Fintype.card V ^ 3 := by
      simp only [card_product, card_univ]
      calc _ ≤ Fintype.card V * (Fintype.card V * (4 * Fintype.card V)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hS))
        _ = _ := by ring
    have hp4 : ((univ : Finset V) ×ˢ (univ : Finset V) ×ˢ (univ : Finset V) ×ˢ S).card ≤
        4 * Fintype.card V ^ 3 := by
      simp only [card_product, card_univ]
      calc _ ≤ Fintype.card V * (Fintype.card V * (Fintype.card V * 4)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS))
        _ = _ := by ring
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (card_union_le _ _) _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (card_union_le _ _) _) _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (card_union_le _ _) _) _) _) _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (card_union_le _ _) _) _) _) _) _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _) _) _) _) _) _)
      _).trans ?_
    have := hi (fun y => (y.1, y.1, y.2.1, y.2.2))
    have := hi (fun y => (y.1, y.2.1, y.1, y.2.2))
    have := hi (fun y => (y.1, y.2.1, y.2.2, y.1))
    have := hi (fun y => (y.1, y.2.1, y.2.1, y.2.2))
    have := hi (fun y => (y.1, y.2.1, y.2.2, y.2.1))
    have := hi (fun y => (y.1, y.2.1, y.2.2, y.2.2))
    omega
  -- every non-injective homomorphic copy is bad
  have hsub : (univ.filter (fun x : V × V × V × V =>
      ∀ i j : Fin 8, s(i, j) ∈ M → G.Adj (cfgVec u₁ u₂ v₁ v₂ x i) (cfgVec u₁ u₂ v₁ v₂ x j))) ⊆
      (univ.filter (fun x => IsCfg M G u₁ u₂ v₁ v₂ x)) ∪ B := by
    intro x hx
    rw [mem_filter] at hx
    by_cases hinj : Function.Injective (cfgVec u₁ u₂ v₁ v₂ x)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hinj, hx.2⟩)
    · refine mem_union_right _ ?_
      obtain ⟨x₁, x₂, x₃, x₄⟩ := x
      by_contra hxB
      apply hinj
      have hmem : ∀ y : V, y ∈ ({u₁, u₂, v₁, v₂} : Set V) ↔ y ∈ S := fun y => by
        simp [S]
      simp only [B, mem_union, mem_product, mem_univ, and_true, true_and, mem_image,
        Prod.mk.injEq, Prod.exists, not_or, not_exists, not_and] at hxB
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, d12⟩, d13⟩, d14⟩, d23⟩, d24⟩, d34⟩ := hxB
      refine cfgVec_injective_of h4 (by rwa [hmem]) (by rwa [hmem]) (by rwa [hmem])
        (by rwa [hmem]) ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; exact d12 x₁ x₃ x₄ rfl h rfl rfl
      · intro h; exact d13 x₁ x₂ x₄ rfl rfl h rfl
      · intro h; exact d14 x₁ x₂ x₃ rfl rfl rfl h
      · intro h; exact d23 x₁ x₂ x₄ rfl rfl h rfl
      · intro h; exact d24 x₁ x₂ x₃ rfl rfl rfl h
      · intro h; exact d34 x₁ x₂ x₃ rfl rfl rfl h
  unfold homCount cfgCount
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by convert Nat.add_le_add_left hB _

/-- Counting quadruples given by nested choices. -/
lemma sum4_le_card {α β : Type*} [DecidableEq β] (A : Finset α) (B : α → Finset α)
    (C : α → α → Finset α) (S : α → α → α → Finset α) (T : Finset β)
    (F : α → α → α → α → β)
    (hF : ∀ d ∈ A, ∀ a ∈ B d, ∀ c ∈ C d a, ∀ b ∈ S d a c, F d a c b ∈ T)
    (hinj : ∀ d a c b d' a' c' b', F d a c b = F d' a' c' b' → d = d' ∧ a = a' ∧ c = c' ∧ b = b') :
    ∑ d ∈ A, ∑ a ∈ B d, ∑ c ∈ C d a, (S d a c).card ≤ T.card := by
  have : ∑ d ∈ A, ∑ a ∈ B d, ∑ c ∈ C d a, (S d a c).card =
      (A.sigma fun d => (B d).sigma fun a => (C d a).sigma fun c => S d a c).card := by
    simp [card_sigma]
  rw [this]
  refine card_le_card_of_injOn (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ ?_
  · rintro ⟨d, a, c, b⟩ hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hp
    exact hF d hp.1 a hp.2.1 c hp.2.2.1 b hp.2.2.2
  · rintro ⟨d, a, c, b⟩ _ ⟨d', a', c', b'⟩ _ h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hinj d a c b d' a' c' b' h
    rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma mH1_cases (i j : Fin 8) (h : s(i, j) ∈ mH1) :
    (i, j) ∈ ([(2, 4), (4, 2), (2, 5), (5, 2), (2, 6), (6, 2), (2, 7), (7, 2), (3, 4), (4, 3),
      (3, 5), (5, 3), (3, 6), (6, 3), (3, 7), (7, 3), (0, 4), (4, 0), (4, 5), (5, 4), (5, 6),
      (6, 5), (6, 7), (7, 6), (7, 1), (1, 7)] : List (Fin 8 × Fin 8)) := by
  revert i j h; decide +kernel

lemma mH2_cases (i j : Fin 8) (h : s(i, j) ∈ mH2) :
    (i, j) ∈ ([(1, 5), (5, 1), (1, 6), (6, 1), (1, 7), (7, 1), (4, 0), (0, 4), (4, 2), (2, 4),
      (4, 5), (5, 4), (4, 6), (6, 4), (4, 7), (7, 4), (4, 3), (3, 4), (2, 5), (5, 2), (5, 6),
      (6, 5), (6, 7), (7, 6), (7, 3), (3, 7)] : List (Fin 8 × Fin 8)) := by
  revert i j h; decide +kernel

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma hom_mH1_of {u₁ u₂ v₁ v₂ x₁ x₂ x₃ x₄ : V}
    (h1 : G.Adj v₁ x₁ ∧ G.Adj v₂ x₁) (h2 : G.Adj v₁ x₂ ∧ G.Adj v₂ x₂)
    (h3 : G.Adj v₁ x₃ ∧ G.Adj v₂ x₃) (h4 : G.Adj v₁ x₄ ∧ G.Adj v₂ x₄)
    (a1 : G.Adj u₁ x₁) (a2 : G.Adj x₁ x₂) (a3 : G.Adj x₂ x₃) (a4 : G.Adj x₃ x₄)
    (a5 : G.Adj x₄ u₂) :
    ∀ i j : Fin 8, s(i, j) ∈ mH1 →
      G.Adj (cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) i) (cfgVec u₁ u₂ v₁ v₂ (x₁, x₂, x₃, x₄) j) := by
  intro i j h
  have hc := mH1_cases i j h
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [cfgVec_0, cfgVec_1, cfgVec_2, cfgVec_3, cfgVec_4, cfgVec_5, cfgVec_6, cfgVec_7] <;>
  first
    | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2 | exact h3.1 | exact h3.2
    | exact h4.1 | exact h4.2 | exact SimpleGraph.Adj.symm h1.1 | exact SimpleGraph.Adj.symm h1.2 | exact SimpleGraph.Adj.symm h2.1
    | exact SimpleGraph.Adj.symm h2.2 | exact SimpleGraph.Adj.symm h3.1 | exact SimpleGraph.Adj.symm h3.2 | exact SimpleGraph.Adj.symm h4.1
    | exact SimpleGraph.Adj.symm h4.2 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5
    | exact SimpleGraph.Adj.symm a1 | exact SimpleGraph.Adj.symm a2 | exact SimpleGraph.Adj.symm a3 | exact SimpleGraph.Adj.symm a4 | exact SimpleGraph.Adj.symm a5

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma hom_mH2_of {u₁ u₂ v₁ v₂ w a b c : V}
    (w1 : G.Adj w u₁) (w2 : G.Adj w v₁) (w3 : G.Adj w v₂) (wa : G.Adj w a) (wb : G.Adj w b)
    (wc : G.Adj w c) (ua : G.Adj u₂ a) (ub : G.Adj u₂ b) (uc : G.Adj u₂ c)
    (a1 : G.Adj v₁ a) (a2 : G.Adj a b) (a3 : G.Adj b c) (a4 : G.Adj c v₂) :
    ∀ i j : Fin 8, s(i, j) ∈ mH2 →
      G.Adj (cfgVec u₁ u₂ v₁ v₂ (w, a, b, c) i) (cfgVec u₁ u₂ v₁ v₂ (w, a, b, c) j) := by
  intro i j h
  have hc := mH2_cases i j h
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [cfgVec_0, cfgVec_1, cfgVec_2, cfgVec_3, cfgVec_4, cfgVec_5, cfgVec_6, cfgVec_7] <;>
  first
    | exact w1 | exact w2 | exact w3 | exact wa | exact wb | exact wc | exact ua | exact ub
    | exact uc | exact a1 | exact a2 | exact a3 | exact a4
    | exact SimpleGraph.Adj.symm w1 | exact SimpleGraph.Adj.symm w2 | exact SimpleGraph.Adj.symm w3 | exact SimpleGraph.Adj.symm wa | exact SimpleGraph.Adj.symm wb
    | exact SimpleGraph.Adj.symm wc | exact SimpleGraph.Adj.symm ua | exact SimpleGraph.Adj.symm ub | exact SimpleGraph.Adj.symm uc | exact SimpleGraph.Adj.symm a1
    | exact SimpleGraph.Adj.symm a2 | exact SimpleGraph.Adj.symm a3 | exact SimpleGraph.Adj.symm a4


/-- The common neighbourhood of `v₁, v₂`. -/
def comNb (v₁ v₂ : V) : Finset V := univ.filter (fun x => G.Adj v₁ x ∧ G.Adj v₂ x)

/-- Walks of length five `u₁ x₁ x₂ x₃ x₄ u₂` in `N(v₁) ∩ N(v₂)` give homomorphic copies of the
type-1 hinge. -/
lemma walk_le_hom1 (u₁ u₂ v₁ v₂ : V) :
    ∑ d ∈ nbIn G (comNb G v₁ v₂) u₂, walk4 G (comNb G v₁ v₂) u₁ d ≤
      homCount mH1 G u₁ u₂ v₁ v₂ := by
  unfold walk4 homCount
  set N := comNb G v₁ v₂
  refine sum4_le_card (nbIn G N u₂) (fun _ => nbIn G N u₁) (fun d _ => nbIn G N d)
    (fun _ a c => nbIn G N a ∩ nbIn G N c) _ (fun d a c b => (a, b, c, d)) ?_ ?_
  · intro d hd a ha c hc b hb
    rw [mem_nbIn] at hd ha hc
    rw [mem_inter, mem_nbIn, mem_nbIn] at hb
    have mN : ∀ {x}, x ∈ N → G.Adj v₁ x ∧ G.Adj v₂ x := fun hx => (mem_filter.mp hx).2
    rw [mem_filter]
    exact ⟨mem_univ _, hom_mH1_of G (mN ha.1) (mN hb.1.1) (mN hc.1) (mN hd.1) ha.2 hb.1.2
      (SimpleGraph.Adj.symm hb.2.2) (SimpleGraph.Adj.symm hc.2) hd.2.symm⟩
  · intro d a c b d' a' c' b' h
    simp only [Prod.mk.injEq] at h
    tauto

/-- Walks `v₁ a b c v₂` inside `D w ⊆ N(w) ∩ N(u₂)`, for `w ∈ L ⊆ N(u₁) ∩ N(v₁) ∩ N(v₂)`, give
homomorphic copies of the type-2 hinge. -/
lemma walk_le_hom2 (u₁ u₂ v₁ v₂ : V) (L : Finset V) (D : V → Finset V)
    (hL : ∀ w ∈ L, G.Adj w u₁ ∧ G.Adj w v₁ ∧ G.Adj w v₂)
    (hD : ∀ w ∈ L, ∀ y ∈ D w, G.Adj w y ∧ G.Adj u₂ y) :
    ∑ w ∈ L, walk4 G (D w) v₁ v₂ ≤ homCount mH2 G u₁ u₂ v₁ v₂ := by
  unfold walk4 homCount
  refine sum4_le_card L (fun w => nbIn G (D w) v₁) (fun w _ => nbIn G (D w) v₂)
    (fun w a c => nbIn G (D w) a ∩ nbIn G (D w) c) _ (fun w a c b => (w, a, b, c)) ?_ ?_
  · intro w hw a ha c hc b hb
    rw [mem_nbIn] at ha hc
    rw [mem_inter, mem_nbIn, mem_nbIn] at hb
    obtain ⟨w1, w2, w3⟩ := hL w hw
    rw [mem_filter]
    exact ⟨mem_univ _, hom_mH2_of G w1 w2 w3 (hD w hw a ha.1).1 (hD w hw b hb.1.1).1
      (hD w hw c hc.1).1 (hD w hw a ha.1).2 (hD w hw b hb.1.1).2 (hD w hw c hc.1).2 ha.2
      hb.1.2 (SimpleGraph.Adj.symm hb.2.2) (SimpleGraph.Adj.symm hc.2)⟩
  · intro d a c b d' a' c' b' h
    simp only [Prod.mk.injEq] at h
    tauto

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Closeness to the extremal graphs implies extremality

If `G` is `α`-close to one of `T₂(n/2)+T₂(n/2)`, `T̄₂(n/2)+T₂(n/2)`, `T̄₂(n/2)+T̄₂(n/2)` with
`α ≤ β²/8` and `α ≤ β/8`, and `n` is large, then `G` is `β`-extremal.

The proof only uses two features of the three target graphs `X` on `Fin n`: every vertex is
non-adjacent to a whole class of the four-class layout (each class has at least `(n-3)/4`
vertices), and the two halves are completely joined.
-/

namespace NashWilliams18

open Finset PartitionedTriangleAbsorption

lemma card_filter_fin_interval (n a b : ℕ) (hb : b ≤ n) :
    ((univ : Finset (Fin n)).filter (fun j => a ≤ j.val ∧ j.val < b)).card = b - a := by
  have : ((univ : Finset (Fin n)).filter (fun j => a ≤ j.val ∧ j.val < b)).map
      Fin.valEmbedding = Finset.Ico a b := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · rintro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico]

/-- The vertices of class `b` in the four-class layout of `Fin n`. -/
def classOf (n : ℕ) (b : Fin 4) : Finset (Fin n) := univ.filter (fun j => quarter n j = b)

/-- Every class of the four-class layout has at least `(n - 3)/4` vertices. -/
lemma card_classOf (n : ℕ) (b : Fin 4) : n ≤ 4 * (classOf n b).card + 3 := by
  have key : ∀ lo hi : ℕ, hi ≤ n → (∀ j : Fin n, quarter n j = b ↔ lo ≤ j.val ∧ j.val < hi) →
      (classOf n b).card = hi - lo := by
    intro lo hi hhi h
    rw [← card_filter_fin_interval n lo hi hhi]
    congr 1; ext j; simp [classOf, h j]
  fin_cases b
  · rw [key 0 (n / 2 / 2) (by omega) (fun j => by
      simp only [quarter]; split_ifs <;> simp <;> omega)]; omega
  · rw [key (n / 2 / 2) (n / 2) (by omega) (fun j => by
      simp only [quarter]; split_ifs <;> simp <;> omega)]; omega
  · rw [key (n / 2) (n / 2 + (n - n / 2) / 2) (by omega) (fun j => by
      simp only [quarter]; split_ifs <;> simp <;> omega)]; omega
  · rw [key (n / 2 + (n - n / 2) / 2) n le_rfl (fun j => by
      simp only [quarter]; split_ifs <;> simp <;> omega)]; omega

lemma quarter_lt_two_iff (n : ℕ) (j : Fin n) : (quarter n j).val < 2 ↔ j.val < n / 2 := by
  simp only [quarter]; split_ifs <;> simp <;> omega

lemma card_filter_mem_sym2_le {V : Type*} [Fintype V] [DecidableEq V] (e : Sym2 V) :
    (univ.filter (fun v => v ∈ e)).card ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    calc (univ.filter (fun v => v ∈ s(a, b))).card ≤ ({a, b} : Finset V).card := by
          apply card_le_card; intro v; simp
      _ ≤ 2 := card_le_two

/-- Handshake bound: the incidences of an edge set `D` number at most `2 |D|`. -/
lemma sum_card_incident_le {V : Type*} [Fintype V] [DecidableEq V] (D : Finset (Sym2 V))
    (B : Finset V) : ∑ v ∈ B, (D.filter (fun e => v ∈ e)).card ≤ 2 * D.card := by
  calc ∑ v ∈ B, (D.filter (fun e => v ∈ e)).card
      ≤ ∑ v, (D.filter (fun e => v ∈ e)).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ e ∈ D, (univ.filter (fun v => v ∈ e)).card := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]
    _ ≤ ∑ e ∈ D, 2 := sum_le_sum fun e _ => card_filter_mem_sym2_le e
    _ = 2 * D.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Closeness to a graph with the two structural features above implies extremality. -/
theorem extremal_of_isClose_generic {β : ℝ} {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : Fintype.card V = n)
    (X : SimpleGraph (Fin n)) [DecidableRel X.Adj]
    (hnon : ∀ i, ∃ b, ∀ j, quarter n j = b → ¬ X.Adj i j)
    (hcross : ∀ i j, (quarter n i).val < 2 → ¬ (quarter n j).val < 2 → X.Adj i j)
    (hnβ : 2 ≤ β * n) {α : ℝ} (hα1 : α ≤ β ^ 2 / 8) (hα2 : α ≤ β / 8)
    (hc : IsClose α G X) : IsExtremal β G := by
  obtain ⟨e, hD⟩ := hc
  unfold IsExtremal
  rw [hn] at hD ⊢
  have hcardV : (univ : Finset V).card = n := by rw [card_univ, hn]
  set X' := SimpleGraph.comap (⇑e) X
  set D := symmDiff G.edgeFinset X'.edgeFinset with hD_def
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ β * n := by linarith
  -- membership in `D`
  have memD_of_G : ∀ u w, G.Adj u w → ¬ X.Adj (e u) (e w) → s(u, w) ∈ D := by
    intro u w h1 h2
    rw [hD_def, mem_symmDiff]
    left; refine ⟨by simpa using h1, ?_⟩
    simpa [X'] using h2
  have memD_of_X : ∀ u w, X.Adj (e u) (e w) → ¬ G.Adj u w → s(u, w) ∈ D := by
    intro u w h1 h2
    rw [hD_def, mem_symmDiff]
    right; refine ⟨by simpa [X'] using h1, by simpa using h2⟩
  constructor
  · -- degree condition
    set B := univ.filter (fun v => ¬ (G.degree v : ℝ) ≤ (3 / 4 + β) * n) with hB
    have hbad : ∀ v ∈ B, β * n / 2 ≤ ((D.filter (fun f => v ∈ f)).card : ℝ) := by
      intro v hv
      simp only [hB, mem_filter, mem_univ, true_and, not_le] at hv
      obtain ⟨b, hb⟩ := hnon (e v)
      set K := univ.filter (fun w => quarter n (e w) = b)
      have hK : (K.card : ℕ) = (classOf n b).card := by
        apply card_bij (fun w _ => e w)
        · intro w hw; simpa [classOf, K] using hw
        · intro w₁ _ w₂ _ h; exact e.injective h
        · intro j hj; exact ⟨e.symm j, by simpa [K, classOf] using hj, by simp⟩
      have hcl := card_classOf n b
      -- neighbours of `v` inside `K` give edges of `D`
      have hsplit : G.degree v ≤ (Kᶜ).card + (D.filter (fun f => v ∈ f)).card := by
        rw [← G.card_neighborFinset_eq_degree]
        have : G.neighborFinset v ⊆ Kᶜ ∪ (G.neighborFinset v ∩ K) := by
          intro w hw; by_cases hwK : w ∈ K
          · exact mem_union_right _ (mem_inter.mpr ⟨hw, hwK⟩)
          · exact mem_union_left _ (mem_compl.mpr hwK)
        refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
        gcongr
        apply card_le_card_of_injOn (fun w => s(v, w))
        · intro w hw
          simp only [coe_inter, Set.mem_inter_iff, mem_coe, SimpleGraph.mem_neighborFinset]
            at hw
          simp only [coe_filter, Set.mem_setOf_eq]
          refine ⟨memD_of_G v w hw.1 (hb (e w) ?_), Sym2.mem_mk_left _ _⟩
          simpa [K] using hw.2
        · intro w₁ _ w₂ _ h
          rcases (by simpa using h : w₁ = w₂ ∨ v = w₂ ∧ w₁ = v) with h | ⟨h1, h2⟩
          · exact h
          · exact h2.trans h1
      have hKc : (Kᶜ).card + K.card = n := by
        rw [add_comm, card_add_card_compl, hn]
      have h1 : (G.degree v : ℝ) ≤ (Kᶜ).card + (D.filter (fun f => v ∈ f)).card := by
        exact_mod_cast hsplit
      have h2 : ((Kᶜ).card : ℝ) + K.card = n := by exact_mod_cast hKc
      have h3 : (n : ℝ) ≤ 4 * K.card + 3 := by rw [hK]; exact_mod_cast hcl
      nlinarith
    have hsum : β * n / 2 * B.card ≤ 2 * α * n ^ 2 := by
      have h1 : ∑ v ∈ B, β * n / 2 ≤ ∑ v ∈ B, ((D.filter (fun f => v ∈ f)).card : ℝ) :=
        sum_le_sum hbad
      have h2 : (∑ v ∈ B, ((D.filter (fun f => v ∈ f)).card : ℝ)) ≤ 2 * D.card := by
        exact_mod_cast sum_card_incident_le D B
      rw [sum_const, nsmul_eq_mul] at h1
      nlinarith
    have hBcard : (B.card : ℝ) ≤ β * n / 2 := by
      by_contra hcon
      push_neg at hcon
      have hβn : 0 < β * n := by linarith
      have : β * n / 2 * (β * n / 2) < β * n / 2 * B.card :=
        mul_lt_mul_of_pos_left hcon (by linarith)
      nlinarith
    have hcompl : (univ.filter (fun v => (G.degree v : ℝ) ≤ (3 / 4 + β) * n)).card + B.card
        = n := by
      rw [hB, card_filter_add_card_filter_not, hcardV]
    have : ((univ.filter (fun v => (G.degree v : ℝ) ≤ (3 / 4 + β) * n)).card : ℝ) + B.card
        = n := by exact_mod_cast hcompl
    nlinarith
  · -- the cut between the two halves
    set S := univ.filter (fun v => (e v).val < n / 2) with hS
    refine ⟨S, ?_⟩
    have hScard : S.card = n / 2 := by
      have : S.card = ((univ : Finset (Fin n)).filter (fun j => 0 ≤ j.val ∧ j.val < n / 2)).card
          := by
        apply card_bij (fun w _ => e w)
        · intro w hw; simpa [S] using hw
        · intro w₁ _ w₂ _ h; exact e.injective h
        · intro j hj; exact ⟨e.symm j, by simpa [S] using hj, by simp⟩
      rw [this, card_filter_fin_interval n 0 (n / 2) (by omega)]; simp
    have hScompl : (Sᶜ).card = n - n / 2 := by
      have := card_add_card_compl S
      rw [hScard, hn] at this; omega
    -- every pair across the cut is an edge of `G` or an element of `D`
    have hpairs : (S ×ˢ Sᶜ).card ≤ cutSize G S + D.card := by
      have hsub : (S ×ˢ Sᶜ).image (fun p => s(p.1, p.2)) ⊆
          G.edgeFinset.filter (fun f => ∃ u v, f = s(u, v) ∧ u ∈ S ∧ v ∉ S) ∪ D := by
        intro f hf
        simp only [mem_image, mem_product, mem_compl] at hf
        obtain ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ := hf
        by_cases hG : G.Adj u w
        · exact mem_union_left _ (mem_filter.mpr ⟨by simpa using hG, u, w, rfl, hu, hw⟩)
        · refine mem_union_right _ (memD_of_X u w ?_ hG)
          apply hcross
          · rw [quarter_lt_two_iff]; simpa [S] using hu
          · rw [quarter_lt_two_iff]; simpa [S] using hw
      have hinj : Set.InjOn (fun p : V × V => s(p.1, p.2)) (S ×ˢ Sᶜ : Finset (V × V)) := by
        intro p hp q hq h
        simp only [coe_product, Set.mem_prod, mem_coe, coe_compl, Set.mem_compl_iff] at hp hq
        simp only [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ hp.1) hq.2
      rw [← card_image_of_injOn hinj]
      exact (card_le_card hsub).trans (card_union_le _ _)
    rw [card_product, hScard, hScompl] at hpairs
    have hprod : (n : ℝ) ^ 2 - 1 ≤ 4 * ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) := by
      have : n ^ 2 ≤ 4 * (n / 2) * (n - n / 2) + 1 := by
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · have h1 : 2 * k / 2 = k := by omega
          have h2 : 2 * k - k = k := by omega
          rw [h1, h2]; ring_nf; omega
        · have h1 : (2 * k + 1) / 2 = k := by omega
          have h2 : 2 * k + 1 - k = k + 1 := by omega
          rw [h1, h2]; ring_nf; omega
      have : ((n ^ 2 : ℕ) : ℝ) ≤ ((4 * (n / 2) * (n - n / 2) + 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this; linarith
    have hpairsR : ((n / 2 : ℕ) : ℝ) * ((n - n / 2 : ℕ) : ℝ) ≤ cutSize G S + D.card := by
      exact_mod_cast hpairs
    have hnpos : (1 : ℝ) ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hnβ; simp at hnβ; linarith
      · exact_mod_cast h0
    have hn2 : (2 : ℝ) ≤ β * n ^ 2 := by nlinarith
    have hαn : α * n ^ 2 ≤ β / 8 * n ^ 2 := mul_le_mul_of_nonneg_right hα2 (sq_nonneg _)
    nlinarith

/-- Closeness to an extremal graph implies extremality. -/
theorem extremal_of_isCloseToExtremal {β : ℝ} (hβ : 0 < β) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], n₀ ≤ Fintype.card V → ∀ α : ℝ, α ≤ β ^ 2 / 8 → α ≤ β / 8 →
        IsCloseToExtremal α G → IsExtremal β G := by
  refine ⟨⌈2 / β⌉₊, fun V _ _ G _ hn α hα1 hα2 hc => ?_⟩
  have hnβ : 2 ≤ β * Fintype.card V := by
    have : 2 / β ≤ Fintype.card V := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [div_le_iff₀ hβ] at this; linarith
  have gen : ∀ (P : Fin 4 → Fin 4 → Bool) (hP : ∀ a b, P a b = P b a),
      (∀ a, ∃ b, P a b = false) → (∀ a b : Fin 4, a.val < 2 → ¬ b.val < 2 → P a b = true) →
      ∀ [DecidableRel (patternGraph (Fintype.card V) P hP).Adj],
      IsClose α G (patternGraph (Fintype.card V) P hP) → IsExtremal β G := by
    intro P hP hnon hcross _ hc
    refine extremal_of_isClose_generic G rfl _ (fun i => ?_) (fun i j hi hj => ?_) hnβ hα1 hα2
      hc
    · obtain ⟨b, hb⟩ := hnon (quarter _ i)
      exact ⟨b, fun j hj h => by simp [patternGraph, hj, hb] at h⟩
    · refine ⟨fun h => ?_, hcross _ _ hi hj⟩
      subst h; exact hj hi
  rcases hc with hc | hc | hc
  · exact gen patT2T2 _ (by decide) (by decide) hc
  · exact gen patT2bT2 _ (by decide) (by decide) hc
  · exact gen patT2bT2b _ (by decide) (by decide) hc

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Certificates of closeness to the extremal graphs

A map `f : V → Fin 4` together with a symmetric pattern `P` on the four classes describes a
graph on `V`.  If `G` differs from it in few adjacencies (counted vertex by vertex) and the four
classes have about `n/4` vertices each, then `G` is close (in the sense of `IsClose`) to the
pattern graph on `Fin n` with the standard four-class layout.
-/

namespace NashWilliams18

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbourhood of `x` prescribed by the pattern `P` and the class map `f`. -/
def patNb (P : Fin 4 → Fin 4 → Bool) (f : V → Fin 4) (x : V) : Finset V :=
  univ.filter (fun y => y ≠ x ∧ P (f x) (f y) = true)

/-- The number of adjacencies (counted from both ends) in which `G` differs from the pattern. -/
def patCost (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin 4 → Fin 4 → Bool) (f : V → Fin 4) :
    ℕ :=
  ∑ x, (symmDiff (univ.filter (G.Adj x)) (patNb P f x)).card

/-- The size of the class `i`. -/
def fib (f : V → Fin 4) (i : Fin 4) : ℕ := (univ.filter (fun x => f x = i)).card

/-- Total imbalance with respect to the standard layout. -/
def imbal (f : V → Fin 4) : ℕ :=
  ∑ i, Int.natAbs ((fib f i : ℤ) - (classOf (Fintype.card V) i).card)

omit [DecidableEq V] in
lemma sum_fib (f : V → Fin 4) : ∑ i, fib f i = Fintype.card V := by
  unfold fib
  rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) (fun x _ => by simp)]

lemma sum_classOf (n : ℕ) : ∑ i, (classOf n i).card = n := by
  have := sum_fib (quarter n)
  simpa [fib, classOf] using this

/-- Moving a single vertex changes the cost by at most `2n`. -/
lemma patCost_update_le (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin 4 → Fin 4 → Bool)
    (f : V → Fin 4) (v : V) (j : Fin 4) :
    patCost G P (Function.update f v j) ≤ patCost G P f + 2 * Fintype.card V := by
  unfold patCost
  rw [← sum_erase_add _ _ (mem_univ v), ← sum_erase_add _ _ (mem_univ v)]
  have h1 : ∀ x ∈ univ.erase v,
      (symmDiff (univ.filter (G.Adj x)) (patNb P (Function.update f v j) x)).card ≤
        (symmDiff (univ.filter (G.Adj x)) (patNb P f x)).card + 1 := by
    intro x hx
    have hxv : x ≠ v := ne_of_mem_erase hx
    have hsub : symmDiff (patNb P f x) (patNb P (Function.update f v j) x) ⊆ {v} := by
      intro y hy
      rw [mem_singleton]
      by_contra hyv
      rw [mem_symmDiff] at hy
      simp only [patNb, mem_filter, mem_univ, true_and, Function.update_of_ne hxv,
        Function.update_of_ne hyv] at hy
      tauto
    have := card_symmDiff_triangle (univ.filter (G.Adj x)) (patNb P f x)
      (patNb P (Function.update f v j) x)
    have := (card_le_card hsub).trans (card_singleton v).le
    omega
  have h2 := sum_le_sum h1
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ v), card_univ] at h2
  have h3 : (symmDiff (univ.filter (G.Adj v)) (patNb P (Function.update f v j) v)).card ≤
      Fintype.card V := card_le_univ _
  simp only [smul_eq_mul, mul_one] at h2
  omega

lemma fib_update_of_ne (f : V → Fin 4) (v : V) (j k : Fin 4) (hk1 : k ≠ f v) (hk2 : k ≠ j) :
    fib (Function.update f v j) k = fib f k := by
  unfold fib; congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  by_cases hx : x = v
  · subst hx; simp [Function.update_self]; exact ⟨fun h => absurd h.symm hk2,
      fun h => absurd h.symm hk1⟩
  · rw [Function.update_of_ne hx]

lemma fib_update_old (f : V → Fin 4) (v : V) (j : Fin 4) (hj : j ≠ f v) :
    fib (Function.update f v j) (f v) + 1 = fib f (f v) := by
  unfold fib
  have : univ.filter (fun x => f x = f v) =
      insert v (univ.filter (fun x => Function.update f v j x = f v)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hx : x = v
    · subst hx; simp
    · rw [Function.update_of_ne hx]; simp [hx]
  rw [this, card_insert_of_notMem (by simp [Function.update_self, hj])]

lemma fib_update_new (f : V → Fin 4) (v : V) (j : Fin 4) (hj : j ≠ f v) :
    fib (Function.update f v j) j = fib f j + 1 := by
  unfold fib
  have : univ.filter (fun x => Function.update f v j x = j) =
      insert v (univ.filter (fun x => f x = j)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hx : x = v
    · subst hx; simp
    · rw [Function.update_of_ne hx]; simp [hx]
  rw [this, card_insert_of_notMem (by simp [Ne.symm hj])]

/-- **Rebalancing.**  One can reach the exact class sizes of the standard layout at a cost of
at most `n` per unit of imbalance. -/
lemma rebalance (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin 4 → Fin 4 → Bool) :
    ∀ k : ℕ, ∀ f : V → Fin 4, imbal f = k →
      ∃ g : V → Fin 4, (∀ i, fib g i = (classOf (Fintype.card V) i).card) ∧
        patCost G P g ≤ patCost G P f + Fintype.card V * k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f hf
    set q : Fin 4 → ℕ := fun i => (classOf (Fintype.card V) i).card with hq
    by_cases hall : ∀ i, fib f i = q i
    · exact ⟨f, hall, by omega⟩
    push_neg at hall
    have hsum : ∑ i, fib f i = ∑ i, q i := by rw [sum_fib, hq, sum_classOf]
    -- an overfull class and an underfull class
    have hover : ∃ i, q i < fib f i := by
      by_contra h
      push_neg at h
      obtain ⟨i0, hi0⟩ := hall
      have hlt : fib f i0 < q i0 := lt_of_le_of_ne (h i0) hi0
      have := sum_lt_sum (fun i _ => h i) ⟨i0, mem_univ _, hlt⟩
      omega
    have hunder : ∃ j, fib f j < q j := by
      by_contra h
      push_neg at h
      obtain ⟨i0, hi0⟩ := hall
      have hlt : q i0 < fib f i0 := lt_of_le_of_ne (h i0) (Ne.symm hi0)
      have := sum_lt_sum (fun i _ => h i) ⟨i0, mem_univ _, hlt⟩
      omega
    obtain ⟨i, hi⟩ := hover
    obtain ⟨j, hj⟩ := hunder
    have hij : j ≠ i := by rintro rfl; omega
    have hne : (univ.filter (fun x => f x = i)).Nonempty := by
      rw [← card_pos]; unfold fib at hi; omega
    obtain ⟨v, hv⟩ := hne
    have hfv : f v = i := (mem_filter.mp hv).2
    have hjv : j ≠ f v := hfv ▸ hij
    have hold := fib_update_old f v j hjv
    have hnew := fib_update_new f v j hjv
    rw [hfv] at hold
    set f' := Function.update f v j with hf'
    have hother : ∀ k, k ≠ i → k ≠ j → fib f' k = fib f k := fun k hk1 hk2 =>
      fib_update_of_ne f v j k (hfv ▸ hk1) hk2
    -- the imbalance drops by two
    have himb : imbal f' + 2 = imbal f := by
      unfold imbal
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i),
        ← sum_erase_add _ _ (mem_erase.mpr ⟨hij, mem_univ j⟩),
        ← sum_erase_add _ _ (mem_erase.mpr ⟨hij, mem_univ j⟩)]
      have hrest : ∑ x ∈ (univ.erase i).erase j,
          Int.natAbs ((fib f' x : ℤ) - (classOf (Fintype.card V) x).card) =
          ∑ x ∈ (univ.erase i).erase j,
          Int.natAbs ((fib f x : ℤ) - (classOf (Fintype.card V) x).card) := by
        refine sum_congr rfl fun x hx => ?_
        rw [hother x (ne_of_mem_erase (mem_of_mem_erase hx)) (ne_of_mem_erase hx)]
      rw [hrest]
      have h1 : Int.natAbs ((fib f' i : ℤ) - (classOf (Fintype.card V) i).card) + 1 =
          Int.natAbs ((fib f i : ℤ) - (classOf (Fintype.card V) i).card) := by
        have : q i < fib f i := hi
        simp only [hq] at this
        omega
      have h2 : Int.natAbs ((fib f' j : ℤ) - (classOf (Fintype.card V) j).card) + 1 =
          Int.natAbs ((fib f j : ℤ) - (classOf (Fintype.card V) j).card) := by
        have : fib f j < q j := hj
        simp only [hq] at this
        omega
      omega
    obtain ⟨g, hg, hcost⟩ := ih (imbal f') (by omega) f' rfl
    refine ⟨g, hg, ?_⟩
    have := patCost_update_le G P f v j
    rw [← hf'] at this
    have hk : k = imbal f' + 2 := by omega
    rw [hk, Nat.mul_add]
    omega

/-- With exact class sizes, the edit distance to the pattern graph is at most the cost. -/
lemma isClose_of_exact (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin 4 → Fin 4 → Bool)
    (hP : ∀ a b, P a b = P b a) (g : V → Fin 4)
    (hg : ∀ i, fib g i = (classOf (Fintype.card V) i).card) :
    ∃ e : V ≃ Fin (Fintype.card V), (symmDiff G.edgeFinset
      (SimpleGraph.comap (⇑e) (patternGraph (Fintype.card V) P hP)).edgeFinset).card ≤
        patCost G P g := by
  set n := Fintype.card V
  have hcard : ∀ i, Fintype.card {x // g x = i} = Fintype.card {j : Fin n // quarter n j = i} := by
    intro i
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hg i
  let ei : ∀ i, {x // g x = i} ≃ {j : Fin n // quarter n j = i} :=
    fun i => Fintype.equivOfCardEq (hcard i)
  let e : V ≃ Fin n := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight ei).trans (Equiv.sigmaFiberEquiv (quarter n)))
  have he : ∀ x, quarter n (e x) = g x := fun x => (ei (g x) ⟨x, rfl⟩).2
  refine ⟨e, ?_⟩
  -- the symmetric difference is covered by the image of the disagreeing ordered pairs
  have hsub : symmDiff G.edgeFinset
      (SimpleGraph.comap (⇑e) (patternGraph n P hP)).edgeFinset ⊆
      (univ.sigma (fun x => symmDiff (univ.filter (G.Adj x)) (patNb P g x))).image
        (fun p => s(p.1, p.2)) := by
    intro z hz
    induction z using Sym2.ind with
    | _ x y =>
      rw [mem_image]
      refine ⟨⟨x, y⟩, ?_, rfl⟩
      rw [mem_sigma]
      refine ⟨mem_univ _, ?_⟩
      rw [mem_symmDiff] at hz ⊢
      have hpat : s(x, y) ∈
          (SimpleGraph.comap (⇑e) (patternGraph n P hP)).edgeFinset ↔
          x ≠ y ∧ P (g x) (g y) = true := by
        rw [SimpleGraph.mem_edgeFinset]
        change (e x ≠ e y ∧ P (quarter n (e x)) (quarter n (e y)) = true) ↔ _
        rw [he x, he y, e.injective.ne_iff]
      rw [SimpleGraph.mem_edgeFinset, hpat] at hz
      simp only [patNb, mem_filter, mem_univ, true_and]
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, fun h => h2 ⟨fun hxy => h.1 hxy.symm, h.2⟩⟩
      · right
        refine ⟨⟨fun hxy => h1.1 hxy.symm, h1.2⟩, h2⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_sigma]
  rfl

/-- **Certificate of closeness.** -/
theorem isClose_of_cert (G : SimpleGraph V) [DecidableRel G.Adj] (P : Fin 4 → Fin 4 → Bool)
    (hP : ∀ a b, P a b = P b a) (f : V → Fin 4) {θ : ℝ}
    (hcost : (patCost G P f : ℝ) ≤ θ * (Fintype.card V : ℝ) ^ 2)
    (hfib : ∀ i, |(fib f i : ℝ) - Fintype.card V / 4| ≤ θ * Fintype.card V)
    (hn : 9 ≤ θ * Fintype.card V) :
    IsClose (6 * θ) G (patternGraph (Fintype.card V) P hP) := by
  set n := Fintype.card V
  obtain ⟨g, hg, hgc⟩ := rebalance G P (imbal f) f rfl
  obtain ⟨e, he⟩ := isClose_of_exact G P hP g hg
  refine ⟨e, ?_⟩
  -- bound on the imbalance
  have hq : ∀ i, |((classOf n i).card : ℝ) - n / 4| ≤ 9 / 4 := by
    intro i
    have hlow : ∀ k, (n : ℝ) ≤ 4 * (classOf n k).card + 3 := fun k => by
      exact_mod_cast card_classOf n k
    have hs : ∑ k, ((classOf n k).card : ℝ) = n := by exact_mod_cast sum_classOf n
    rw [Fin.sum_univ_four] at hs
    rw [abs_le]
    fin_cases i <;> simp <;> constructor <;>
      linarith [hlow 0, hlow 1, hlow 2, hlow 3]
  have himb : (imbal f : ℝ) ≤ 4 * θ * n + 9 := by
    unfold imbal
    push_cast
    have : ∀ i, (((fib f i : ℤ) - (classOf n i).card).natAbs : ℝ) ≤ θ * n + 9 / 4 := by
      intro i
      have h1 : (((fib f i : ℤ) - (classOf n i).card).natAbs : ℝ) =
          |(fib f i : ℝ) - (classOf n i).card| := by
        rw [Nat.cast_natAbs]; push_cast; rfl
      rw [h1]
      have := hfib i
      have := hq i
      calc |(fib f i : ℝ) - (classOf n i).card|
          ≤ |(fib f i : ℝ) - n / 4| + |((classOf n i).card : ℝ) - n / 4| := by
            rw [abs_sub_comm ((classOf n i).card : ℝ)]
            exact abs_sub_le _ _ _
        _ ≤ _ := by linarith
    calc ∑ i, (((fib f i : ℤ) - (classOf n i).card).natAbs : ℝ)
        ≤ ∑ _i : Fin 4, (θ * n + 9 / 4) := sum_le_sum fun i _ => this i
      _ = 4 * θ * n + 9 := by simp; ring
  have h1 : ((symmDiff G.edgeFinset (SimpleGraph.comap (⇑e)
      (patternGraph n P hP)).edgeFinset).card : ℝ) ≤ patCost G P g := by exact_mod_cast he
  have h2 : (patCost G P g : ℝ) ≤ patCost G P f + n * imbal f := by exact_mod_cast hgc
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h3 : (n : ℝ) * imbal f ≤ n * (4 * θ * n + 9) := mul_le_mul_of_nonneg_left himb hn0
  have h4 : (n : ℝ) * 9 ≤ n * (θ * n) := mul_le_mul_of_nonneg_left hn hn0
  nlinarith

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Gluing two structured halves

`V` is split into `N` and its complement; `N` carries a structure `(N₁, b₁)` (complete
bipartite if `b₁`, two cliques otherwise) and a subset `D` of the complement carries a structure
`(B₁, b₂)`.  The four classes `N₁, N ∖ N₁, B₁, rest` together with the pattern `Pat b₁ b₂`
(the two halves completely joined) give a certificate whose cost is controlled by the local
deviations.
-/

namespace NashWilliams18

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The pattern: classes `0, 1` carry the structure `b₁`, classes `2, 3` the structure `b₂`,
and the two halves are completely joined. -/
def Pat (b₁ b₂ : Bool) (i j : Fin 4) : Bool :=
  if (i.val < 2) ≠ (j.val < 2) then true
  else if i.val < 2 then (if i = j then !b₁ else b₁) else (if i = j then !b₂ else b₂)

lemma Pat_symm (b₁ b₂ : Bool) (i j : Fin 4) : Pat b₁ b₂ i j = Pat b₁ b₂ j i := by
  revert i j; cases b₁ <;> cases b₂ <;> decide

lemma Pat_tt : Pat true true = patT2T2 := by funext i j; revert i j; decide
lemma Pat_ft : Pat false true = patT2bT2 := by funext i j; revert i j; decide
lemma Pat_ff : Pat false false = patT2bT2b := by funext i j; revert i j; decide

/-- Exchange of the two halves. -/
def swapHalves (i : Fin 4) : Fin 4 := ⟨(i.val + 2) % 4, Nat.mod_lt _ (by norm_num)⟩

lemma Pat_tf (i j : Fin 4) : Pat true false i j = patT2bT2 (swapHalves i) (swapHalves j) := by
  revert i j; decide

/-- The class map. -/
def glueMap (N N₁ B₁ : Finset V) (x : V) : Fin 4 :=
  if x ∈ N then (if x ∈ N₁ then 0 else 1) else (if x ∈ B₁ then 2 else 3)

section
variable (N N₁ D B₁ : Finset V) (b₁ b₂ : Bool)
omit [Fintype V]

lemma pat_NN {x z : V} (hx : x ∈ N) (hz : z ∈ N) :
    Pat b₁ b₂ (glueMap N N₁ B₁ x) (glueMap N N₁ B₁ z) = true ↔ z ∈ tgt N N₁ b₁ x := by
  simp only [glueMap, hx, hz, if_true, tgt]
  by_cases h1 : x ∈ N₁ <;> by_cases h2 : z ∈ N₁ <;> cases b₁ <;>
    simp [h1, h2, hz, Pat]

lemma pat_NB {x z : V} (hx : x ∈ N) (hz : z ∉ N) :
    Pat b₁ b₂ (glueMap N N₁ B₁ x) (glueMap N N₁ B₁ z) = true := by
  simp only [glueMap, hx, hz, if_true, if_false]
  by_cases h1 : x ∈ N₁ <;> by_cases h2 : z ∈ B₁ <;> simp [h1, h2, Pat]

lemma pat_BN {x z : V} (hx : x ∉ N) (hz : z ∈ N) :
    Pat b₁ b₂ (glueMap N N₁ B₁ x) (glueMap N N₁ B₁ z) = true := by
  rw [Pat_symm]; exact pat_NB N N₁ B₁ b₁ b₂ hz hx

lemma pat_DD {x z : V} (hx : x ∉ N) (hz : z ∉ N) (hzD : z ∈ D) :
    Pat b₁ b₂ (glueMap N N₁ B₁ x) (glueMap N N₁ B₁ z) = true ↔ z ∈ tgt D B₁ b₂ x := by
  simp only [glueMap, hx, hz, if_false, tgt]
  by_cases h1 : x ∈ B₁ <;> by_cases h2 : z ∈ B₁ <;> cases b₂ <;>
    simp [h1, h2, hzD, Pat]

end

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Local cost at a vertex of `N`. -/
lemma cost_N (N N₁ B₁ : Finset V) (b₁ b₂ : Bool) {x : V} (hx : x ∈ N) :
    (symmDiff (univ.filter (G.Adj x)) (patNb (Pat b₁ b₂) (glueMap N N₁ B₁) x)).card ≤
      (symmDiff (nbIn G N x) (tgt N N₁ b₁ x)).card + 1 +
        ((univ \ N) \ univ.filter (G.Adj x)).card := by
  have hsub : symmDiff (univ.filter (G.Adj x)) (patNb (Pat b₁ b₂) (glueMap N N₁ B₁) x) ⊆
      (symmDiff (nbIn G N x) (tgt N N₁ b₁ x) ∪ {x}) ∪ ((univ \ N) \ univ.filter (G.Adj x)) := by
    intro z hz
    by_cases hzx : z = x
    · subst hzx; simp
    by_cases hzN : z ∈ N
    · refine mem_union_left _ (mem_union_left _ ?_)
      have hp := pat_NN N N₁ B₁ b₁ b₂ hx hzN
      simp only [mem_symmDiff, mem_filter, mem_univ, true_and, patNb, ne_eq, hzx,
        not_false_eq_true, hp, nbIn, hzN] at hz ⊢
      exact hz
    · refine mem_union_right _ ?_
      have hp := pat_NB N N₁ B₁ b₁ b₂ hx hzN
      simp only [mem_symmDiff, mem_filter, mem_univ, true_and, patNb, ne_eq, hzx,
        not_false_eq_true, hp, mem_sdiff, hzN] at hz ⊢
      tauto
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have := card_union_le (symmDiff (nbIn G N x) (tgt N N₁ b₁ x)) {x}
  rw [card_singleton] at this
  omega

/-- Local cost at a vertex of `D`. -/
lemma cost_D (N N₁ D B₁ : Finset V) (b₁ b₂ : Bool) (hD : Disjoint D N)
    {x : V} (hx : x ∈ D) :
    (symmDiff (univ.filter (G.Adj x)) (patNb (Pat b₁ b₂) (glueMap N N₁ B₁) x)).card ≤
      (N \ univ.filter (G.Adj x)).card + (symmDiff (nbIn G D x) (tgt D B₁ b₂ x)).card + 1 +
        ((univ \ N) \ D).card := by
  have hxN : x ∉ N := disjoint_left.mp hD hx
  have hsub : symmDiff (univ.filter (G.Adj x)) (patNb (Pat b₁ b₂) (glueMap N N₁ B₁) x) ⊆
      ((N \ univ.filter (G.Adj x) ∪ symmDiff (nbIn G D x) (tgt D B₁ b₂ x)) ∪ {x}) ∪
        ((univ \ N) \ D) := by
    intro z hz
    by_cases hzx : z = x
    · subst hzx; simp
    by_cases hzN : z ∈ N
    · refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
      have hp := pat_BN N N₁ B₁ b₁ b₂ hxN hzN
      simp only [mem_symmDiff, mem_filter, mem_univ, true_and, patNb, ne_eq, hzx,
        not_false_eq_true, hp, mem_sdiff, hzN] at hz ⊢
      tauto
    by_cases hzD : z ∈ D
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
      have hp := pat_DD N N₁ D B₁ b₁ b₂ hxN hzN hzD
      simp only [mem_symmDiff, mem_filter, mem_univ, true_and, patNb, ne_eq, hzx,
        not_false_eq_true, hp, nbIn, hzD] at hz ⊢
      exact hz
    · exact mem_union_right _ (by simp [hzN, hzD])
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le (N \ univ.filter (G.Adj x) ∪ symmDiff (nbIn G D x) (tgt D B₁ b₂ x)) {x}
  have h2 := card_union_le (N \ univ.filter (G.Adj x)) (symmDiff (nbIn G D x) (tgt D B₁ b₂ x))
  rw [card_singleton] at h1
  omega

/-- **Gluing.** -/
theorem glue_cost (N N₁ D B₁ E₁ E₂ : Finset V) (b₁ b₂ : Bool)
    (hD : Disjoint D N) {e e' k : ℝ} (he : 0 ≤ e) (he' : 0 ≤ e') (hk : 0 ≤ k)
    (hdev₁ : ∀ x ∈ N, x ∉ E₁ → ((symmDiff (nbIn G N x) (tgt N N₁ b₁ x)).card : ℝ) ≤ e)
    (hdev₂ : ∀ x ∈ D, x ∉ E₂ → ((symmDiff (nbIn G D x) (tgt D B₁ b₂ x)).card : ℝ) ≤ e')
    (hcr₁ : ∀ x ∈ N, x ∉ E₁ → (((univ \ N) \ univ.filter (G.Adj x)).card : ℝ) ≤ k)
    (hcr₂ : ∀ x ∈ D, x ∉ E₂ → ((N \ univ.filter (G.Adj x)).card : ℝ) ≤ k) :
    (patCost G (Pat b₁ b₂) (glueMap N N₁ B₁) : ℝ) ≤
      N.card * (e + 1 + k) + E₁.card * Fintype.card V +
        D.card * (k + e' + 1 + ((univ \ N) \ D).card) +
        (E₂.card + ((univ \ N) \ D).card) * Fintype.card V := by
  set c : V → ℝ := fun x =>
    ((symmDiff (univ.filter (G.Adj x)) (patNb (Pat b₁ b₂) (glueMap N N₁ B₁) x)).card : ℝ)
  have hc_le : ∀ x, c x ≤ Fintype.card V := fun x => by
    simp only [c]; exact_mod_cast card_le_univ _
  have hc0 : ∀ x, 0 ≤ c x := fun x => by positivity
  have hcost : (patCost G (Pat b₁ b₂) (glueMap N N₁ B₁) : ℝ) = ∑ x, c x := by
    simp [patCost, c]
  rw [hcost]
  set R := (univ \ N) \ D
  have hpart : (univ : Finset V) = N ∪ D ∪ R := by
    ext x; simp only [mem_univ, mem_union, true_iff, R, mem_sdiff]; tauto
  have hdisj1 : Disjoint (N ∪ D) R := by
    rw [disjoint_left]; intro x hx hR
    simp only [R, mem_sdiff, mem_union] at hx hR; tauto
  rw [hpart, sum_union hdisj1, sum_union (disjoint_comm.mp hD)]
  -- the part `N`
  have hN : ∑ x ∈ N, c x ≤ N.card * (e + 1 + k) + E₁.card * Fintype.card V := by
    rw [← sum_filter_add_sum_filter_not N (fun x => x ∈ E₁)]
    have h1 : ∑ x ∈ N.filter (fun x => x ∈ E₁), c x ≤ E₁.card * Fintype.card V := by
      calc _ ≤ ∑ x ∈ N.filter (fun x => x ∈ E₁), (Fintype.card V : ℝ) :=
            sum_le_sum fun x _ => hc_le x
        _ = (N.filter (fun x => x ∈ E₁)).card * (Fintype.card V : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            gcongr
            intro x hx; exact (mem_filter.mp hx).2
    have h2 : ∑ x ∈ N.filter (fun x => x ∉ E₁), c x ≤ N.card * (e + 1 + k) := by
      calc _ ≤ ∑ x ∈ N.filter (fun x => x ∉ E₁), (e + 1 + k) := by
            refine sum_le_sum fun x hx => ?_
            obtain ⟨hxN, hxE⟩ := mem_filter.mp hx
            have := cost_N G N N₁ B₁ b₁ b₂ hxN
            have h' : c x ≤ ((symmDiff (nbIn G N x) (tgt N N₁ b₁ x)).card : ℝ) + 1 +
                (((univ \ N) \ univ.filter (G.Adj x)).card : ℝ) := by
              simp only [c]; exact_mod_cast this
            linarith [hdev₁ x hxN hxE, hcr₁ x hxN hxE]
        _ = (N.filter (fun x => x ∉ E₁)).card * (e + 1 + k) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ N.card * (e + 1 + k) := by
            have hek : 0 ≤ e + 1 + k := by linarith
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hek
    linarith
  -- the part `D`
  have hDp : ∑ x ∈ D, c x ≤ D.card * (k + e' + 1 + R.card) + E₂.card * Fintype.card V := by
    rw [← sum_filter_add_sum_filter_not D (fun x => x ∈ E₂)]
    have h1 : ∑ x ∈ D.filter (fun x => x ∈ E₂), c x ≤ E₂.card * Fintype.card V := by
      calc _ ≤ ∑ x ∈ D.filter (fun x => x ∈ E₂), (Fintype.card V : ℝ) :=
            sum_le_sum fun x _ => hc_le x
        _ = (D.filter (fun x => x ∈ E₂)).card * (Fintype.card V : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            gcongr
            intro x hx; exact (mem_filter.mp hx).2
    have h2 : ∑ x ∈ D.filter (fun x => x ∉ E₂), c x ≤ D.card * (k + e' + 1 + R.card) := by
      calc _ ≤ ∑ x ∈ D.filter (fun x => x ∉ E₂), (k + e' + 1 + (R.card : ℝ)) := by
            refine sum_le_sum fun x hx => ?_
            obtain ⟨hxD, hxE⟩ := mem_filter.mp hx
            have := cost_D G N N₁ D B₁ b₁ b₂ hD hxD
            have h' : c x ≤ ((N \ univ.filter (G.Adj x)).card : ℝ) +
                ((symmDiff (nbIn G D x) (tgt D B₁ b₂ x)).card : ℝ) + 1 + (R.card : ℝ) := by
              simp only [c]; exact_mod_cast this
            linarith [hdev₂ x hxD hxE, hcr₂ x hxD hxE]
        _ = (D.filter (fun x => x ∉ E₂)).card * (k + e' + 1 + (R.card : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ D.card * (k + e' + 1 + R.card) := by
            have hek : 0 ≤ k + e' + 1 + (R.card : ℝ) := by
              have : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
              linarith
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hek
    linarith
  -- the rest
  have hR : ∑ x ∈ R, c x ≤ R.card * Fintype.card V := by
    calc _ ≤ ∑ x ∈ R, (Fintype.card V : ℝ) := sum_le_sum fun x _ => hc_le x
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  linarith

lemma fib_glueMap (N N₁ B₁ : Finset V) (hN₁ : N₁ ⊆ N) (hB₁ : Disjoint B₁ N) :
    fib (glueMap N N₁ B₁) 0 = N₁.card ∧ fib (glueMap N N₁ B₁) 1 = (N \ N₁).card ∧
      fib (glueMap N N₁ B₁) 2 = B₁.card ∧ fib (glueMap N N₁ B₁) 3 = ((univ \ N) \ B₁).card := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold fib <;> apply congrArg Finset.card
  all_goals
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    by_cases hx : x ∈ N <;> by_cases h1 : x ∈ N₁ <;> by_cases h2 : x ∈ B₁ <;>
    simp [glueMap, hx, h1, h2] <;>
    first | exact False.elim (hx (hN₁ h1)) | exact False.elim (disjoint_left.mp hB₁ h2 hx)

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# The two phases of the proof of the configuration count

* Phase 1 (common neighbourhood `N` of `v₁, v₂`, walks of length five from `u₁` to `u₂`):
  if there are few such walks then `|N| ≈ n/2`, `N` is structured, and `u₂` has at most about
  `|N|/2` neighbours in `N`.
* Phase 2 uses the stability lemma on a large part of the complement of `N`.
-/

namespace NashWilliams18

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma nbIn_univ (y : V) : nbIn G univ y = G.neighborFinset y := by
  ext z; simp [nbIn, SimpleGraph.mem_neighborFinset]

/-- Every vertex is adjacent to all but `n/4` vertices of any set. -/
lemma card_nbIn_ge (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) (S : Finset V) (y : V) :
    (S.card : ℝ) - Fintype.card V / 4 ≤ (nbIn G S y).card := by
  have h1 := card_filter_add_card_filter_not (s := S) (G.Adj y)
  have h2 : (S.filter (fun z => ¬ G.Adj y z)).card ≤ Fintype.card V - G.degree y := by
    have hsub : S.filter (fun z => ¬ G.Adj y z) ⊆ univ \ G.neighborFinset y := by
      intro z hz
      simp only [mem_filter] at hz
      simp [SimpleGraph.mem_neighborFinset, hz.2]
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset (subset_univ _), card_univ, SimpleGraph.card_neighborFinset_eq_degree]
  have h3 : G.minDegree ≤ G.degree y := G.minDegree_le_degree y
  have h4 : G.degree y ≤ Fintype.card V := (G.degree_lt_card_verts y).le
  have h5 : ((S.filter (fun z => ¬ G.Adj y z)).card : ℝ) ≤ Fintype.card V - G.degree y := by
    rw [← Nat.cast_sub h4]; exact_mod_cast h2
  have h6 : (3 : ℝ) * Fintype.card V ≤ 4 * G.minDegree := by exact_mod_cast hδ
  have h7 : (G.minDegree : ℝ) ≤ G.degree y := by exact_mod_cast h3
  have h8 : ((nbIn G S y).card : ℝ) + (S.filter (fun z => ¬ G.Adj y z)).card = S.card := by
    exact_mod_cast h1
  linarith

omit [DecidableEq V] in
lemma comNb_eq (v₁ v₂ : V) : comNb G v₁ v₂ = nbIn G (nbIn G univ v₁) v₂ := by
  ext x; simp [comNb, nbIn]

lemma card_comNb_ge (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) (v₁ v₂ : V) :
    (Fintype.card V : ℝ) / 2 ≤ (comNb G v₁ v₂).card := by
  rw [comNb_eq]
  have h1 := card_nbIn_ge G hδ (nbIn G univ v₁) v₂
  have h2 := card_nbIn_ge G hδ univ v₁
  rw [card_univ] at h2
  linarith

omit [Fintype V] in
/-- Codegree lower bound inside a large set. -/
lemma card_inter_ge (D A C : Finset V) (hA : A ⊆ D) (hC : C ⊆ D) :
    (A.card : ℝ) + C.card - D.card ≤ (A ∩ C).card := by
  have h1 := card_union_add_card_inter A C
  have h2 : (A ∪ C).card ≤ D.card := card_le_card (union_subset hA hC)
  have : ((A ∪ C).card : ℝ) + (A ∩ C).card = A.card + C.card := by exact_mod_cast h1
  have : ((A ∪ C).card : ℝ) ≤ D.card := by exact_mod_cast h2
  linarith

/-- **Phase 1a.**  If `D` has more than `(1/2 + γ) n` vertices and every vertex misses at most
`n/4` of them, there are many walks of length five. -/
lemma phase1a (D : Finset V) (s t : V) {γ : ℝ} (hγ : 0 ≤ γ)
    (hdeg : ∀ y, (D.card : ℝ) - Fintype.card V / 4 ≤ (nbIn G D y).card)
    (hD : (1 / 2 + γ) * Fintype.card V ≤ D.card) :
    γ * (Fintype.card V : ℝ) ^ 4 / 64 ≤ ∑ d ∈ nbIn G D t, (walk4 G D s d : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  have hq : ∀ y, n / 4 ≤ ((nbIn G D y).card : ℝ) := fun y => by
    have := hdeg y; nlinarith
  have hcod : ∀ a c, γ * n ≤ ((nbIn G D a ∩ nbIn G D c).card : ℝ) := fun a c => by
    have := card_inter_ge D _ _ (nbIn_subset G D a) (nbIn_subset G D c)
    have := hdeg a; have := hdeg c
    nlinarith
  have hw : ∀ d, (n / 4) * (n / 4) * (γ * n) ≤ (walk4 G D s d : ℝ) := fun d => by
    unfold walk4
    push_cast
    calc (n / 4) * (n / 4) * (γ * n)
        ≤ ((nbIn G D s).card : ℝ) * ((nbIn G D d).card : ℝ) * (γ * n) := by
          have := hq s; have := hq d
          have : 0 ≤ γ * n := by positivity
          gcongr
      _ = ∑ a ∈ nbIn G D s, ∑ c ∈ nbIn G D d, γ * n := by
          simp [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun a _ => sum_le_sum fun c _ => hcod a c
  calc γ * n ^ 4 / 64 = (n / 4) * ((n / 4) * (n / 4) * (γ * n)) := by ring
    _ ≤ ((nbIn G D t).card : ℝ) * ((n / 4) * (n / 4) * (γ * n)) := by
        have := hq t
        have : 0 ≤ (n / 4) * (n / 4) * (γ * n) := by positivity
        gcongr
    _ = ∑ d ∈ nbIn G D t, (n / 4) * (n / 4) * (γ * n) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun d _ => hw d

omit [Fintype V] in
lemma card_inter_ge_symmDiff (A C Y : Finset V) :
    (Y.card : ℝ) - (symmDiff A Y).card - (symmDiff C Y).card ≤ (A ∩ C).card := by
  have hsub : Y ⊆ (A ∩ C) ∪ (Y \ A) ∪ (Y \ C) := by
    intro y hy
    by_cases ha : y ∈ A <;> by_cases hc : y ∈ C <;> simp [ha, hc, hy]
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h2 := card_le_symmDiff_right A Y
  have h3 := card_le_symmDiff_right C Y
  have : (Y.card : ℝ) ≤ (A ∩ C).card + (Y \ A).card + (Y \ C).card := by exact_mod_cast h1
  have : ((Y \ A).card : ℝ) ≤ (symmDiff A Y).card := by exact_mod_cast h2
  have : ((Y \ C).card : ℝ) ≤ (symmDiff C Y).card := by exact_mod_cast h3
  linarith

omit [Fintype V] in
/-- Lower bound for `walk4` from structured neighbourhoods. -/
lemma walk4_ge (D : Finset V) (s d : V) (Y A' C' : Finset V) (hA : A' ⊆ nbIn G D s)
    (hC : C' ⊆ nbIn G D d) {e : ℝ}
    (hAe : ∀ a ∈ A', ((symmDiff (nbIn G D a) Y).card : ℝ) ≤ e)
    (hCe : ∀ c ∈ C', ((symmDiff (nbIn G D c) Y).card : ℝ) ≤ e) :
    (A'.card : ℝ) * C'.card * (Y.card - 2 * e) ≤ walk4 G D s d := by
  unfold walk4
  push_cast
  calc (A'.card : ℝ) * C'.card * (Y.card - 2 * e)
      = ∑ a ∈ A', ∑ c ∈ C', ((Y.card : ℝ) - 2 * e) := by
        simp [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ A', ∑ c ∈ C', ((nbIn G D a ∩ nbIn G D c).card : ℝ) := by
        refine sum_le_sum fun a ha => sum_le_sum fun c hc => ?_
        have := card_inter_ge_symmDiff (nbIn G D a) (nbIn G D c) Y
        linarith [hAe a ha, hCe c hc]
    _ ≤ ∑ a ∈ A', ∑ c ∈ nbIn G D d, ((nbIn G D a ∩ nbIn G D c).card : ℝ) :=
        sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg hC (fun _ _ _ => by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hA
        (fun _ _ _ => sum_nonneg fun _ _ => by positivity)

omit [Fintype V] in
lemma card_ge_of_symmDiff (A B : Finset V) :
    (A.card : ℝ) - (symmDiff A B).card ≤ B.card := by
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_le_symmDiff_left A B
  have h3 : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
  have : ((A \ B).card : ℝ) + (A ∩ B).card = A.card := by exact_mod_cast h1
  have : ((A \ B).card : ℝ) ≤ (symmDiff A B).card := by exact_mod_cast h2
  have : ((A ∩ B).card : ℝ) ≤ B.card := by exact_mod_cast h3
  linarith

omit [Fintype V] in
lemma card_sdiff_ge (A E : Finset V) : (A.card : ℝ) - E.card ≤ (A \ E).card := by
  have h1 := card_sdiff_add_card_inter A E
  have h3 : (A ∩ E).card ≤ E.card := card_le_card inter_subset_right
  have : ((A \ E).card : ℝ) + (A ∩ E).card = A.card := by exact_mod_cast h1
  have : ((A ∩ E).card : ℝ) ≤ E.card := by exact_mod_cast h3
  linarith

omit [Fintype V] in
lemma phase1c_walk (D N₁ E W : Finset V) (u₁ d : V) {b : Bool} {e : ℝ} (hN₁ : N₁ ⊆ D)
    (hdev : ∀ x ∈ D, x ∉ E → ((symmDiff (nbIn G D x) (tgt D N₁ b x)).card : ℝ) ≤ e)
    (htgtN₁ : ∀ a ∈ N₁, tgt D N₁ b a = W) (htgtd : tgt D N₁ b d = N₁) (hdD : d ∈ D)
    (hdE : d ∉ E) (hEc : (E.card : ℝ) ≤ e) (hs : ((symmDiff (nbIn G D u₁) N₁).card : ℝ) ≤ e)
    (hem : e ≤ (D.card : ℝ) / 12) (hN₁low : (D.card : ℝ) / 2 - e ≤ N₁.card)
    (hWc : (D.card : ℝ) / 2 - e ≤ W.card) :
    ((D.card : ℝ) / 4) ^ 3 ≤ (walk4 G D u₁ d : ℝ) := by
  have hdd := hdev d hdD hdE
  rw [htgtd] at hdd
  have hA : (nbIn G D u₁ ∩ N₁) \ E ⊆ nbIn G D u₁ := sdiff_subset.trans inter_subset_left
  have hC : (nbIn G D d ∩ N₁) \ E ⊆ nbIn G D d := sdiff_subset.trans inter_subset_left
  have hAe : ∀ a ∈ (nbIn G D u₁ ∩ N₁) \ E, ((symmDiff (nbIn G D a) W).card : ℝ) ≤ e := by
    intro a ha
    obtain ⟨ha1, haE⟩ := mem_sdiff.mp ha
    have haN := (mem_inter.mp ha1).2
    have := hdev a (hN₁ haN) haE
    rwa [htgtN₁ a haN] at this
  have hCe : ∀ c ∈ (nbIn G D d ∩ N₁) \ E, ((symmDiff (nbIn G D c) W).card : ℝ) ≤ e := by
    intro c hc
    obtain ⟨hc1, hcE⟩ := mem_sdiff.mp hc
    have hcN := (mem_inter.mp hc1).2
    have := hdev c (hN₁ hcN) hcE
    rwa [htgtN₁ c hcN] at this
  have hw := walk4_ge G D u₁ d W _ _ hA hC hAe hCe
  have key : ∀ y : V, ((symmDiff (nbIn G D y) N₁).card : ℝ) ≤ e →
      (D.card : ℝ) / 2 - 3 * e ≤ (((nbIn G D y ∩ N₁) \ E).card : ℝ) := by
    intro y hy
    have h1 := card_sdiff_ge (nbIn G D y ∩ N₁) E
    have h3 : ((N₁ \ nbIn G D y).card : ℝ) ≤ (symmDiff (nbIn G D y) N₁).card := by
      exact_mod_cast card_le_symmDiff_right _ _
    have h5 := card_sdiff_add_card_inter N₁ (nbIn G D y)
    rw [inter_comm] at h5
    have h4 : (N₁.card : ℝ) ≤ (nbIn G D y ∩ N₁).card + (N₁ \ nbIn G D y).card := by
      exact_mod_cast (by omega : N₁.card ≤ (nbIn G D y ∩ N₁).card + (N₁ \ nbIn G D y).card)
    linarith
  have hAc := key u₁ hs
  have hCc := key d hdd
  have hm4 : 0 ≤ (D.card : ℝ) / 4 := by positivity
  have hA4 : (D.card : ℝ) / 4 ≤ (((nbIn G D u₁ ∩ N₁) \ E).card : ℝ) := by linarith
  have hC4 : (D.card : ℝ) / 4 ≤ (((nbIn G D d ∩ N₁) \ E).card : ℝ) := by linarith
  have hW4 : (D.card : ℝ) / 4 ≤ (W.card : ℝ) - 2 * e := by linarith
  calc ((D.card : ℝ) / 4) ^ 3 = ((D.card : ℝ) / 4) * ((D.card : ℝ) / 4) * ((D.card : ℝ) / 4) := by
        ring
    _ ≤ (((nbIn G D u₁ ∩ N₁) \ E).card : ℝ) * ((nbIn G D d ∩ N₁) \ E).card *
        (W.card - 2 * e) := by gcongr
    _ ≤ _ := hw

lemma arith_K {k m σ : ℝ} (hm : 0 < m) (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 240)
    (h : k * (m / 4) ^ 3 ≤ σ ^ 6 * m ^ 4 / 2) : k ≤ σ * m := by
  have hσ5 : σ ^ 5 ≤ 1 / 32 := by
    have : σ ^ 5 ≤ (1 / 240) ^ 5 := by gcongr
    linarith [show ((1 : ℝ) / 240) ^ 5 ≤ 1 / 32 by norm_num]
  have hm3 : 0 < m ^ 3 := by positivity
  have h2 : k * m ^ 3 ≤ (32 * σ ^ 6 * m) * m ^ 3 := by
    have : k * (m / 4) ^ 3 = k * m ^ 3 / 64 := by ring
    have : σ ^ 6 * m ^ 4 / 2 = (32 * σ ^ 6 * m) * m ^ 3 / 64 := by ring
    linarith
  have h3 : k ≤ 32 * σ ^ 6 * m := le_of_mul_le_mul_right h2 hm3
  have h4 : 32 * σ ^ 6 * m ≤ σ * m := by
    have : 32 * σ ^ 6 = σ * (32 * σ ^ 5) := by ring
    rw [this]
    have : σ * (32 * σ ^ 5) ≤ σ * 1 := mul_le_mul_of_nonneg_left (by linarith) hσ0.le
    nlinarith
  linarith

/-- **Phase 1.** -/
theorem phase1 (D : Finset V) (u₁ u₂ : V) {σ : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 240)
    (hn : 0 < Fintype.card V) (hD : (Fintype.card V : ℝ) / 2 ≤ D.card)
    (hdeg : ∀ y, (D.card : ℝ) - Fintype.card V / 4 ≤ (nbIn G D y).card)
    (hW : ∑ d ∈ nbIn G D u₂, (walk4 G D u₁ d : ℝ) ≤ σ ^ 6 * (Fintype.card V : ℝ) ^ 4 / 32) :
    ∃ N₁ ⊆ D, ∃ b : Bool, ∃ E ⊆ D, (E.card : ℝ) ≤ 20 * σ * D.card ∧
      (∀ x ∈ D, x ∉ E →
        ((symmDiff (nbIn G D x) (tgt D N₁ b x)).card : ℝ) ≤ 20 * σ * D.card) ∧
      (N₁.card : ℝ) ≤ D.card / 2 + 20 * σ * D.card ∧
      ((D \ N₁).card : ℝ) ≤ D.card / 2 + 20 * σ * D.card ∧
      ((nbIn G D u₂).card : ℝ) ≤ D.card / 2 + 50 * σ * D.card := by
  set m : ℝ := (D.card : ℝ) with hm
  set n : ℝ := (Fintype.card V : ℝ) with hnn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm0 : 0 < m := by linarith
  have hmN : 0 < D.card := by
    have h := hm0; rw [hm] at h; exact_mod_cast h
  have hhalf : ∀ y, m / 2 ≤ ((nbIn G D y).card : ℝ) := fun y => by
    have := hdeg y; linarith
  have hn4 : n ^ 4 ≤ 16 * m ^ 4 := by
    have : n ≤ 2 * m := by linarith
    have h0 : 0 ≤ n := hn0.le
    calc n ^ 4 ≤ (2 * m) ^ 4 := by gcongr
      _ = 16 * m ^ 4 := by ring
  have hWm : ∑ d ∈ nbIn G D u₂, (walk4 G D u₁ d : ℝ) ≤ σ ^ 6 * m ^ 4 / 2 := by
    have : σ ^ 6 * n ^ 4 / 32 ≤ σ ^ 6 * (16 * m ^ 4) / 32 := by
      have : 0 ≤ σ ^ 6 := by positivity
      gcongr
    linarith
  -- choose `x₄`
  have hQne : (nbIn G D u₂).Nonempty := by
    rw [← card_pos]
    have h := hhalf u₂
    have h' : (0 : ℝ) < (nbIn G D u₂).card := by linarith
    exact_mod_cast h'
  obtain ⟨x₄, hx₄, hx₄w⟩ := exists_mul_card_le_sum (nbIn G D u₂) hQne
    (fun d => (walk4 G D u₁ d : ℝ))
  have hwalk : (walk4 G D u₁ x₄ : ℝ) ≤ σ ^ 6 * m ^ 3 := by
    have h1 := hhalf u₂
    have h2 : (walk4 G D u₁ x₄ : ℝ) * (m / 2) ≤ σ ^ 6 * m ^ 4 / 2 := by
      calc _ ≤ (walk4 G D u₁ x₄ : ℝ) * (nbIn G D u₂).card :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := hx₄w.trans hWm
    have : (walk4 G D u₁ x₄ : ℝ) * m ≤ σ ^ 6 * m ^ 3 * m := by nlinarith
    exact le_of_mul_le_mul_right this hm0
  obtain ⟨N₁, hN₁, b, E, hE, hEc, hdev, hs, ht⟩ :=
    stab4 G D u₁ x₄ (ε := 0) (κ := σ ^ 6) hσ0 (by linarith) le_rfl (by positivity) le_rfl hmN
      (fun y => by have := hhalf y; linarith) hwalk
  set e := 20 * σ * m with he
  have hem : e ≤ m / 12 := by
    have : 20 * σ ≤ 1 / 12 := by linarith
    rw [he]; nlinarith
  have he0 : 0 ≤ e := by positivity
  -- sizes of the sides
  have hsplit : (N₁.card : ℝ) + (D \ N₁).card = m := by
    have := card_sdiff_of_subset' hN₁
    rw [hm]; exact_mod_cast (by omega : N₁.card + (D \ N₁).card = D.card)
  have hN₁low : m / 2 - e ≤ N₁.card := by
    have := card_ge_of_symmDiff (nbIn G D u₁) N₁
    linarith [hhalf u₁]
  have hN₂low : m / 2 - e ≤ (D \ N₁).card := by
    have := card_ge_of_symmDiff (nbIn G D x₄) (D \ N₁)
    linarith [hhalf x₄]
  refine ⟨N₁, hN₁, b, E, hE, hEc, hdev, by linarith, by linarith, ?_⟩
  -- Phase 1c: the wrong side
  set W := if b then D \ N₁ else N₁ with hW'
  have hWD : W ⊆ D := by rw [hW']; split_ifs; exacts [sdiff_subset, hN₁]
  have hWc : m / 2 - e ≤ W.card := by rw [hW']; split_ifs <;> linarith
  have hDW : ((D \ W).card : ℝ) ≤ m / 2 + e := by
    rw [hW']; split_ifs
    · rw [Finset.sdiff_sdiff_eq_self hN₁]; linarith
    · linarith
  have htgtN₁ : ∀ a ∈ N₁, tgt D N₁ b a = W := fun a ha => by
    rw [hW']; cases b <;> simp [tgt, ha]
  have htgtW : ∀ d ∈ W, tgt D N₁ b d = N₁ := fun d hd => by
    rw [hW'] at hd; cases b <;> simp_all [tgt]
  set K := (nbIn G D u₂ ∩ W) \ E with hK
  have hKw : ∀ d ∈ K, (m / 4) ^ 3 ≤ (walk4 G D u₁ d : ℝ) := by
    intro d hd
    obtain ⟨hd1, hdE⟩ := mem_sdiff.mp hd
    exact phase1c_walk G D N₁ E W u₁ d hN₁ hdev htgtN₁ (htgtW d (mem_inter.mp hd1).2)
      (hWD (mem_inter.mp hd1).2) hdE hEc hs hem hN₁low hWc
  have hKc : (K.card : ℝ) ≤ σ * m := by
    have h1 : (K.card : ℝ) * (m / 4) ^ 3 ≤ σ ^ 6 * m ^ 4 / 2 := by
      calc (K.card : ℝ) * (m / 4) ^ 3 = ∑ d ∈ K, (m / 4) ^ 3 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ K, (walk4 G D u₁ d : ℝ) := sum_le_sum hKw
        _ ≤ ∑ d ∈ nbIn G D u₂, (walk4 G D u₁ d : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans inter_subset_left)
              (fun _ _ _ => by positivity)
        _ ≤ _ := hWm
    exact arith_K hm0 hσ0 hσ h1
  -- final count
  have hQ : ((nbIn G D u₂).card : ℝ) ≤ (D \ W).card + K.card + E.card := by
    have hsub : nbIn G D u₂ ⊆ (D \ W) ∪ K ∪ E := by
      intro x hx
      have hxD := nbIn_subset G D u₂ hx
      by_cases hxW : x ∈ W
      · by_cases hxE : x ∈ E
        · exact mem_union_right _ hxE
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hx, hxW⟩, hxE⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hxD, hxW⟩))
    have := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  linarith

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# From two structured halves to closeness to an extremal graph
-/

namespace NashWilliams18

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A vertex misses few vertices of `S` if it has few neighbours outside `S`. -/
lemma cross_bound (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) (S : Finset V) (x : V) :
    ((S \ univ.filter (G.Adj x)).card : ℝ) ≤
      Fintype.card V / 4 - (univ \ S).card + (nbIn G (univ \ S) x).card := by
  have h1 : (nbIn G S x).card + (nbIn G (univ \ S) x).card = G.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← nbIn_univ]
    have : nbIn G univ x = nbIn G S x ∪ nbIn G (univ \ S) x := by
      ext y; simp [nbIn]; tauto
    rw [this, card_union_of_disjoint]
    rw [disjoint_left]; intro y h1 h2
    simp [nbIn] at h1 h2; exact h2.1 h1.1
  have h2 : (S \ univ.filter (G.Adj x)).card + (nbIn G S x).card = S.card := by
    have : S \ univ.filter (G.Adj x) = S.filter (fun y => ¬ G.Adj x y) := by
      ext y; simp
    rw [this, nbIn, add_comm]
    exact card_filter_add_card_filter_not _
  have h3 : (univ \ S).card + S.card = Fintype.card V := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_univ S
    omega
  have h4 : G.minDegree ≤ G.degree x := G.minDegree_le_degree x
  have h5 : (3 : ℝ) * Fintype.card V ≤ 4 * G.minDegree := by exact_mod_cast hδ
  have h6 : (G.minDegree : ℝ) ≤ G.degree x := by exact_mod_cast h4
  have h1' : ((nbIn G S x).card : ℝ) + (nbIn G (univ \ S) x).card = G.degree x := by
    exact_mod_cast h1
  have h2' : ((S \ univ.filter (G.Adj x)).card : ℝ) + (nbIn G S x).card = S.card := by
    exact_mod_cast h2
  have h3' : ((univ \ S).card : ℝ) + S.card = Fintype.card V := by exact_mod_cast h3
  linarith

omit [Fintype V] in
lemma card_nbIn_le_tgt (D D₁ : Finset V) (b : Bool) (x : V) {e : ℝ}
    (h : ((symmDiff (nbIn G D x) (tgt D D₁ b x)).card : ℝ) ≤ e) :
    ((nbIn G D x).card : ℝ) ≤ (tgt D D₁ b x).card + e := by
  have := card_ge_of_symmDiff (nbIn G D x) (tgt D D₁ b x)
  linarith

omit [Fintype V] [DecidableEq V] in
lemma card_tgt_le (D D₁ : Finset V) (b : Bool) (x : V) [DecidableEq V] {t : ℝ}
    (h1 : (D₁.card : ℝ) ≤ t) (h2 : ((D \ D₁).card : ℝ) ≤ t) :
    ((tgt D D₁ b x).card : ℝ) ≤ t := by
  unfold tgt; split_ifs <;> assumption

omit [DecidableEq V] in
lemma fib_swap (f : V → Fin 4) (i : Fin 4) :
    fib (fun x => swapHalves (f x)) i = fib f (swapHalves i) := by
  unfold fib; congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  have hss : ∀ j : Fin 4, swapHalves (swapHalves j) = j := by decide
  constructor
  · intro h; rw [← h, hss]
  · intro h; rw [h, hss]

lemma patCost_swap (f : V → Fin 4) :
    patCost G patT2bT2 (fun x => swapHalves (f x)) = patCost G (Pat true false) f := by
  unfold patCost patNb
  congr 1; ext x; congr 2; ext y
  simp only [mem_filter, mem_univ, true_and, Pat_tf]

/-- The certificate gives closeness to one of the three extremal graphs. -/
lemma isCloseToExtremal_of_glue (N N₁ B₁ : Finset V) (b₁ b₂ : Bool) {θ : ℝ}
    (hcost : (patCost G (Pat b₁ b₂) (glueMap N N₁ B₁) : ℝ) ≤ θ * (Fintype.card V : ℝ) ^ 2)
    (hfib : ∀ i, |(fib (glueMap N N₁ B₁) i : ℝ) - Fintype.card V / 4| ≤ θ * Fintype.card V)
    (hn : 9 ≤ θ * Fintype.card V) :
    IsCloseToExtremal (6 * θ) G := by
  cases b₁ <;> cases b₂
  · right; right
    rw [Pat_ff] at hcost
    exact isClose_of_cert G patT2bT2b (by decide) _ hcost hfib hn
  · right; left
    rw [Pat_ft] at hcost
    exact isClose_of_cert G patT2bT2 (by decide) _ hcost hfib hn
  · right; left
    rw [← patCost_swap] at hcost
    refine isClose_of_cert G patT2bT2 (by decide) _ hcost (fun i => ?_) hn
    rw [fib_swap]; exact hfib _
  · left
    rw [Pat_tt] at hcost
    exact isClose_of_cert G patT2T2 (by decide) _ hcost hfib hn

lemma cost_arith {cost m n e₁ E₁c d r E₂c s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 100)
    (hsn : 2 ≤ s * n) (hmn : m ≤ n) (he0 : 0 ≤ e₁)
    (he1 : e₁ ≤ s ^ 2 * n / 500) (hE₁ : E₁c ≤ e₁) (hd0 : 0 ≤ d) (hdn : d ≤ n / 2)
    (hr0 : 0 ≤ r) (hr : r ≤ s ^ 2 * n / 100) (hE₂ : E₂c ≤ 20 * s * d)
    (hcost : cost ≤ m * (e₁ + 1 + 21 * s * n) + E₁c * n +
      d * (21 * s * n + 20 * s * d + 1 + r) + (E₂c + r) * n) :
    cost ≤ (50 * s) * n ^ 2 := by
  have hn0 : 0 < n := by nlinarith
  have hs2 : s ^ 2 ≤ s / 100 := by nlinarith
  have hsn2 : n ≤ s * n ^ 2 / 2 := by nlinarith
  have hS0 : 0 ≤ s * n ^ 2 := by positivity
  have he : e₁ ≤ s * n / 50000 := by
    have : s ^ 2 * n ≤ s / 100 * n := mul_le_mul_of_nonneg_right hs2 hn0.le
    linarith
  have hr' : r ≤ s * n / 10000 := by
    have : s ^ 2 * n ≤ s / 100 * n := mul_le_mul_of_nonneg_right hs2 hn0.le
    linarith
  have hsd : 20 * s * d ≤ 10 * s * n := by nlinarith
  have t1 : m * (e₁ + 1 + 21 * s * n) ≤ n * (s * n / 50000 + 1 + 21 * s * n) := by
    have h0 : 0 ≤ e₁ + 1 + 21 * s * n := by positivity
    calc m * (e₁ + 1 + 21 * s * n) ≤ n * (e₁ + 1 + 21 * s * n) :=
          mul_le_mul_of_nonneg_right hmn h0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hn0.le
  have t2 : E₁c * n ≤ s * n / 50000 * n := mul_le_mul_of_nonneg_right (by linarith) hn0.le
  have t3 : d * (21 * s * n + 20 * s * d + 1 + r) ≤
      n / 2 * (21 * s * n + 10 * s * n + 1 + s * n / 10000) := by
    have h0 : 0 ≤ 21 * s * n + 20 * s * d + 1 + r := by positivity
    calc d * (21 * s * n + 20 * s * d + 1 + r) ≤ n / 2 * (21 * s * n + 20 * s * d + 1 + r) :=
          mul_le_mul_of_nonneg_right hdn h0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t4 : (E₂c + r) * n ≤ (10 * s * n + s * n / 10000) * n :=
    mul_le_mul_of_nonneg_right (by linarith) hn0.le
  have e1 : n * (s * n / 50000 + 1 + 21 * s * n) = (21 + 1 / 50000) * (s * n ^ 2) + n := by
    ring
  have e2 : s * n / 50000 * n = (1 / 50000) * (s * n ^ 2) := by ring
  have e3 : n / 2 * (21 * s * n + 10 * s * n + 1 + s * n / 10000) =
      (31 / 2 + 1 / 20000) * (s * n ^ 2) + n / 2 := by ring
  have e4 : (10 * s * n + s * n / 10000) * n = (10 + 1 / 10000) * (s * n ^ 2) := by ring
  have e5 : (50 * s) * n ^ 2 = 50 * (s * n ^ 2) := by ring
  linarith

lemma cross2_arith {k n b nbB nbD tg d r m s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 100)
    (hn0 : 0 < n) (h1 : k ≤ n / 4 - b + nbB) (h2 : nbB ≤ nbD + r) (h3 : nbD ≤ tg + 20 * s * d)
    (h4 : tg ≤ (1 / 2 + s ^ 2) * d + 20 * s * d) (hdr : r + d = b) (hbm : b + m = n)
    (hm : m ≤ (1 / 2 + s ^ 2 / 100) * n) (hdn : d ≤ n / 2)
    (hr : r ≤ s ^ 2 * n / 100) : k ≤ 21 * s * n := by
  have hs2 : s ^ 2 ≤ s / 100 := by nlinarith
  have h5 : s ^ 2 * d ≤ s ^ 2 * (n / 2) := mul_le_mul_of_nonneg_left hdn (by positivity)
  have h6 : s * d ≤ s * (n / 2) := mul_le_mul_of_nonneg_left hdn hs0.le
  have h7 : s ^ 2 * n ≤ s / 100 * n := mul_le_mul_of_nonneg_right hs2 hn0.le
  nlinarith

lemma fib_arith_3 {x y b n s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 100) (hn0 : 0 < n)
    (hx : |x - n / 4| ≤ (12 * s) * n) (hb1 : (1 / 2 - s ^ 2 / 100) * n ≤ b) (hb2 : b ≤ n / 2)
    (h : y + x = b) : |y - n / 4| ≤ (50 * s) * n := by
  have hs2 : s ^ 2 ≤ s / 100 := by nlinarith
  have h7 : s ^ 2 * n ≤ s / 100 * n := mul_le_mul_of_nonneg_right hs2 hn0.le
  rw [abs_le] at hx ⊢
  obtain ⟨hx1, hx2⟩ := hx
  have e1 : (1 / 2 - s ^ 2 / 100) * n = n / 2 - s ^ 2 * n / 100 := by ring
  have e2 : 12 * s * n = 12 * (s * n) := by ring
  have e3 : 50 * s * n = 50 * (s * n) := by ring
  have e4 : s / 100 * n = (s * n) / 100 := by ring
  constructor <;> linarith

lemma fib_arith_N {x m n e₁ s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 100) (hn0 : 0 < n)
    (hm1 : n / 2 ≤ m) (hm2 : m ≤ (1 / 2 + s ^ 2 / 100) * n) (he1 : e₁ ≤ s ^ 2 * n / 500)
    (hx1 : m / 2 - e₁ ≤ x) (hx2 : x ≤ m / 2 + e₁) : |x - n / 4| ≤ (50 * s) * n := by
  have hs2 : s ^ 2 ≤ s / 100 := by nlinarith
  have h7 : s ^ 2 * n ≤ s / 100 * n := mul_le_mul_of_nonneg_right hs2 hn0.le
  rw [abs_le]; constructor <;> nlinarith

lemma fib_arith_B {x d b n s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 100) (hn0 : 0 < n)
    (hdb : d ≤ b) (hb1 : (1 / 2 - s ^ 2 / 100) * n - s ^ 2 * n / 100 ≤ d)
    (hb2 : b ≤ n / 2)
    (hx1 : (1 / 2 - s ^ 2 - 20 * s) * d ≤ x) (hx2 : x ≤ (1 / 2 + s ^ 2 + 20 * s) * d) :
    |x - n / 4| ≤ (12 * s) * n := by
  have hs2 : s ^ 2 ≤ s / 100 := by nlinarith
  have h7 : s ^ 2 * n ≤ s / 100 * n := mul_le_mul_of_nonneg_right hs2 hn0.le
  have h5 : s ^ 2 * d ≤ s ^ 2 * (n / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : s * d ≤ s * (n / 2) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
  rw [abs_le]; constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- **Final gluing.** -/
theorem final_glue (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) (N N₁ D B₁ E₁ E₂ : Finset V)
    (b₁ b₂ : Bool) {s e₁ : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 100)
    (hsn : 2 ≤ s * Fintype.card V)
    (hN₁ : N₁ ⊆ N) (hD : D ⊆ univ \ N) (hB₁ : B₁ ⊆ D)
    (hm1 : (Fintype.card V : ℝ) / 2 ≤ N.card)
    (hm2 : (N.card : ℝ) ≤ (1 / 2 + s ^ 2 / 100) * Fintype.card V)
    (he1 : 0 ≤ e₁) (he1' : e₁ ≤ s ^ 2 * Fintype.card V / 500)
    (hE₁ : (E₁.card : ℝ) ≤ e₁)
    (hdev₁ : ∀ x ∈ N, x ∉ E₁ → ((symmDiff (nbIn G N x) (tgt N N₁ b₁ x)).card : ℝ) ≤ e₁)
    (hN₁c : (N₁.card : ℝ) ≤ N.card / 2 + e₁) (hN₂c : ((N \ N₁).card : ℝ) ≤ N.card / 2 + e₁)
    (hr : (((univ \ N) \ D).card : ℝ) ≤ s ^ 2 * Fintype.card V / 100)
    (hE₂ : (E₂.card : ℝ) ≤ 20 * s * D.card)
    (hdev₂ : ∀ x ∈ D, x ∉ E₂ →
      ((symmDiff (nbIn G D x) (tgt D B₁ b₂ x)).card : ℝ) ≤ 20 * s * D.card)
    (hB₁c : (B₁.card : ℝ) ≤ (1 / 2 + s ^ 2) * D.card + 20 * s * D.card)
    (hB₂c : ((D \ B₁).card : ℝ) ≤ (1 / 2 + s ^ 2) * D.card + 20 * s * D.card) :
    IsCloseToExtremal (6 * (50 * s)) G := by
  have hn0 : (0 : ℝ) < Fintype.card V := by nlinarith
  have hDN : Disjoint D N := by
    rw [disjoint_left]; intro x hx hxN; exact (mem_sdiff.mp (hD hx)).2 hxN
  have hbm : ((univ \ N).card : ℝ) + N.card = Fintype.card V := by
    have := card_sdiff_of_subset' (subset_univ N)
    rw [card_univ] at this; exact_mod_cast this
  have hdr : (((univ \ N) \ D).card : ℝ) + D.card = (univ \ N).card := by
    exact_mod_cast card_sdiff_of_subset' hD
  have hN12 : (N₁.card : ℝ) + (N \ N₁).card = N.card := by
    have := card_sdiff_of_subset' hN₁
    exact_mod_cast (by omega : N₁.card + (N \ N₁).card = N.card)
  have hB12 : (B₁.card : ℝ) + (D \ B₁).card = D.card := by
    have := card_sdiff_of_subset' hB₁
    exact_mod_cast (by omega : B₁.card + (D \ B₁).card = D.card)
  have hd0 : (0 : ℝ) ≤ D.card := by positivity
  have hr0 : (0 : ℝ) ≤ (((univ \ N) \ D).card : ℝ) := by positivity
  have hdn : (D.card : ℝ) ≤ Fintype.card V / 2 := by linarith
  -- cross bounds
  have hcr₁ : ∀ x ∈ N, x ∉ E₁ →
      (((univ \ N) \ univ.filter (G.Adj x)).card : ℝ) ≤ 21 * s * Fintype.card V := by
    intro x hxN hxE
    have h1 := cross_bound G hδ (univ \ N) x
    rw [Finset.sdiff_sdiff_eq_self (subset_univ N)] at h1
    have h2 := card_nbIn_le_tgt G N N₁ b₁ x (hdev₁ x hxN hxE)
    have h3 := card_tgt_le N N₁ b₁ x hN₁c hN₂c
    have hs2 : s ^ 2 ≤ s / 100 := by nlinarith
    have : s ^ 2 * Fintype.card V ≤ s / 100 * Fintype.card V :=
      mul_le_mul_of_nonneg_right hs2 hn0.le
    linarith
  have hcr₂ : ∀ x ∈ D, x ∉ E₂ →
      ((N \ univ.filter (G.Adj x)).card : ℝ) ≤ 21 * s * Fintype.card V := by
    intro x hxD hxE
    have h1 := cross_bound G hδ N x
    have h2 := card_nbIn_le_tgt G D B₁ b₂ x (hdev₂ x hxD hxE)
    have h3 := card_tgt_le D B₁ b₂ x hB₁c hB₂c
    have h4 : ((nbIn G (univ \ N) x).card : ℝ) ≤ (nbIn G D x).card +
        (((univ \ N) \ D).card : ℝ) := by
      have hsub : nbIn G (univ \ N) x ⊆ nbIn G D x ∪ ((univ \ N) \ D) := by
        intro y hy
        rw [mem_nbIn] at hy
        by_cases hyD : y ∈ D
        · exact mem_union_left _ ((mem_nbIn G).mpr ⟨hyD, hy.2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hy.1, hyD⟩)
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    exact cross2_arith hs0 hs hn0 h1 h4 h2 h3 hdr hbm hm2 hdn hr
  -- the cost
  have hcost := glue_cost G N N₁ D B₁ E₁ E₂ b₁ b₂ hDN he1 (by positivity) (by positivity)
    hdev₁ hdev₂ hcr₁ hcr₂
  have hcost' := cost_arith hs0 hs hsn (by linarith) he1 he1' hE₁ hd0 hdn hr0 hr
    hE₂ hcost
  -- the classes
  have hB₁N : Disjoint B₁ N := disjoint_left.mpr fun x hx hxN =>
    (mem_sdiff.mp (hD (hB₁ hx))).2 hxN
  obtain ⟨f0, f1, f2, f3⟩ := fib_glueMap N N₁ B₁ hN₁ hB₁N
  have hB3 : (((univ \ N) \ B₁).card : ℝ) + B₁.card = (univ \ N).card := by
    exact_mod_cast card_sdiff_of_subset' (hB₁.trans hD)
  have hfib : ∀ i, |(fib (glueMap N N₁ B₁) i : ℝ) - Fintype.card V / 4| ≤
      (50 * s) * Fintype.card V := by
    have hb2 : ((univ \ N).card : ℝ) ≤ Fintype.card V / 2 := by linarith
    have hb1 : (1 / 2 - s ^ 2 / 100) * Fintype.card V ≤ ((univ \ N).card : ℝ) := by
      have : (1 / 2 - s ^ 2 / 100) * (Fintype.card V : ℝ) =
          Fintype.card V - (1 / 2 + s ^ 2 / 100) * Fintype.card V := by ring
      linarith
    have hdl : (1 / 2 - s ^ 2 / 100) * Fintype.card V - s ^ 2 * Fintype.card V / 100 ≤
        (D.card : ℝ) := by linarith
    have hx1 : (1 / 2 - s ^ 2 - 20 * s) * (D.card : ℝ) ≤ B₁.card := by
      have : (1 / 2 - s ^ 2 - 20 * s) * (D.card : ℝ) =
          D.card - ((1 / 2 + s ^ 2) * D.card + 20 * s * D.card) := by ring
      linarith
    have hx2 : (B₁.card : ℝ) ≤ (1 / 2 + s ^ 2 + 20 * s) * (D.card : ℝ) := by
      have : (1 / 2 + s ^ 2 + 20 * s) * (D.card : ℝ) =
          (1 / 2 + s ^ 2) * D.card + 20 * s * D.card := by ring
      linarith
    have hB := fib_arith_B hs0 hs hn0 (by linarith) hdl hb2 hx1 hx2
    intro i
    fin_cases i
    · show |(fib (glueMap N N₁ B₁) 0 : ℝ) - _| ≤ _
      rw [f0]; exact fib_arith_N hs0 hs hn0 hm1 hm2 he1' (by linarith) hN₁c
    · show |(fib (glueMap N N₁ B₁) 1 : ℝ) - _| ≤ _
      rw [f1]; exact fib_arith_N hs0 hs hn0 hm1 hm2 he1' (by linarith) hN₂c
    · show |(fib (glueMap N N₁ B₁) 2 : ℝ) - _| ≤ _
      rw [f2]
      exact hB.trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le)
    · show |(fib (glueMap N N₁ B₁) 3 : ℝ) - _| ≤ _
      rw [f3]
      exact fib_arith_3 (x := (B₁.card : ℝ)) (y := (((univ \ N) \ B₁).card : ℝ))
        (b := ((univ \ N).card : ℝ)) (n := (Fintype.card V : ℝ)) hs0 hs hn0 hB hb1 hb2 hB3
  exact isCloseToExtremal_of_glue G N N₁ B₁ b₁ b₂ hcost' hfib (by nlinarith)

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# The configuration count for Lemma 14.4

If a graph with `δ(G) ≥ 3n/4` has few homomorphic copies of both model hinges on two triangles
`u₁u₂v₁`, `u₁u₂v₂`, then it is close to one of the three extremal graphs (`close_of_few_homs`).
Consequently (`lemma_14_4_configs`), a graph that is not close to the extremal graphs has
`Ω(n⁴)` configurations of type 1 or of type 2.
-/

namespace NashWilliams18

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Phase 2.**  Among the sets `D w` (`w ∈ L`), all large, one carries a structure. -/
lemma phase2 (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) (L : Finset V) (Dof : V → Finset V)
    (v₁ v₂ : V) {s c : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 100) (hn0 : 0 < Fintype.card V)
    (hDlarge : ∀ w ∈ L, (1 / 2 - s ^ 2 / 50) * Fintype.card V ≤ (Dof w).card)
    (hL : (Fintype.card V : ℝ) / 8 ≤ L.card)
    (hW : ∑ w ∈ L, (walk4 G (Dof w) v₁ v₂ : ℝ) ≤ c * (Fintype.card V : ℝ) ^ 4)
    (hc : 216 * c ≤ s ^ 6) :
    ∃ w ∈ L, ∃ B₁ ⊆ Dof w, ∃ b₂ : Bool, ∃ E₂ ⊆ Dof w,
      (E₂.card : ℝ) ≤ 20 * s * (Dof w).card ∧
      (∀ x ∈ Dof w, x ∉ E₂ →
        ((symmDiff (nbIn G (Dof w) x) (tgt (Dof w) B₁ b₂ x)).card : ℝ) ≤ 20 * s * (Dof w).card) ∧
      (B₁.card : ℝ) ≤ (1 / 2 + s ^ 2) * (Dof w).card + 20 * s * (Dof w).card ∧
      (((Dof w) \ B₁).card : ℝ) ≤ (1 / 2 + s ^ 2) * (Dof w).card + 20 * s * (Dof w).card := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hLne : L.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < L.card := by linarith
    exact_mod_cast this
  obtain ⟨w, hwL, hw⟩ := exists_mul_card_le_sum L hLne (fun w => (walk4 G (Dof w) v₁ v₂ : ℝ))
  set D := Dof w with hD
  have hs2 : s ^ 2 ≤ s / 100 := by nlinarith
  have hDl := hDlarge w hwL
  have hD3 : n / 3 ≤ (D.card : ℝ) := by nlinarith
  have hD0 : 0 < D.card := by
    have : (0 : ℝ) < D.card := by linarith
    exact_mod_cast this
  have hwalk : (walk4 G D v₁ v₂ : ℝ) ≤ s ^ 6 * (D.card : ℝ) ^ 3 := by
    have h1 : (walk4 G D v₁ v₂ : ℝ) * (n / 8) ≤ c * n ^ 4 := by
      calc _ ≤ (walk4 G D v₁ v₂ : ℝ) * L.card := mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ _ := hw.trans hW
    have hc0 : 0 ≤ c * n ^ 4 := le_trans (by positivity) h1
    have hc0' : 0 ≤ c := by
      by_contra h; push_neg at h
      have : c * n ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
      linarith
    have h2 : (walk4 G D v₁ v₂ : ℝ) ≤ 8 * c * n ^ 3 := by
      have : (walk4 G D v₁ v₂ : ℝ) * n ≤ (8 * c * n ^ 3) * n := by nlinarith
      exact le_of_mul_le_mul_right this hn0'
    have h3 : (n / 3) ^ 3 ≤ (D.card : ℝ) ^ 3 := by gcongr
    have h4 : 8 * c * n ^ 3 ≤ s ^ 6 * (n / 3) ^ 3 := by
      have : s ^ 6 * (n / 3) ^ 3 = (s ^ 6 / 27) * n ^ 3 := by ring
      rw [this]
      have : 8 * c ≤ s ^ 6 / 27 := by linarith
      have : 0 ≤ n ^ 3 := by positivity
      nlinarith
    have h5 : s ^ 6 * (n / 3) ^ 3 ≤ s ^ 6 * (D.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hdeg : ∀ y, (1 / 2 - s ^ 2) * (D.card : ℝ) ≤ (nbIn G D y).card := by
    intro y
    have h1 := card_nbIn_ge G hδ D y
    have : n / 4 ≤ (1 / 2 + s ^ 2) * D.card := by nlinarith
    linarith
  obtain ⟨B₁, hB₁, b₂, E₂, hE₂, hE₂c, hdev, hs1, ht1⟩ :=
    stab4 G D v₁ v₂ (ε := s ^ 2) (κ := s ^ 6) hs0 (by linarith) (by positivity) le_rfl le_rfl
      hD0 hdeg hwalk
  refine ⟨w, hwL, B₁, hB₁, b₂, E₂, hE₂, hE₂c, hdev, ?_, ?_⟩
  · have h1 := card_ge_of_symmDiff (nbIn G D v₂) (D \ B₁)
    have h2 := hdeg v₂
    have h3 : (B₁.card : ℝ) + (D \ B₁).card = D.card := by
      have := card_sdiff_of_subset' hB₁
      exact_mod_cast (by omega : B₁.card + (D \ B₁).card = D.card)
    nlinarith
  · have h1 := card_ge_of_symmDiff (nbIn G D v₁) B₁
    have h2 := hdeg v₁
    have h3 : (B₁.card : ℝ) + (D \ B₁).card = D.card := by
      have := card_sdiff_of_subset' hB₁
      exact_mod_cast (by omega : B₁.card + (D \ B₁).card = D.card)
    nlinarith

/-- **Few homomorphic hinges force closeness.**  If a graph with `δ(G) ≥ 3n/4` has at most
`c n⁴` homomorphic copies of each of the two model hinges on `u₁, u₂, v₁, v₂`, where `c` is
small compared to `s`, then it is `300 s`-close to one of the three extremal graphs. -/
theorem close_of_few_homs (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) (u₁ u₂ v₁ v₂ : V)
    {s c : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 100) (hsn : 2 ≤ s * Fintype.card V)
    (hc : c ≤ (s ^ 2 / 10000) ^ 6 / 500)
    (hW₁ : (homCount mH1 G u₁ u₂ v₁ v₂ : ℝ) ≤ c * (Fintype.card V : ℝ) ^ 4)
    (hW₂ : (homCount mH2 G u₁ u₂ v₁ v₂ : ℝ) ≤ c * (Fintype.card V : ℝ) ^ 4) :
    IsCloseToExtremal (6 * (50 * s)) G := by
  have hn0 : (0 : ℝ) < Fintype.card V := by nlinarith
  have hn0' : 0 < Fintype.card V := by exact_mod_cast hn0
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set N := comNb G v₁ v₂ with hN
  set σ₁ : ℝ := s ^ 2 / 10000 with hσ₁
  have hσ₁0 : 0 < σ₁ := by positivity
  have hs2 : s ^ 2 ≤ s / 100 := by nlinarith
  have hσ₁s : σ₁ ≤ s / 1000000 := by rw [hσ₁]; linarith
  have hσ₁1 : σ₁ ≤ 1 / 240 := by linarith
  have hσ₁6 : σ₁ ^ 6 ≤ σ₁ := pow_le_of_le_one hσ₁0.le (by linarith) (by norm_num)
  have hσ₁6' : σ₁ ^ 6 ≤ s ^ 6 := pow_le_pow_left₀ hσ₁0.le (by linarith) 6
  have hc6 : 0 ≤ σ₁ ^ 6 := by positivity
  have hm1 := card_comNb_ge G hδ v₁ v₂
  have hdegN := card_nbIn_ge G hδ N
  have hW₁' : ∑ d ∈ nbIn G N u₂, (walk4 G N u₁ d : ℝ) ≤ c * n ^ 4 := by
    have := walk_le_hom1 G u₁ u₂ v₁ v₂
    have h' : (∑ d ∈ nbIn G N u₂, walk4 G N u₁ d : ℝ) ≤ (homCount mH1 G u₁ u₂ v₁ v₂ : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  have hn4 : 0 < n ^ 4 := by positivity
  -- `|N| ≤ (1/2 + s²/100) n`
  have hm2 : (N.card : ℝ) ≤ (1 / 2 + s ^ 2 / 100) * n := by
    by_contra h
    push_neg at h
    have h1 := phase1a G N u₁ u₂ (γ := s ^ 2 / 100) (by positivity) hdegN h.le
    have h2 : c * n ^ 4 < s ^ 2 / 100 * n ^ 4 / 64 := by
      have : c < s ^ 2 / 100 / 64 := by
        have : σ₁ ^ 6 / 500 < s ^ 2 / 100 / 64 := by
          have : σ₁ < s ^ 2 / 100 / 64 * 500 := by rw [hσ₁]; nlinarith
          linarith
        linarith
      have := mul_lt_mul_of_pos_right this hn4
      linarith
    linarith
  -- Phase 1
  obtain ⟨N₁, hN₁, b₁, E₁, hE₁, hE₁c, hdev₁, hN₁c, hN₂c, hu₂⟩ :=
    phase1 G N u₁ u₂ hσ₁0 hσ₁1 hn0' hm1 hdegN (by
      have : c ≤ σ₁ ^ 6 / 32 := by linarith
      have := mul_le_mul_of_nonneg_right this hn4.le
      linarith)
  have hmn : (N.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast card_le_univ N
  have he1 : 20 * σ₁ * N.card ≤ s ^ 2 * n / 500 := by
    have : 20 * σ₁ * N.card ≤ 20 * σ₁ * n := mul_le_mul_of_nonneg_left hmn (by positivity)
    have : 20 * σ₁ * n = s ^ 2 * n / 500 := by rw [hσ₁]; ring
    linarith
  -- the vertices `w`
  set L := nbIn G N u₁ \ E₁ with hL
  have hLc : n / 8 ≤ (L.card : ℝ) := by
    have h1 := card_sdiff_ge (nbIn G N u₁) E₁
    have h2 := hdegN u₁
    have : s ^ 2 * n / 500 ≤ n / 8 := by nlinarith
    linarith
  set Dof : V → Finset V := fun w => (univ \ N).filter (fun y => G.Adj w y ∧ G.Adj u₂ y)
    with hDof
  have hrest : ∀ w ∈ L, (((univ \ N) \ Dof w).card : ℝ) ≤ 90 * σ₁ * n := by
    intro w hw
    obtain ⟨hwN, hwE⟩ := mem_sdiff.mp hw
    have hwN' : w ∈ N := nbIn_subset G N u₁ hwN
    have h1 := cross_bound G hδ (univ \ N) w
    rw [Finset.sdiff_sdiff_eq_self (subset_univ N)] at h1
    have h2 := card_nbIn_le_tgt G N N₁ b₁ w (hdev₁ w hwN' hwE)
    have h3 := card_tgt_le N N₁ b₁ w hN₁c hN₂c
    have h4 := cross_bound G hδ (univ \ N) u₂
    rw [Finset.sdiff_sdiff_eq_self (subset_univ N)] at h4
    have hsub : (univ \ N) \ Dof w ⊆ ((univ \ N) \ univ.filter (G.Adj w)) ∪
        ((univ \ N) \ univ.filter (G.Adj u₂)) := by
      intro y hy
      simp only [hDof, mem_sdiff, mem_filter, mem_univ, true_and, not_and, mem_union] at hy ⊢
      tauto
    have h5 : (((univ \ N) \ Dof w).card : ℝ) ≤ ((univ \ N) \ univ.filter (G.Adj w)).card +
        ((univ \ N) \ univ.filter (G.Adj u₂)).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have h6 : 50 * σ₁ * N.card ≤ 50 * σ₁ * n := mul_le_mul_of_nonneg_left hmn (by positivity)
    have h7 : 20 * σ₁ * N.card ≤ 20 * σ₁ * n := mul_le_mul_of_nonneg_left hmn (by positivity)
    linarith
  have hbm : ((univ \ N).card : ℝ) + N.card = n := by
    have := card_sdiff_of_subset' (subset_univ N)
    rw [card_univ] at this; rw [hn]; exact_mod_cast this
  have h90 : 90 * σ₁ * n ≤ s ^ 2 * n / 100 := by
    have e : 90 * σ₁ * n = (9 / 1000) * (s ^ 2 * n) := by rw [hσ₁]; ring
    have : 0 ≤ s ^ 2 * n := by positivity
    rw [e]; linarith
  have hDlarge : ∀ w ∈ L, (1 / 2 - s ^ 2 / 50) * n ≤ (Dof w).card := by
    intro w hw
    have h1 := hrest w hw
    have h2 : (((univ \ N) \ Dof w).card : ℝ) + (Dof w).card = (univ \ N).card := by
      exact_mod_cast card_sdiff_of_subset' (filter_subset _ _)
    clear_value Dof L σ₁ N n
    linarith
  have hW₂' : ∑ w ∈ L, (walk4 G (Dof w) v₁ v₂ : ℝ) ≤ c * n ^ 4 := by
    have := walk_le_hom2 G u₁ u₂ v₁ v₂ L Dof
      (fun w hw => by
        obtain ⟨hwN, -⟩ := mem_sdiff.mp hw
        obtain ⟨hwN', hu⟩ := (mem_nbIn G).mp hwN
        have := (mem_filter.mp hwN').2
        exact ⟨SimpleGraph.Adj.symm hu, SimpleGraph.Adj.symm this.1, SimpleGraph.Adj.symm this.2⟩)
      (fun w _ y hy => (mem_filter.mp hy).2)
    have h' : (∑ w ∈ L, walk4 G (Dof w) v₁ v₂ : ℝ) ≤ (homCount mH2 G u₁ u₂ v₁ v₂ : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    linarith
  obtain ⟨w, hwL, B₁, hB₁, b₂, E₂, -, hE₂c, hdev₂, hB₁c, hB₂c⟩ :=
    phase2 G hδ L Dof v₁ v₂ hs0 hs hn0' hDlarge hLc hW₂' (by linarith)
  refine final_glue G hδ N N₁ (Dof w) B₁ E₁ E₂ b₁ b₂ hs0 hs hsn hN₁ (filter_subset _ _) hB₁
    hm1 hm2 (by positivity) he1 hE₁c hdev₁ hN₁c hN₂c ?_ hE₂c hdev₂ hB₁c hB₂c
  have := hrest w hwL
  linarith

/-- **Configuration count for Lemma 14.4.**  There is `α₀ > 0` such that for every
`α ∈ (0, α₀]` there are `c > 0` and `n₀` such that: if `G` has `n ≥ n₀` vertices,
`δ(G) ≥ 3n/4` and `G` is not `α`-close to any of the three extremal graphs, then for every two
triangles `u₁u₂v₁`, `u₁u₂v₂` (four distinct vertices) there are at least `c n⁴` configurations of
type 1, or of type 2, or of type 2 with the roles of `u₁, u₂` exchanged. -/
theorem lemma_14_4_configs_proof :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V → 3 * Fintype.card V ≤ 4 * G.minDegree →
        ¬ IsCloseToExtremal α G →
        ∀ u₁ u₂ v₁ v₂ : V, Function.Injective ![u₁, u₂, v₁, v₂] →
          G.Adj u₁ u₂ → G.Adj u₁ v₁ → G.Adj u₂ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₂ →
          c * (Fintype.card V : ℝ) ^ 4 ≤ cfgCount mH1 G u₁ u₂ v₁ v₂ ∨
          c * (Fintype.card V : ℝ) ^ 4 ≤ cfgCount mH2 G u₁ u₂ v₁ v₂ ∨
          c * (Fintype.card V : ℝ) ^ 4 ≤ cfgCount mH2 G u₂ u₁ v₁ v₂ := by
  refine ⟨1, one_pos, fun α hα hα1 => ?_⟩
  set s : ℝ := α / 300 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 100 := by rw [hs]; linarith
  set c : ℝ := (s ^ 2 / 10000) ^ 6 / 500 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c / 2, by positivity, ⌈2 / s + 44 / c⌉₊, ?_⟩
  intro V _ _ G _ hn hδ hnc u₁ u₂ v₁ v₂ hinj _ _ _ _ _
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2, -⟩ := hcon
  apply hnc
  have hnr : 2 / s + 44 / c ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < Fintype.card V := by
    have : 0 < 2 / s + 44 / c := by positivity
    linarith
  have hsn : 2 ≤ s * Fintype.card V := by
    have : 2 / s ≤ Fintype.card V := by
      have : 0 ≤ 44 / c := by positivity
      linarith
    rw [div_le_iff₀ hs0] at this; linarith
  have hcn : 22 * (Fintype.card V : ℝ) ^ 3 ≤ c / 2 * (Fintype.card V : ℝ) ^ 4 := by
    have : 44 / c ≤ Fintype.card V := by
      have : 0 ≤ 2 / s := by positivity
      linarith
    rw [div_le_iff₀ hc0] at this
    have h3 : 0 ≤ (Fintype.card V : ℝ) ^ 3 := by positivity
    have : 44 * (Fintype.card V : ℝ) ^ 3 ≤ Fintype.card V * c * (Fintype.card V : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right this h3
    nlinarith
  have hW : ∀ M : Finset (Sym2 (Fin 8)),
      (cfgCount M G u₁ u₂ v₁ v₂ : ℝ) < c / 2 * (Fintype.card V : ℝ) ^ 4 →
      (homCount M G u₁ u₂ v₁ v₂ : ℝ) ≤ c * (Fintype.card V : ℝ) ^ 4 := by
    intro M hM
    have := homCount_le M G hinj
    have h' : (homCount M G u₁ u₂ v₁ v₂ : ℝ) ≤ cfgCount M G u₁ u₂ v₁ v₂ +
        22 * (Fintype.card V : ℝ) ^ 3 := by exact_mod_cast this
    linarith
  have := close_of_few_homs G hδ u₁ u₂ v₁ v₂ hs0 hs1 hsn le_rfl (hW mH1 h1) (hW mH2 h2)
  rwa [show 6 * (50 * s) = α by rw [hs]; ring] at this

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Lemma 14.4 from a count of hinge configurations

We reduce Lemma 14.4 (absorber stability) to a purely extremal statement,
`lemma_14_4_configs`: in a graph with `δ(G) ≥ 3n/4` that is not close to the three extremal
graphs, for every two triangles `u₁u₂v₁`, `u₁u₂v₂` there are `Ω(n⁴)` configurations of type 1 or
of type 2 (see `HingeModel.lean`).  Each configuration gives a distinct `K₃`-hinge on eight
vertices; this part is proved here.

**Status:** `lemma_14_4_configs` is proved (in `Configs.lean`, via a stability argument based on
counting 4-walks, which replaces the paper's Lemmas 14.1 and 14.2).
-/

namespace NashWilliams18

open Finset PartitionedTriangleAbsorption

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- **Configuration count for Lemma 14.4** (proved in `Configs.lean`).  There is `α₀ > 0` such that for
every `α ∈ (0, α₀]` there are `c > 0` and `n₀` such that: if `G` has `n ≥ n₀` vertices,
`δ(G) ≥ 3n/4` and `G` is not `α`-close to any of the three extremal graphs, then for every two
triangles `u₁u₂v₁`, `u₁u₂v₂` (four distinct vertices) there are at least `c n⁴` configurations of
type 1, or of type 2, or of type 2 with the roles of `u₁, u₂` exchanged. -/
theorem lemma_14_4_configs :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V → 3 * Fintype.card V ≤ 4 * G.minDegree →
        ¬ IsCloseToExtremal α G →
        ∀ u₁ u₂ v₁ v₂ : V, Function.Injective ![u₁, u₂, v₁, v₂] →
          G.Adj u₁ u₂ → G.Adj u₁ v₁ → G.Adj u₂ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₂ →
          c * (Fintype.card V : ℝ) ^ 4 ≤ cfgCount mH1 G u₁ u₂ v₁ v₂ ∨
          c * (Fintype.card V : ℝ) ^ 4 ≤ cfgCount mH2 G u₁ u₂ v₁ v₂ ∨
          c * (Fintype.card V : ℝ) ^ 4 ≤ cfgCount mH2 G u₂ u₁ v₁ v₂ :=
  lemma_14_4_configs_proof

/-! ### From configurations to hinges -/

omit [Fintype V] in
lemma mem_image_sym2_map {M : Finset (Sym2 (Fin 8))} {g : Fin 8 → V} {z : Sym2 V} :
    z ∈ M.image (Sym2.map g) ↔ ∃ i j, s(i, j) ∈ M ∧ z = s(g i, g j) := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    induction e using Sym2.ind with
    | _ i j => exact ⟨i, j, he, rfl⟩
  · rintro ⟨i, j, h, rfl⟩
    exact mem_image.mpr ⟨s(i, j), h, rfl⟩

omit [Fintype V] in
/-- Recovering a vertex of a configuration from the hinge: if the only `M`-neighbours of `k`
outside `X` is `m`, and `a ∉ g(X)` is a neighbour of `g k` in `g(M)`, then `a = g m`. -/
lemma eq_of_mem_image {M : Finset (Sym2 (Fin 8))} {g : Fin 8 → V} (hg : Function.Injective g)
    {k m : Fin 8} {X : Finset (Fin 8)} (hM : ∀ j, s(k, j) ∈ M → j ∈ X ∨ j = m) {a : V}
    (ha : ∀ j ∈ X, a ≠ g j) (h : s(g k, a) ∈ M.image (Sym2.map g)) : a = g m := by
  obtain ⟨i, j, hij, he⟩ := mem_image_sym2_map.mp h
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hi : k = i := hg h1
    subst hi
    rcases hM j hij with hj | hj
    · exact absurd h2 (ha j hj)
    · rw [h2, hj]
  · have hj : k = j := hg h1
    subst hj
    rw [Sym2.eq_swap] at hij
    rcases hM i hij with hi | hi
    · exact absurd h2 (ha i hi)
    · rw [h2, hi]

omit [Fintype V] in
/-- Injectivity for configurations of type 1, for an abstract `M` with the needed properties of
`mH1` (keeping `M` abstract keeps the proof cheap to check). -/
lemma image_injective_type1 {M : Finset (Sym2 (Fin 8))} {u₁ u₂ v₁ v₂ : V}
    {x y : V × V × V × V}
    (m04 : s(0, 4) ∈ M) (m71 : s(7, 1) ∈ M) (m45 : s(4, 5) ∈ M) (m67 : s(6, 7) ∈ M)
    (n0 : ∀ j, s(0, j) ∈ M → j ∈ (∅ : Finset (Fin 8)) ∨ j = 4)
    (n1 : ∀ j, s(1, j) ∈ M → j ∈ (∅ : Finset (Fin 8)) ∨ j = 7)
    (n4 : ∀ j, s(4, j) ∈ M → j ∈ ({0, 2, 3} : Finset (Fin 8)) ∨ j = 5)
    (n7 : ∀ j, s(7, j) ∈ M → j ∈ ({1, 2, 3} : Finset (Fin 8)) ∨ j = 6)
    (hx : Function.Injective (cfgVec u₁ u₂ v₁ v₂ x))
    (hy : Function.Injective (cfgVec u₁ u₂ v₁ v₂ y))
    (h : M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x)) =
      M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ y))) : x = y := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  have mem : ∀ i j, s(i, j) ∈ M → s(cfgVec u₁ u₂ v₁ v₂ (x1, x2, x3, x4) i,
      cfgVec u₁ u₂ v₁ v₂ (x1, x2, x3, x4) j) ∈
      M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ (y1, y2, y3, y4))) := by
    intro i j hij; rw [← h]; exact mem_image_sym2_map.mpr ⟨i, j, hij, rfl⟩
  have ne : ∀ i j, i ≠ j → cfgVec u₁ u₂ v₁ v₂ (x1, x2, x3, x4) i ≠
      cfgVec u₁ u₂ v₁ v₂ (x1, x2, x3, x4) j := fun i j hij hh => hij (hx hh)
  have h50 : x2 ≠ u₁ := ne 5 0 (by decide)
  have h52 : x2 ≠ v₁ := ne 5 2 (by decide)
  have h53 : x2 ≠ v₂ := ne 5 3 (by decide)
  have h61 : x3 ≠ u₂ := ne 6 1 (by decide)
  have h62 : x3 ≠ v₁ := ne 6 2 (by decide)
  have h63 : x3 ≠ v₂ := ne 6 3 (by decide)
  have e1 : x1 = y1 := by
    have := mem 0 4 m04
    rw [cfgVec_0, cfgVec_4] at this
    exact eq_of_mem_image hy n0 (by simp) (by rw [cfgVec_0]; exact this)
  have e4 : x4 = y4 := by
    have := mem 7 1 m71
    rw [cfgVec_7, cfgVec_1, Sym2.eq_swap] at this
    exact eq_of_mem_image hy n1 (by simp) (by rw [cfgVec_1]; exact this)
  have e2 : x2 = y2 := by
    have := mem 4 5 m45
    rw [cfgVec_4, cfgVec_5, e1] at this
    refine eq_of_mem_image hy n4 ?_ (by rw [cfgVec_4]; exact this)
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [cfgVec_0]; exact h50
    · rw [cfgVec_2]; exact h52
    · rw [cfgVec_3]; exact h53
  have e3 : x3 = y3 := by
    have := mem 6 7 m67
    rw [cfgVec_6, cfgVec_7, e4, Sym2.eq_swap] at this
    refine eq_of_mem_image hy n7 ?_ (by rw [cfgVec_7]; exact this)
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rw [cfgVec_1]; exact h61
    · rw [cfgVec_2]; exact h62
    · rw [cfgVec_3]; exact h63
  rw [e1, e2, e3, e4]

omit [Fintype V] in
/-- Injectivity for configurations of type 2, for an abstract `M` with the needed properties of
`mH2`. -/
lemma image_injective_type2 {M : Finset (Sym2 (Fin 8))} {u₁ u₂ v₁ v₂ : V}
    {x y : V × V × V × V}
    (m40 : s(4, 0) ∈ M) (m25 : s(2, 5) ∈ M) (m73 : s(7, 3) ∈ M) (m16 : s(1, 6) ∈ M)
    (n0 : ∀ j, s(0, j) ∈ M → j ∈ (∅ : Finset (Fin 8)) ∨ j = 4)
    (n2 : ∀ j, s(2, j) ∈ M → j ∈ ({4} : Finset (Fin 8)) ∨ j = 5)
    (n3 : ∀ j, s(3, j) ∈ M → j ∈ ({4} : Finset (Fin 8)) ∨ j = 7)
    (n1 : ∀ j, s(1, j) ∈ M → j ∈ ({5, 7} : Finset (Fin 8)) ∨ j = 6)
    (hx : Function.Injective (cfgVec u₁ u₂ v₁ v₂ x))
    (hy : Function.Injective (cfgVec u₁ u₂ v₁ v₂ y))
    (h : M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x)) =
      M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ y))) : x = y := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  have mem : ∀ i j, s(i, j) ∈ M → s(cfgVec u₁ u₂ v₁ v₂ (x1, x2, x3, x4) i,
      cfgVec u₁ u₂ v₁ v₂ (x1, x2, x3, x4) j) ∈
      M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ (y1, y2, y3, y4))) := by
    intro i j hij; rw [← h]; exact mem_image_sym2_map.mpr ⟨i, j, hij, rfl⟩
  have ne : ∀ i j, i ≠ j → cfgVec u₁ u₂ v₁ v₂ (x1, x2, x3, x4) i ≠
      cfgVec u₁ u₂ v₁ v₂ (x1, x2, x3, x4) j := fun i j hij hh => hij (hx hh)
  have h54 : x2 ≠ x1 := ne 5 4 (by decide)
  have h74 : x4 ≠ x1 := ne 7 4 (by decide)
  have h65 : x3 ≠ x2 := ne 6 5 (by decide)
  have h67 : x3 ≠ x4 := ne 6 7 (by decide)
  have e1 : x1 = y1 := by
    have := mem 4 0 m40
    rw [cfgVec_4, cfgVec_0, Sym2.eq_swap] at this
    exact eq_of_mem_image hy n0 (by simp) (by rw [cfgVec_0]; exact this)
  have e2 : x2 = y2 := by
    have := mem 2 5 m25
    rw [cfgVec_2, cfgVec_5] at this
    refine eq_of_mem_image hy n2 ?_ (by rw [cfgVec_2]; exact this)
    intro j hj
    rw [mem_singleton] at hj
    subst hj
    rw [cfgVec_4, ← e1]; exact h54
  have e4 : x4 = y4 := by
    have := mem 7 3 m73
    rw [cfgVec_7, cfgVec_3, Sym2.eq_swap] at this
    refine eq_of_mem_image hy n3 ?_ (by rw [cfgVec_3]; exact this)
    intro j hj
    rw [mem_singleton] at hj
    subst hj
    rw [cfgVec_4, ← e1]; exact h74
  have e3 : x3 = y3 := by
    have := mem 1 6 m16
    rw [cfgVec_1, cfgVec_6] at this
    refine eq_of_mem_image hy n1 ?_ (by rw [cfgVec_1]; exact this)
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · rw [cfgVec_5, ← e2]; exact h65
    · rw [cfgVec_7, ← e4]; exact h67
  rw [e1, e2, e3, e4]

omit [Fintype V] in
lemma image_mH1_injective {u₁ u₂ v₁ v₂ : V} {x y : V × V × V × V}
    (hx : Function.Injective (cfgVec u₁ u₂ v₁ v₂ x))
    (hy : Function.Injective (cfgVec u₁ u₂ v₁ v₂ y))
    (h : mH1.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x)) =
      mH1.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ y))) : x = y :=
  image_injective_type1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hx hy h

omit [Fintype V] in
lemma image_mH2_injective {u₁ u₂ v₁ v₂ : V} {x y : V × V × V × V}
    (hx : Function.Injective (cfgVec u₁ u₂ v₁ v₂ x))
    (hy : Function.Injective (cfgVec u₁ u₂ v₁ v₂ y))
    (h : mH2.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x)) =
      mH2.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ y))) : x = y :=
  image_injective_type2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hx hy h

/-- Every configuration yields a hinge on eight vertices. -/
lemma isHinge_of_cfg {M : Finset (Sym2 (Fin 8))} (hM : IsHinge onePart K3fam mT1 mT2 M)
    (hMV : vertSet M = univ) {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ u₂ v₁ v₂ : V}
    {x : V × V × V × V} (hx : IsCfg M G u₁ u₂ v₁ v₂ x) :
    M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x)) ⊆ G.edgeFinset ∧
    IsHinge onePart K3fam {u₁, u₂, v₁} {u₁, u₂, v₂}
      (M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x))) ∧
    (vertSet (M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x)))).card = 8 := by
  obtain ⟨hinj, hadj⟩ := hx
  set f : Fin 8 ↪ V := ⟨cfgVec u₁ u₂ v₁ v₂ x, hinj⟩
  have himg : M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x)) = M.map f.sym2Map := by
    rw [map_eq_image]; rfl
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · obtain ⟨i, j, hij, rfl⟩ := mem_image_sym2_map.mp he
    simpa using hadj i j hij
  · have h1 : mT1.map f = {u₁, u₂, v₁} := by simp [mT1, f, cfgVec]
    have h2 : mT2.map f = {u₁, u₂, v₂} := by simp [mT2, f, cfgVec]
    rw [himg, ← h1, ← h2]
    exact isHinge_map f hM
  · rw [himg, vertSet_map, hMV, card_map, card_univ, Fintype.card_fin]

/-! ### Lemma 14.4 -/

omit [Fintype V] in
/-- Two triangles sharing exactly one edge have the form `u₁u₂v₁`, `u₁u₂v₂`. -/
lemma two_triangles_sharing_edge {S S' : Finset V} (hS : S.card = 3) (hS' : S'.card = 3)
    (h1 : (triEdges S ∩ triEdges S').card = 1) :
    ∃ u₁ u₂ v₁ v₂ : V, u₁ ≠ u₂ ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      S = {u₁, u₂, v₁} ∧ S' = {u₁, u₂, v₂} := by
  obtain ⟨e, he⟩ := card_eq_one.mp h1
  have hemem : e ∈ triEdges S ∩ triEdges S' := by rw [he]; exact mem_singleton_self e
  induction e using Sym2.ind with
  | _ a b =>
  rw [mem_inter, mk_mem_triEdges, mk_mem_triEdges] at hemem
  obtain ⟨⟨haS, hbS, hab⟩, haS', hbS', -⟩ := hemem
  have third : ∀ T : Finset V, T.card = 3 → a ∈ T → b ∈ T →
      ∃ v, v ≠ a ∧ v ≠ b ∧ T = {a, b, v} := by
    intro T hT ha hb
    have hsub : ({a, b} : Finset V) ⊆ T := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hc : (T \ {a, b}).card = 1 := by
      rw [card_sdiff_of_subset hsub, hT, card_pair hab]
    obtain ⟨v, hv⟩ := card_eq_one.mp hc
    have hvT : v ∈ T \ {a, b} := by rw [hv]; exact mem_singleton_self v
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hvT
    refine ⟨v, hvT.2.1, hvT.2.2, ?_⟩
    symm
    apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> first | assumption | exact hvT.1
    · rw [hT, card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, fun h => hvT.2.1 h.symm⟩),
        card_pair (Ne.symm hvT.2.2)]
  obtain ⟨v₁, h1a, h1b, rfl⟩ := third S hS haS hbS
  obtain ⟨v₂, h2a, h2b, rfl⟩ := third S' hS' haS' hbS'
  refine ⟨a, b, v₁, v₂, hab, h1a.symm, h2a.symm, h1b.symm, h2b.symm, ?_, rfl, rfl⟩
  rintro rfl
  have hm : s(a, v₁) ∈ triEdges ({a, b, v₁} : Finset V) ∩ triEdges {a, b, v₁} := by
    rw [mem_inter, and_self, mk_mem_triEdges]; simp [h1a.symm]
  rw [he, mem_singleton, Sym2.eq_iff] at hm
  rcases hm with ⟨-, h⟩ | ⟨h, -⟩
  · exact h1b h
  · exact hab h

open Classical in
/-- Distinct configurations give distinct hinges, so the number of hinges on eight vertices is at
least the number of configurations. -/
lemma cfgCount_le_hingeCount {M : Finset (Sym2 (Fin 8))} (hM : IsHinge onePart K3fam mT1 mT2 M)
    (hMV : vertSet M = univ) (G : SimpleGraph V) [DecidableRel G.Adj] (u₁ u₂ v₁ v₂ : V)
    (hinj : ∀ x y : V × V × V × V, Function.Injective (cfgVec u₁ u₂ v₁ v₂ x) →
      Function.Injective (cfgVec u₁ u₂ v₁ v₂ y) →
      M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x)) = M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ y)) →
      x = y) :
    (cfgCount M G u₁ u₂ v₁ v₂ : ℝ) ≤
      ((G.edgeFinset.powerset.filter (fun H => IsHinge onePart K3fam {u₁, u₂, v₁} {u₁, u₂, v₂} H ∧
        (vertSet H).card = 8)).card : ℝ) := by
  unfold cfgCount
  exact_mod_cast card_le_card_of_injOn (fun x => M.image (Sym2.map (cfgVec u₁ u₂ v₁ v₂ x)))
    (fun x hx => by
      rw [coe_filter] at hx
      obtain ⟨h1, h2, h3⟩ := isHinge_of_cfg hM hMV hx.2
      rw [coe_filter]
      exact ⟨mem_powerset.mpr h1, h2, h3⟩)
    (fun x hx y hy hxy => by
      rw [coe_filter] at hx hy
      exact hinj x y hx.2.1 hy.2.1 hxy)

/-- **Lemma 14.4** (absorber stability). There is `α₀ > 0` such that for every `α ∈ (0, α₀]`
there is `c > 0` such that for all large `n`: every graph `G` on `n` vertices with `δ(G) ≥ 3n/4`
that is not `α`-close to any of `T₂(n/2)+T₂(n/2)`, `T̄₂(n/2)+T₂(n/2)`, `T̄₂(n/2)+T̄₂(n/2)` is
`(c, 8)`-`K₃`-hingeful (hinge counts normalised as `c n^{i-4}`).  The paper gives the explicit
constant `c = α³/10¹⁴`; only positivity is used.  Proved here from `lemma_14_4_configs`. -/
theorem lemma_14_4 :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V → 3 * Fintype.card V ≤ 4 * G.minDegree →
        ¬ IsCloseToExtremal α G →
        HingefulN onePart K3fam G c 8 := by
  obtain ⟨α₀, hα₀, hcfg⟩ := lemma_14_4_configs
  refine ⟨α₀, hα₀, fun α hα hαα₀ => ?_⟩
  obtain ⟨c, hc, n₀, hn₀⟩ := hcfg α hα hαα₀
  refine ⟨c, hc, n₀, fun V _ _ G _ hn hδ hnc => ?_⟩
  intro S S' hS hS' h1
  obtain ⟨u₁, u₂, v₁, v₂, h12, h13, h14, h23, h24, h34, rfl, rfl⟩ :=
    two_triangles_sharing_edge hS.1.2 hS'.1.2 h1
  have adj : ∀ {T : Finset V} {x y : V}, IsCopy onePart K3fam G T → x ∈ T → y ∈ T → x ≠ y →
      G.Adj x y := fun hT hx hy hxy => hT.1.1 (mem_coe.mpr hx) (mem_coe.mpr hy) hxy
  have inj : Function.Injective ![u₁, u₂, v₁, v₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at hij; first | exact absurd hij ‹_› | exact absurd hij.symm ‹_›)
  have hpow : (Fintype.card V : ℝ) ^ (((8 : ℕ) : ℤ) - 4) = (Fintype.card V : ℝ) ^ 4 := by
    rw [show ((8 : ℕ) : ℤ) - 4 = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
  refine ⟨8, by simp, ?_⟩
  rw [hpow]
  rcases hn₀ V G hn hδ hnc u₁ u₂ v₁ v₂ inj (adj hS (by simp) (by simp) h12)
      (adj hS (by simp) (by simp) h13) (adj hS (by simp) (by simp) h23)
      (adj hS' (by simp) (by simp) h14) (adj hS' (by simp) (by simp) h24) with h | h | h
  · exact h.trans (cfgCount_le_hingeCount model_hinge1 vertSet_mH1 G u₁ u₂ v₁ v₂
      (fun x y hx hy hxy => image_mH1_injective hx hy hxy))
  · exact h.trans (cfgCount_le_hingeCount model_hinge2 vertSet_mH2 G u₁ u₂ v₁ v₂
      (fun x y hx hy hxy => image_mH2_injective hx hy hxy))
  · have := h.trans (cfgCount_le_hingeCount model_hinge2 vertSet_mH2 G u₂ u₁ v₁ v₂
      (fun x y hx hy hxy => image_mH2_injective hx hy hxy))
    rwa [insert_comm u₂ u₁, insert_comm u₂ u₁] at this

end NashWilliams18

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Degree and cut geometry of a triangle-free common link.
These lemmas construct numerical bounds from physical adjacency; they do not
assume transport connectivity or a triangle decomposition. -/

section

namespace PartitionedTriangleAbsorption.TriangleFreeCoreStage260

open Finset

variable {V : Type*} [Fintype V]

/-- Restricting a neighborhood loses at most the vertices outside S.
The real deficit q includes the vertex itself among the non-neighbors. -/
theorem restricted_degree_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (S : Finset V) (v : V) :
    (S.card : ℝ) ≤ (S.filter (G.Adj v)).card + q := by
  classical
  have hc := card_union_add_card_inter S (G.neighborFinset v)
  have hu := card_le_univ (s := S ∪ G.neighborFinset v)
  have heq : S ∩ G.neighborFinset v = S.filter (G.Adj v) := by
    ext x
    simp
  rw [heq] at hc
  have hc' : ((S ∪ G.neighborFinset v).card : ℝ) +
      (S.filter (G.Adj v)).card = S.card + G.degree v := by
    exact_mod_cast hc
  have hu' : ((S ∪ G.neighborFinset v).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast hu
  linarith [hdeg v]

/-- In a triangle-free set larger than q, each internal neighborhood has at
most q vertices. A neighbor exists by the lower bound and supplies a disjoint
neighborhood against which to count. -/
theorem triangle_free_internal_upper (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (S : Finset V) (hS : q < (S.card : ℝ))
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    {u : V} (hu : u ∈ S) : (S.filter (G.Adj u)).card ≤ q := by
  classical
  have hlo := restricted_degree_lower G q hdeg S u
  have hp : 0 < (S.filter (G.Adj u)).card := by
    have : (0 : ℝ) < (S.filter (G.Adj u)).card := by linarith
    exact_mod_cast this
  obtain ⟨v, hv⟩ := card_pos.mp hp
  obtain ⟨hvS, huv⟩ := mem_filter.mp hv
  have hd : Disjoint (S.filter (G.Adj u)) (S.filter (G.Adj v)) := by
    rw [disjoint_left]
    intro w huw hvw
    exact htri u hu v hvS w (mem_filter.mp huw).1 huv
      (mem_filter.mp huw).2 (mem_filter.mp hvw).2
  have hc := card_le_card (show
      S.filter (G.Adj u) ∪ S.filter (G.Adj v) ⊆ S from by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · exact (mem_filter.mp hw).1
    · exact (mem_filter.mp hw).1)
  rw [card_union_of_disjoint hd] at hc
  have hc' : ((S.filter (G.Adj u)).card : ℝ) +
      (S.filter (G.Adj v)).card ≤ S.card := by exact_mod_cast hc
  linarith [restricted_degree_lower G q hdeg S v]

/-- Triangle-freeness bounds both the set size and all ambient degrees on it. -/
theorem triangle_free_size_and_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (S : Finset V) (hS : q < (S.card : ℝ))
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    (S.card : ℝ) ≤ 2 * q ∧
      ∀ u ∈ S, (G.degree u : ℝ) ≤ Fintype.card V - S.card + q := by
  classical
  have hp : 0 < S.card := by
    have : (0 : ℝ) < S.card := by linarith
    exact_mod_cast this
  obtain ⟨u, hu⟩ := card_pos.mp hp
  constructor
  · linarith [restricted_degree_lower G q hdeg S u,
      triangle_free_internal_upper G q hdeg S hS htri hu]
  · intro v hv
    have hc := card_union_add_card_inter S (G.neighborFinset v)
    have hu' := card_le_univ (s := S ∪ G.neighborFinset v)
    have heq : S ∩ G.neighborFinset v = S.filter (G.Adj v) := by
      ext x
      simp
    rw [heq] at hc
    have hc' : ((S ∪ G.neighborFinset v).card : ℝ) +
        (S.filter (G.Adj v)).card = S.card + G.degree v := by
      exact_mod_cast hc
    have hu'' : ((S ∪ G.neighborFinset v).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hu'
    linarith [triangle_free_internal_upper G q hdeg S hS htri hv]

/-- A common neighborhood has at least n - 2q vertices, including when
the roots are not adjacent. -/
theorem common_link_size_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (u v : V) :
    (Fintype.card V : ℝ) - 2 * q ≤
      (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)).card := by
  classical
  have hc := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have hu := card_le_univ (s := G.neighborFinset u ∪ G.neighborFinset v)
  have heq : G.neighborFinset u ∩ G.neighborFinset v =
      univ.filter (fun x => G.Adj u x ∧ G.Adj v x) := by
    ext x
    simp
  rw [heq] at hc
  have hc' : ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ) +
      (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)).card =
        G.degree u + G.degree v := by exact_mod_cast hc
  have hu' : ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ) ≤
      Fintype.card V := by exact_mod_cast hu
  linarith [hdeg u, hdeg v]

/-- If S is triangle-free and larger than q, each vertex in S misses at
most 2q-|S| vertices in its complement. -/
theorem triangle_free_cross_missing [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (S : Finset V) (hS : q < (S.card : ℝ))
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    {u : V} (hu : u ∈ S) :
    ((univ.filter (fun x => x ∉ S ∧ ¬ G.Adj u x)).card : ℝ) ≤
      2 * q - S.card := by
  classical
  have hfilter : (univ.filter (fun x => ¬ G.Adj u x)).filter (fun x => x ∈ S) =
      S.filter (fun x => ¬ G.Adj u x) := by
    ext x
    simp [and_comm]
  have hpartition :
      (univ.filter (fun x => ¬ G.Adj u x)).card =
      (S.filter (fun x => ¬ G.Adj u x)).card +
      (univ.filter (fun x => x ∉ S ∧ ¬ G.Adj u x)).card := by
    have := card_filter_add_card_filter_not
      (s := univ.filter (fun x => ¬ G.Adj u x)) (p := fun x => x ∈ S)
    rw [hfilter] at this
    simpa [filter_filter, and_left_comm, and_comm, and_assoc] using this.symm
  have hwhole := card_filter_add_card_filter_not (s := (univ : Finset V))
    (p := G.Adj u)
  have hinside := card_filter_add_card_filter_not (s := S) (p := G.Adj u)
  have heq : univ.filter (G.Adj u) = G.neighborFinset u := by ext x; simp
  rw [heq] at hwhole
  have hp' : ((univ.filter (fun x => ¬ G.Adj u x)).card : ℝ) =
      (S.filter (fun x => ¬ G.Adj u x)).card +
      (univ.filter (fun x => x ∉ S ∧ ¬ G.Adj u x)).card := by
    exact_mod_cast hpartition
  have hw' : (G.degree u : ℝ) +
      (univ.filter (fun x => ¬ G.Adj u x)).card = Fintype.card V := by
    exact_mod_cast hwhole
  have hi' : ((S.filter (G.Adj u)).card : ℝ) +
      (S.filter (fun x => ¬ G.Adj u x)).card = S.card := by
    exact_mod_cast hinside
  linarith [hdeg u, triangle_free_internal_upper G q hdeg S hS htri hu]

end PartitionedTriangleAbsorption.TriangleFreeCoreStage260

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Construct the balanced link and its small exceptional set, rather than
assuming a connected transport core. Connectivity remains a later obligation. -/

section

namespace PartitionedTriangleAbsorption.TriangleFreeCoreStage260

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The dense triangle-free common link has size between n-2q and 2q.
Its vertices have ambient degree at most 3q and miss at most 4q-n vertices
in the complement. This is the geometric source of the exceptional-set bound. -/
theorem triangle_free_link_geometry (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (hdense : 3 * q < Fintype.card V) (u v : V)
    (htri : ∀ x ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ y ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ z ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
    (Fintype.card V : ℝ) - 2 * q ≤ S.card ∧ (S.card : ℝ) ≤ 2 * q ∧
      ∀ s ∈ S, (G.degree s : ℝ) ≤ 3 * q ∧
        ((univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x)).card : ℝ) ≤
          4 * q - Fintype.card V := by
  dsimp (config := { failIfUnchanged := false }) only
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  have hlo : (Fintype.card V : ℝ) - 2 * q ≤ S.card :=
    common_link_size_lower G q hdeg u v
  have hS : q < (S.card : ℝ) := by linarith
  obtain ⟨hup, hd⟩ := triangle_free_size_and_degree G q hq hdeg S hS htri
  refine ⟨hlo, hup, ?_⟩
  intro s hs
  constructor
  · linarith [hd s hs]
  · linarith [triangle_free_cross_missing G q hdeg S hS htri hs]

/-- Double-count missing physical adjacencies. B is selected explicitly by
the threshold t in the complement of S; no size hypothesis on B is assumed. -/
theorem exceptional_set_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (t d : ℝ)
    (hmiss : ∀ s ∈ S,
      ((univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x)).card : ℝ) ≤ d) :
    let B := univ.filter (fun x => x ∉ S ∧
      t < ((S.filter (fun s => ¬ G.Adj x s)).card : ℝ))
    (B.card : ℝ) * t ≤ S.card * d := by
  classical
  dsimp (config := { failIfUnchanged := false }) only
  let B := univ.filter (fun x => x ∉ S ∧
    t < ((S.filter (fun s => ¬ G.Adj x s)).card : ℝ))
  have hcount := card_nsmul_le_card_nsmul
    (r := fun x s : V => ¬ G.Adj x s) (s := B) (t := S)
    (m := t) (n := d) (fun x hx => le_of_lt (mem_filter.mp hx).2.2)
    (fun s hs => show ((B.filter (fun x => ¬ G.Adj x s)).card : ℝ) ≤ d from by
      have hsub : B.filter (fun x => ¬ G.Adj x s) ⊆
          univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x) := by
        intro x hx
        obtain ⟨hxB, hxs⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hxB).2.1,
          fun h => hxs h.symm⟩
      have hc : ((B.filter (fun x => ¬ G.Adj x s)).card : ℝ) ≤
          (univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x)).card := by
        exact_mod_cast card_le_card hsub
      exact hc.trans (hmiss s hs))
  simpa only [nsmul_eq_mul] using hcount

omit [DecidableEq V] in
/-- Two disjoint triangle-free sets with controlled complements force many
low-degree vertices in the actual graph. This is the degree-population half
of the non-extremality contradiction, not a replacement definition of it. -/
theorem triangle_free_pair_low_degree_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (S J : Finset V) (hdis : Disjoint S J)
    (hS : q < (S.card : ℝ)) (hJ : q < (J.card : ℝ))
    (htriS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (htriJ : ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (D : ℝ) (hDS : (Fintype.card V : ℝ) - S.card + q ≤ D)
    (hDJ : (Fintype.card V : ℝ) - J.card + q ≤ D) :
    S.card + J.card ≤ (univ.filter (fun v => (G.degree v : ℝ) ≤ D)).card := by
  classical
  obtain ⟨_, hdS⟩ := triangle_free_size_and_degree G q hq hdeg S hS htriS
  obtain ⟨_, hdJ⟩ := triangle_free_size_and_degree G q hq hdeg J hJ htriJ
  have hsub : S ∪ J ⊆ univ.filter (fun v => (G.degree v : ℝ) ≤ D) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ v, ?_⟩
    rcases mem_union.mp hv with hv | hv
    · exact (hdS v hv).trans hDS
    · exact (hdJ v hv).trans hDJ
  simpa only [card_union_of_disjoint hdis] using card_le_card hsub

omit [DecidableEq V] in
/-- A triangle is forced in the surviving complementary set if the two
triangle-free pieces would account for too many low-degree vertices. -/
theorem triangle_in_survivor_of_low_degree_obstruction
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (S J : Finset V) (hdis : Disjoint S J)
    (hS : q < (S.card : ℝ)) (hJ : q < (J.card : ℝ))
    (htriS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (D : ℝ) (hDS : (Fintype.card V : ℝ) - S.card + q ≤ D)
    (hDJ : (Fintype.card V : ℝ) - J.card + q ≤ D)
    (hcount : (univ.filter (fun v => (G.degree v : ℝ) ≤ D)).card <
      S.card + J.card) :
    ∃ x ∈ J, ∃ y ∈ J, ∃ z ∈ J, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  classical
  by_contra hno
  have htriJ : ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z := by
    intro x hx y hy z hz hxy hxz hyz
    exact hno ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
  have := triangle_free_pair_low_degree_count G q hq hdeg S J hdis hS hJ
    htriS htriJ D hDS hDJ
  omega

end PartitionedTriangleAbsorption.TriangleFreeCoreStage260

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! The large cut supplied by a triangle-free link and the exact
degree-population/cut contradiction used by NW extremality.
The cut expression is the defining expression of NashWilliams18.cutSize;
no alternative extremality or cut structure is introduced here.
The ordered-pair injection follows NW18/Sampling/Glue.lean. -/

section

namespace PartitionedTriangleAbsorption.TriangleFreeCoreStage260

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Count crossing edges from their unique endpoint in S. -/
theorem cross_degree_sum_le_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (∑ x ∈ S, ((univ.filter (fun y => G.Adj x y ∧ y ∉ S)).card : ℝ)) ≤
      ((G.edgeFinset.filter
        (fun e => ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S)).card : ℝ) := by
  classical
  have hsum : (∑ x, ∑ y, if G.Adj x y ∧ x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) =
      ((univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S)).card : ℝ) := by
    rw [card_filter]
    push_cast
    rw [← univ_product_univ, sum_product]
  have hpairs :
      ((univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S)).card : ℝ) ≤
      ((G.edgeFinset.filter
        (fun e => ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S)).card : ℝ) := by
    exact_mod_cast card_le_card_of_injOn (fun p : V × V => s(p.1, p.2)) (by
      intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp
      simp only [coe_filter, Set.mem_setOf_eq, SimpleGraph.mem_edgeFinset]
      exact ⟨hp.1, p.1, p.2, rfl, hp.2.1, hp.2.2⟩) (by
      intro p hp q hq h
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp hq
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ hp.2.1) hq.2.2)
  have hrow : ∀ x, (∑ y, if G.Adj x y ∧ x ∈ S ∧ y ∉ S then (1 : ℝ) else 0) =
      if x ∈ S then ((univ.filter (fun y => G.Adj x y ∧ y ∉ S)).card : ℝ) else 0 := by
    intro x
    split_ifs with hx
    · rw [card_filter]; push_cast; simp [hx]
    · simp [hx]
  rw [← hsum, sum_congr rfl (fun x _ => hrow x), sum_ite_mem, univ_inter] at hpairs
  exact hpairs

/-- Every vertex of a triangle-free set larger than q sends at least n-2q
edges outside it. This gives a cut bound without a separate missing-edge
error estimate. -/
theorem triangle_free_cut_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (S : Finset V) (hS : q < (S.card : ℝ))
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    (S.card : ℝ) * (Fintype.card V - 2 * q) ≤
      ((G.edgeFinset.filter
        (fun e => ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S)).card : ℝ) := by
  classical
  have hlower : ∀ x ∈ S, (Fintype.card V : ℝ) - 2 * q ≤
      (univ.filter (fun y => G.Adj x y ∧ y ∉ S)).card := by
    intro x hx
    have hc := card_filter_add_card_filter_not (s := G.neighborFinset x)
      (p := fun y => y ∈ S)
    have h1 : (G.neighborFinset x).filter (fun y => y ∈ S) = S.filter (G.Adj x) := by
      ext y
      simp [and_comm]
    have h2 : (G.neighborFinset x).filter (fun y => y ∉ S) =
        univ.filter (fun y => G.Adj x y ∧ y ∉ S) := by ext y; simp
    rw [h1, h2] at hc
    have hc' : ((S.filter (G.Adj x)).card : ℝ) +
        (univ.filter (fun y => G.Adj x y ∧ y ∉ S)).card = G.degree x := by
      exact_mod_cast hc
    linarith [hdeg x, triangle_free_internal_upper G q hdeg S hS htri hx]
  have hs := sum_le_sum hlower
  simp only [sum_const, nsmul_eq_mul] at hs
  exact hs.trans (cross_degree_sum_le_cut G S)

/-- A triangle-free common link forces a large cut in the original graph. -/
theorem triangle_free_link_cut_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (hdense : 3 * q < Fintype.card V) (u v : V)
    (htri : ∀ x ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ y ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ z ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
    ((Fintype.card V : ℝ) - 2 * q) ^ 2 ≤
      ((G.edgeFinset.filter
        (fun e => ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S)).card : ℝ) := by
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  have hlo : (Fintype.card V : ℝ) - 2 * q ≤ S.card :=
    common_link_size_lower G q hdeg u v
  have hS : q < (S.card : ℝ) := by linarith
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) - 2 * q := by linarith
  have hm := mul_le_mul_of_nonneg_right hlo hnonneg
  have hcut := triangle_free_cut_lower G q hdeg S hS htri
  dsimp (config := { failIfUnchanged := false }) only
  nlinarith

/-- Exact use of the NW extremality predicate, expanded in place to avoid
importing the external project's incompatible toolchain. Once the surviving
set J is large enough, non-extremality forces a physical triangle in J.
The hypotheses on J are numeric size bounds, not a triangle or connectivity
oracle. The cut required for the contradiction is constructed above. -/
theorem triangle_in_survivor_of_nonextremal
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (hdense : 3 * q < Fintype.card V) (u v : V)
    (htri : ∀ x ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ y ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ z ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hnot : ¬ ((1 - a) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun e => ∃ x y, e = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ)))
    (hcut : (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
      ((Fintype.card V : ℝ) - 2 * q) ^ 2)
    (J : Finset V)
    (hdis : Disjoint (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)) J)
    (hJ : q < (J.card : ℝ))
    (hDS : 3 * q ≤ (3 / 4 + a) * Fintype.card V)
    (hDJ : (Fintype.card V : ℝ) - J.card + q ≤
      (3 / 4 + a) * Fintype.card V)
    (hcover : (1 - a) * Fintype.card V ≤
      ((univ.filter (fun x => G.Adj u x ∧ G.Adj v x)).card : ℝ) + J.card) :
    ∃ x ∈ J, ∃ y ∈ J, ∃ z ∈ J, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  classical
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  have hlo : (Fintype.card V : ℝ) - 2 * q ≤ S.card :=
    common_link_size_lower G q hdeg u v
  have hS : q < (S.card : ℝ) := by linarith
  have hDS' : (Fintype.card V : ℝ) - S.card + q ≤
      (3 / 4 + a) * Fintype.card V := by linarith
  have hphysicalcut := triangle_free_link_cut_lower G q hq hdeg hdense u v htri
  apply triangle_in_survivor_of_low_degree_obstruction G q hq hdeg S J hdis
    hS hJ htri ((3 / 4 + a) * Fintype.card V) hDS' hDJ
  by_contra hn
  have hcount : S.card + J.card ≤
      (univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card := by omega
  have hcount' : (S.card : ℝ) + J.card ≤
      (univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card := by exact_mod_cast hcount
  exact hnot ⟨hcover.trans hcount', S, hcut.trans hphysicalcut⟩

/-- Producer form: delete at most d vertices from the complement of the
triangle-free link. The numerical margins and non-extremality then construct
a triangle in the remaining J; its cardinality is not assumed separately. -/
theorem triangle_in_survivor_of_small_deletion
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a q d : ℝ) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (hdense : 3 * q + d < Fintype.card V) (u v : V)
    (htri : ∀ x ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ y ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ z ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hnot : ¬ ((1 - a) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun e => ∃ x y, e = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ)))
    (hcut : (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
      ((Fintype.card V : ℝ) - 2 * q) ^ 2)
    (hlow : 3 * q + d ≤ (3 / 4 + a) * Fintype.card V)
    (hcover : d ≤ a * Fintype.card V)
    (J : Finset V)
    (hdis : Disjoint (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)) J)
    (hremoved : ((univ \ ((univ.filter (fun x => G.Adj u x ∧ G.Adj v x)) ∪ J)).card : ℝ) ≤ d) :
    ∃ x ∈ J, ∃ y ∈ J, ∃ z ∈ J, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  classical
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  have hdense' : 3 * q < Fintype.card V := by linarith
  obtain ⟨_, hsize, _⟩ := triangle_free_link_geometry G q hq hdeg hdense' u v htri
  have hpartition := card_sdiff_add_card_eq_card (s := S ∪ J)
    (t := (univ : Finset V)) (subset_univ _)
  rw [card_union_of_disjoint hdis] at hpartition
  have hpartition' : ((univ \ (S ∪ J)).card : ℝ) + (S.card + J.card) =
      Fintype.card V := by exact_mod_cast hpartition
  apply triangle_in_survivor_of_nonextremal G a q hq hdeg hdense' u v htri
    hnot hcut J hdis
  · change (S.card : ℝ) ≤ 2 * q at hsize
    linarith
  · linarith
  · change (S.card : ℝ) ≤ 2 * q at hsize
    linarith
  · change (1 - a) * Fintype.card V ≤ (S.card : ℝ) + J.card
    nlinarith

end PartitionedTriangleAbsorption.TriangleFreeCoreStage260

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Ingredients only: numerical margins and a triangle-free link bound.
The connectivity theorem for the opposite-edge graph is not asserted here. -/

section

namespace PartitionedTriangleAbsorption.RobustTransportMarginsStage258

open Finset

theorem parameter_bounds (a e b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsmall : 1000000 * e ≤ a * a) (hb : a * b = 400 * e) :
    e ≤ 1 / 1000000 ∧ b ≤ a / 2500 := by
  have haa : a * a ≤ a := by nlinarith
  have he1 : e ≤ 1 / 1000000 := by nlinarith
  have hb1 : b ≤ a / 2500 := by
    by_contra hn
    have hpos : 0 < a * (b - a / 2500) := mul_pos ha (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith
  exact ⟨he1, hb1⟩

theorem transport_margins (a e b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsmall : 1000000 * e ≤ a * a) (hb : a * b = 400 * e) :
    32 * e ≤ a ∧ b + 7 * e ≤ a ∧
    (1 / 2 - 6 * e - b > 3 * (1 / 4 + e) / 2) ∧
    (1 / 4 - 7 * e - b ≥ 1 / 5) ∧
    (1 / 4 - 3 * e - 17 * a / 100 > 0) ∧
    (1 / 4 - 11 * e - b > 0) := by
  obtain ⟨he1, hb1⟩ := parameter_bounds a e b ha ha1 hsmall hb
  have haa : a * a ≤ a := by nlinarith
  have he2 : 1000000 * e ≤ a := hsmall.trans haa
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem opposite_degree_margin (e : ℝ) (he1 : e ≤ 1 / 1000000) :
    (1 / 2 - 2 * e) * (1 / 4 - 3 * e) / 2 ≥ 1 / 20 := by
  nlinarith [sq_nonneg e]

/-- Two adjacent vertices in a triangle-free induced subgraph have disjoint
neighborhoods. A lower bound at one endpoint bounds the other's degree. -/
theorem triangle_free_neighbor_upper {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (huv : G.Adj u v)
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (q : ℕ) (hdeg : S.card ≤ (S.filter (G.Adj v)).card + q) :
    (S.filter (G.Adj u)).card ≤ q := by
  classical
  have hd : Disjoint (S.filter (G.Adj u)) (S.filter (G.Adj v)) := by
    rw [disjoint_left]
    intro w huw hvw
    exact htri u hu v hv w (mem_filter.mp huw).1 huv
      (mem_filter.mp huw).2 (mem_filter.mp hvw).2
  have hsub : S.filter (G.Adj u) ∪ S.filter (G.Adj v) ⊆ S := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · exact (mem_filter.mp hw).1
    · exact (mem_filter.mp hw).1
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd] at hc
  omega

/-- Cost after the robust parity filling and transport, assuming their bounds. -/
theorem robust_certificate_budget (m t h k : ℕ)
    (ht : t ≤ 29 * m) (hh : h ≤ 44 * m) (hk : 3 * k ≤ h) :
    t + 120 * h + 2 * k ≤ 5400 * m := by
  omega

end PartitionedTriangleAbsorption.RobustTransportMarginsStage258

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Scaled margins for the actual complementary remainders of Stage258. -/

section

namespace PartitionedTriangleAbsorption.GoodRemaindersStage261

open RobustTransportMarginsStage258

/-- All numerical inputs of the small-deletion triangle producer follow
from the original hierarchy, with q=(1/4+e)n and d=(b+4e)n. -/
theorem scaled_remainder_margins (a e b n : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e) (hn : 0 < n)
    (hsmall : 1000000 * e ≤ a * a) (hb : a * b = 400 * e) :
    0 ≤ b ∧ 0 ≤ (1 / 4 + e) * n ∧ 0 ≤ (b + 4 * e) * n ∧
    3 * ((1 / 4 + e) * n) + (b + 4 * e) * n < n ∧
    3 * ((1 / 4 + e) * n) + (b + 4 * e) * n ≤ (3 / 4 + a) * n ∧
    (b + 4 * e) * n ≤ a * n ∧
    (1 - a) * n ^ 2 / 4 ≤ (n - 2 * ((1 / 4 + e) * n)) ^ 2 := by
  have hb0 : 0 ≤ b := by nlinarith
  obtain ⟨he32, hlow, _, hdense, _, _⟩ := transport_margins a e b ha ha1 hsmall hb
  have hdense' := mul_le_mul_of_nonneg_right hdense hn.le
  have hlow' := mul_le_mul_of_nonneg_right hlow hn.le
  have hen := mul_nonneg he hn.le
  have hcover := mul_le_mul_of_nonneg_right (show b + 4 * e ≤ a by linarith) hn.le
  refine ⟨hb0, mul_nonneg (by linarith) hn.le,
    mul_nonneg (by linarith) hn.le, ?_, ?_, hcover, ?_⟩
  · nlinarith
  · nlinarith
  · have hc : (1 - a) / 4 ≤ (1 / 2 - 2 * e) ^ 2 := by
      nlinarith [sq_nonneg e]
    calc
      (1 - a) * n ^ 2 / 4 = ((1 - a) / 4) * n ^ 2 := by ring
      _ ≤ (1 / 2 - 2 * e) ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg n)
      _ = (n - 2 * ((1 / 4 + e) * n)) ^ 2 := by ring

/-- Cancel the positive threshold an/100 in the double-counting estimate. -/
theorem exceptional_budget (a e b n s k : ℝ)
    (ha : 0 < a) (hn : 0 < n) (he : 0 ≤ e)
    (hb : a * b = 400 * e) (hs : s ≤ n)
    (hk : k * (a * n / 100) ≤ s * (4 * e * n)) : k ≤ b * n := by
  have ht : 0 < a * n / 100 := div_pos (mul_pos ha hn) (by norm_num)
  have hsn := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 4 * e * n from mul_nonneg (by linarith) hn.le)
  have heq : (b * n) * (a * n / 100) = n * (4 * e * n) := by
    calc
      (b * n) * (a * n / 100) = (a * b) * n ^ 2 / 100 := by ring
      _ = n * (4 * e * n) := by rw [hb]; ring
  exact le_of_mul_le_mul_right (hk.trans (hsn.trans_eq heq.symm)) ht

end PartitionedTriangleAbsorption.GoodRemaindersStage261

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Quantitative paths within components of dense finite graphs.
No connectedness of the whole graph is assumed. Closed neighborhoods at
positions 0,3,... of a shortest walk are disjoint, by their distances from
the initial vertex. -/

section

namespace PartitionedTriangleAbsorption.GoodRemaindersStage261

open Finset SimpleGraph

/-- Minimum closed-neighborhood size bounds every finite graph distance.
The hypothesis is integral, so no rounding of a real density is needed. -/
theorem reachable_short_walk {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ x, Fintype.card V < k * (G.degree x + 1))
    {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length < 3 * k := by
  classical
  obtain ⟨p, hpPath, hp⟩ := hr.exists_path_of_dist
  refine ⟨p, hpPath, ?_⟩
  by_contra hlong
  have hlong' : 3 * k ≤ p.length := by omega
  let center (i : Fin (k + 1)) := p.getVert (3 * i.val)
  let C (i : Fin (k + 1)) := insert (center i) (G.neighborFinset (center i))
  have hd (i : Fin (k + 1)) : G.dist u (center i) = 3 * i.val := by
    have ht := length_eq_dist_of_subwalk hp (p.isSubwalk_take (3 * i.val))
    rw [Walk.take_length, inf_eq_left.mpr (by omega)] at ht
    exact ht.symm
  have hclose (i : Fin (k + 1)) (x : V) (hx : x ∈ C i) :
      3 * i.val ≤ G.dist u x + 1 ∧ G.dist u x ≤ 3 * i.val + 1 := by
    rcases mem_insert.mp hx with hx | hx
    · rw [hx, hd]
      omega
    · have ha : G.Adj (center i) x := (G.mem_neighborFinset _ _).mp hx
      have hh := ha.diff_dist_adj (u := u)
      rw [hd] at hh
      omega
  have hdis : (↑(univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))).PairwiseDisjoint C := by
    intro i _ j _ hij
    change Disjoint (C i) (C j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hi := hclose i x hxi
    have hj := hclose j x hxj
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  have hc := card_le_univ (s := (univ : Finset (Fin (k + 1))).biUnion C)
  rw [card_biUnion hdis] at hc
  have hcard (i : Fin (k + 1)) : (C i).card = G.degree (center i) + 1 := by
    simp [C]
  have hbound (i : Fin (k + 1)) : Fintype.card V + 1 ≤ k * (C i).card := by
    rw [hcard]
    exact Nat.succ_le_of_lt (hdeg (center i))
  have hsum := sum_le_sum (s := (univ : Finset (Fin (k + 1)))) (fun i _ => hbound i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum] at hsum
  have hmul := Nat.mul_le_mul_left k hc
  nlinarith

/-- In particular, degree at least one fifth of the order gives paths of
length at most fourteen inside each connected component. -/
theorem reachable_walk_le_fourteen {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, Fintype.card V ≤ 5 * G.degree x)
    {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.length ≤ 14 := by
  obtain ⟨p, hp, hlen⟩ := reachable_short_walk G 5 (fun x => by have := hdeg x; omega) hr
  exact ⟨p, hp, by omega⟩

end PartitionedTriangleAbsorption.GoodRemaindersStage261

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! # Triangles in the components of a dense graph

This is the component step in robust opposite-edge transport. It works with
Mathlib reachability and does not assume connectedness of the host.
-/

section

namespace PartitionedTriangleAbsorption.RobustComponentsStage259

open Finset

/-- Above relative minimum degree one third, the presence of a triangle
forces every connected component to contain a triangle. -/
theorem triangle_in_each_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, Fintype.card V < 3 * G.degree v)
    (htri : ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) (v : V) :
    ∃ a b c, G.Reachable v a ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  classical
  by_contra hno
  have hvdeg := hdeg v
  change Fintype.card V < 3 * (G.neighborFinset v).card at hvdeg
  have hvpos : 0 < (G.neighborFinset v).card := by omega
  obtain ⟨y, hy⟩ := card_pos.mp hvpos
  have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
  have hxy : Disjoint (G.neighborFinset v) (G.neighborFinset y) := by
    rw [disjoint_left]
    intro w hwv hwy
    exact hno ⟨v, y, w, .refl v, hvy,
      (G.mem_neighborFinset v w).mp hwv, (G.mem_neighborFinset y w).mp hwy⟩
  have hall : ∀ z, G.Reachable v z := by
    intro z
    by_contra hnz
    have hvz : Disjoint (G.neighborFinset v) (G.neighborFinset z) := by
      rw [disjoint_left]
      intro w hwv hwz
      exact hnz (((G.mem_neighborFinset v w).mp hwv).reachable.trans
        ((G.mem_neighborFinset z w).mp hwz).symm.reachable)
    have hyz : Disjoint (G.neighborFinset y) (G.neighborFinset z) := by
      rw [disjoint_left]
      intro w hwy hwz
      exact hnz (hvy.reachable.trans
        (((G.mem_neighborFinset y w).mp hwy).reachable.trans
          ((G.mem_neighborFinset z w).mp hwz).symm.reachable))
    have hc := card_le_univ
      (s := (G.neighborFinset v ∪ G.neighborFinset y) ∪ G.neighborFinset z)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hvz, hyz⟩),
      card_union_of_disjoint hxy] at hc
    have hydeg := hdeg y
    have hzdeg := hdeg z
    change Fintype.card V < 3 * (G.neighborFinset y).card at hydeg
    change Fintype.card V < 3 * (G.neighborFinset z).card at hzdeg
    omega
  obtain ⟨a, b, c, hab, hac, hbc⟩ := htri
  exact hno ⟨a, b, c, hall a, hab, hac, hbc⟩

end PartitionedTriangleAbsorption.RobustComponentsStage259

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Bridge the physical finite-set triangle producer to paths in Mathlib's
induced graph. A triangle somewhere is enough: the degree bound forces a
triangle in each component, and the selected path has length at most 14. -/

section

namespace PartitionedTriangleAbsorption.GoodRemaindersStage261

open Finset TriangleFreeCoreStage260

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Finset neighborhood counts agree exactly with induced-graph degrees. -/
theorem induced_degree_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Finset V) (x : (↑J : Set V)) :
    (G.induce (↑J : Set V)).degree x = (J.filter (G.Adj x.val)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun y _ => y.val) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨y.property,
      ((G.induce (↑J : Set V)).mem_neighborFinset x y).mp hy⟩
  · intro y _ z _ hyz
    exact Subtype.ext hyz
  · intro y hy
    obtain ⟨hyJ, hxy⟩ := mem_filter.mp hy
    exact ⟨⟨y, hyJ⟩, ((G.induce (↑J : Set V)).mem_neighborFinset x ⟨y, hyJ⟩).mpr hxy, rfl⟩

/-- In every component of a large induced remainder, construct a short path
to a physical triangle. All path vertices lie in J by their subtype. -/
theorem induced_short_path_to_triangle (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (J : Finset V) (hJ : 3 * q < 2 * (J.card : ℝ))
    (htri : ∃ x ∈ J, ∃ y ∈ J, ∃ z ∈ J, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)
    (w : (↑J : Set V)) :
    ∃ a b c : (↑J : Set V), ∃ p : (G.induce (↑J : Set V)).Walk w a,
      p.IsPath ∧ p.length ≤ 14 ∧ G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val := by
  classical
  let H := G.induce (↑J : Set V)
  have hcard : Fintype.card (↑J : Set V) = J.card := by simp
  have hdense (x : (↑J : Set V)) : Fintype.card (↑J : Set V) < 3 * H.degree x := by
    have hlower := restricted_degree_lower G q hdeg J x.val
    rw [← induced_degree_eq_filter G J x] at hlower
    have hc : (J.card : ℝ) < 3 * (H.degree x : ℝ) := by
      change (J.card : ℝ) ≤ H.degree x + q at hlower
      linarith
    rw [hcard]
    exact_mod_cast hc
  have htri' : ∃ a b c : (↑J : Set V), H.Adj a b ∧ H.Adj a c ∧ H.Adj b c := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := htri
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, hxy, hxz, hyz⟩
  obtain ⟨a, b, c, hr, hab, hac, hbc⟩ :=
    RobustComponentsStage259.triangle_in_each_component H hdense htri' w
  obtain ⟨p, hp, hlen⟩ := reachable_walk_le_fourteen H (fun x => by have := hdense x; omega) hr
  exact ⟨a, b, c, p, hp, hlen, hab, hac, hbc⟩

end PartitionedTriangleAbsorption.GoodRemaindersStage261

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Produce triangles in R_good and in R_good intersect N(s), from the
original non-extremality and degree assumptions. The exceptional set is
defined by missing-neighbor counts; it is not supplied by an oracle. -/

section

namespace PartitionedTriangleAbsorption.GoodRemaindersStage261

open Finset TriangleFreeCoreStage260

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting B and then restricting to N(s) costs at most |B| plus the
number of non-neighbors of s outside S. This counts actual deleted vertices. -/
theorem good_remainder_deletion_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (S B : Finset V) (s : V) :
    let R := univ \ (S ∪ B)
    Disjoint S R ∧
    (univ \ (S ∪ R)).card ≤ B.card ∧
    Disjoint S (R.filter (G.Adj s)) ∧
    (univ \ (S ∪ R.filter (G.Adj s))).card ≤
      B.card + (univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x)).card := by
  classical
  let R := univ \ (S ∪ B)
  have hdis : Disjoint S R := by
    rw [disjoint_left]
    intro x hxS hxR
    exact (mem_sdiff.mp hxR).2 (mem_union_left B hxS)
  have hsub : univ \ (S ∪ R) ⊆ B := by
    intro x hx
    have hn := (mem_sdiff.mp hx).2
    by_contra hxB
    have hxS : x ∉ S := fun h => hn (mem_union_left R h)
    exact hn (mem_union_right S (mem_sdiff.mpr ⟨mem_univ x, by simp [hxS, hxB]⟩))
  have hsub' : univ \ (S ∪ R.filter (G.Adj s)) ⊆
      B ∪ univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x) := by
    intro x hx
    have hn := (mem_sdiff.mp hx).2
    by_cases hxB : x ∈ B
    · exact mem_union_left _ hxB
    · have hxS : x ∉ S := fun h => hn (mem_union_left _ h)
      have hxR : x ∈ R := mem_sdiff.mpr ⟨mem_univ x, by simp [hxS, hxB]⟩
      refine mem_union_right B (mem_filter.mpr ⟨mem_univ x, hxS, ?_⟩)
      intro hadj
      exact hn (mem_union_right S (mem_filter.mpr ⟨hxR, hadj⟩))
  refine ⟨hdis, card_le_card hsub, ?_, (card_le_card hsub').trans (card_union_le _ _)⟩
  exact hdis.mono_right (filter_subset _ _)

/-- The two complementary triangle producers required by the transport
proof, with every numerical premise discharged from the original hierarchy. -/
theorem good_remainders_have_triangles (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hn : 0 < Fintype.card V)
    (hsmall : 1000000 * e ≤ a * a) (hb : a * b = 400 * e)
    (hdeg : ∀ w, (Fintype.card V : ℝ) ≤ G.degree w + (1 / 4 + e) * Fintype.card V)
    (u v : V)
    (htri : ∀ x ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ y ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ z ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hnot : ¬ ((1 - a) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ))) :
    let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
    let B := univ.filter (fun x => x ∉ S ∧ a * Fintype.card V / 100 <
      ((S.filter (fun s => ¬ G.Adj x s)).card : ℝ))
    let R := univ \ (S ∪ B)
    (B.card : ℝ) ≤ b * Fintype.card V ∧
      (3 * ((1 / 4 + e) * Fintype.card V) < 2 * (R.card : ℝ) ∧
        (∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ∧
        ∀ w : (↑R : Set V), ∃ x y z : (↑R : Set V),
          ∃ p : (G.induce (↑R : Set V)).Walk w x,
            p.IsPath ∧ p.length ≤ 14 ∧ G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val) ∧
      ∀ s ∈ S,
        3 * ((1 / 4 + e) * Fintype.card V) < 2 * ((R.filter (G.Adj s)).card : ℝ) ∧
        (∃ x ∈ R.filter (G.Adj s), ∃ y ∈ R.filter (G.Adj s),
          ∃ z ∈ R.filter (G.Adj s), G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ∧
        ∀ w : (↑(R.filter (G.Adj s)) : Set V),
          ∃ x y z : (↑(R.filter (G.Adj s)) : Set V),
            ∃ p : (G.induce (↑(R.filter (G.Adj s)) : Set V)).Walk w x,
              p.IsPath ∧ p.length ≤ 14 ∧
                G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val := by
  classical
  let n : ℝ := Fintype.card V
  let q : ℝ := (1 / 4 + e) * n
  let d : ℝ := (b + 4 * e) * n
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  let B := univ.filter (fun x => x ∉ S ∧ a * n / 100 <
    ((S.filter (fun s => ¬ G.Adj x s)).card : ℝ))
  let R := univ \ (S ∪ B)
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  obtain ⟨_, hq, hd, hdense, hlow, hcover, hcut⟩ :=
    scaled_remainder_margins a e b n ha ha1 he hn' hsmall hb
  have hdense' : 3 * q < n := by dsimp [q]; linarith
  obtain ⟨_, hScard, hgeom⟩ := triangle_free_link_geometry G q hq hdeg hdense' u v htri
  have hmiss : ∀ s ∈ S,
      ((univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x)).card : ℝ) ≤ 4 * e * n := by
    intro s hs
    have := (hgeom s hs).2
    dsimp [q] at this
    dsimp [n]
    nlinarith
  have hB : (B.card : ℝ) ≤ b * n := by
    have hcount := exceptional_set_bound G S (a * n / 100) (4 * e * n) hmiss
    have hS : (S.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast card_le_univ (s := S)
    exact exceptional_budget a e b n S.card B.card ha hn' he hb hS hcount
  have hen : 0 ≤ e * n := mul_nonneg he hn'.le
  have hB' : (B.card : ℝ) ≤ d := by dsimp [d]; nlinarith
  have hget (J : Finset V) (hdis : Disjoint S J)
      (hremoved : ((univ \ (S ∪ J)).card : ℝ) ≤ d) :
      3 * q < 2 * (J.card : ℝ) ∧
        (∃ x ∈ J, ∃ y ∈ J, ∃ z ∈ J, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) ∧
        ∀ w : (↑J : Set V), ∃ x y z : (↑J : Set V),
          ∃ p : (G.induce (↑J : Set V)).Walk w x,
            p.IsPath ∧ p.length ≤ 14 ∧
              G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val := by
    have htriangle := triangle_in_survivor_of_small_deletion G a q d hq hd hdeg hdense u v
      htri hnot hcut hlow hcover J hdis hremoved
    have hc := card_sdiff_add_card_eq_card (s := S ∪ J) (t := (univ : Finset V)) (subset_univ _)
    rw [card_union_of_disjoint hdis] at hc
    have hc' : ((univ \ (S ∪ J)).card : ℝ) + ((S.card : ℝ) + J.card) = n := by
      dsimp [n]
      exact_mod_cast hc
    have hm := (RobustTransportMarginsStage258.transport_margins a e b ha ha1 hsmall hb).2.2.1
    have hm' := mul_lt_mul_of_pos_right hm hn'
    have hsize : 3 * q < 2 * (J.card : ℝ) := by
      change (S.card : ℝ) ≤ 2 * q at hScard
      dsimp [q, d] at *
      nlinarith
    exact ⟨hsize, htriangle, fun w => induced_short_path_to_triangle G q hdeg J hsize htriangle w⟩
  refine ⟨hB, ?_, ?_⟩
  · obtain ⟨hdis, hremoved, _, _⟩ := good_remainder_deletion_bounds G S B u
    exact hget R hdis ((by exact_mod_cast hremoved :
      ((univ \ (S ∪ R)).card : ℝ) ≤ B.card).trans hB')
  · intro s hs
    obtain ⟨_, _, hdis, hremoved⟩ := good_remainder_deletion_bounds G S B s
    apply hget (R.filter (G.Adj s)) hdis
    have hremoved' : ((univ \ (S ∪ R.filter (G.Adj s))).card : ℝ) ≤
        B.card + (univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x)).card := by
      exact_mod_cast hremoved
    have := hmiss s hs
    dsimp [d]
    nlinarith

end PartitionedTriangleAbsorption.GoodRemaindersStage261

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Choose one physical auxiliary for an entire bounded collection of good
roots. This does not replace the auxiliary at different steps of a walk. -/

section

namespace PartitionedTriangleAbsorption.GoodRemaindersStage261

open Finset TriangleFreeCoreStage260

variable {V : Type*} [Fintype V]

/-- A union bound on actual missing neighborhoods constructs one vertex
adjacent to s and to every root in Z. -/
theorem common_neighbor_of_bounded_missing (G : SimpleGraph V) [DecidableRel G.Adj]
    (S Z : Finset V) (q t : ℝ)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (hmiss : ∀ r ∈ Z, ((S.filter (fun x => ¬ G.Adj r x)).card : ℝ) ≤ t)
    (hmargin : q + Z.card * t < (S.card : ℝ)) (s : V) :
    ∃ x ∈ S, G.Adj s x ∧ ∀ r ∈ Z, G.Adj x r := by
  classical
  let U := Z.biUnion (fun r => S.filter (fun x => ¬ G.Adj r x))
  let A := S.filter (G.Adj s)
  have hU : (U.card : ℝ) ≤ Z.card * t := by
    have hcard : (U.card : ℝ) ≤ ∑ r ∈ Z, ((S.filter (fun x => ¬ G.Adj r x)).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := Z) (t := fun r => S.filter (fun x => ¬ G.Adj r x)))
    have hsum := sum_le_sum (fun r hr => hmiss r hr)
    simp only [sum_const, nsmul_eq_mul] at hsum
    exact hcard.trans hsum
  have hA := restricted_degree_lower G q hdeg S s
  have hc : (A.card : ℝ) ≤ (A \ U).card + U.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := A) (t := U))
  have hp : 0 < (A \ U).card := by
    have hp' : (0 : ℝ) < (A \ U).card := by
      change (S.card : ℝ) ≤ A.card + q at hA
      linarith
    exact_mod_cast hp'
  obtain ⟨x, hx⟩ := card_pos.mp hp
  obtain ⟨hxA, hxU⟩ := mem_sdiff.mp hx
  obtain ⟨hxS, hsx⟩ := mem_filter.mp hxA
  refine ⟨x, hxS, hsx, ?_⟩
  intro r hr
  by_contra hxr
  have hrx : ¬ G.Adj r x := fun h => hxr h.symm
  exact hxU (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hxS, hrx⟩⟩)

/-- The original hierarchy permits seventeen good roots simultaneously.
Only the common-link lower bound is needed here, not triangle-freeness. -/
theorem common_auxiliary_for_seventeen_roots (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (_he : 0 ≤ e)
    (hn : 0 < Fintype.card V) (hsmall : 1000000 * e ≤ a * a)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + (1 / 4 + e) * Fintype.card V)
    (u v : V) (Z : Finset V) (hZ : Z.card ≤ 17)
    (hmiss : ∀ r ∈ Z,
      (((univ.filter (fun x => G.Adj u x ∧ G.Adj v x)).filter
        (fun x => ¬ G.Adj r x)).card : ℝ) ≤ a * Fintype.card V / 100)
    (s : V) :
    ∃ x ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      G.Adj s x ∧ ∀ r ∈ Z, G.Adj x r := by
  classical
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  have he1 : e ≤ 1 / 1000000 := by nlinarith
  have hm : 0 < 1 / 4 - 3 * e - 17 * a / 100 := by linarith
  have hm' := mul_pos hm hn'
  have hz : (Z.card : ℝ) ≤ 17 := by exact_mod_cast hZ
  have ht : 0 ≤ a * n / 100 := div_nonneg (mul_nonneg ha.le hn'.le) (by norm_num)
  have hzt := mul_le_mul_of_nonneg_right hz ht
  have hS := common_link_size_lower G ((1 / 4 + e) * n) hdeg u v
  apply common_neighbor_of_bounded_missing G
    (univ.filter (fun x => G.Adj u x ∧ G.Adj v x)) Z
    ((1 / 4 + e) * n) (a * n / 100) hdeg hmiss
  · change n - 2 * ((1 / 4 + e) * n) ≤ _ at hS
    nlinarith

omit [Fintype V] in
/-- A walk of length at most 14 and a triangle at its endpoint use at most
17 vertices: the endpoint is already in the walk support. -/
theorem walk_triangle_support_bound [DecidableEq V] (G : SimpleGraph V) {w x : V}
    (p : G.Walk w x) (y z : V) (hlen : p.length ≤ 14) :
    (p.support.toFinset ∪ {x, y, z}).card ≤ 17 := by
  have hx : x ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have hsub : p.support.toFinset ∪ {x, y, z} ⊆ insert y (insert z p.support.toFinset) := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · exact mem_insert_of_mem (mem_insert_of_mem ha)
    · simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp [hx]
  have hcard := card_le_card hsub
  have hy := card_insert_le y (insert z p.support.toFinset)
  have hz := card_insert_le z p.support.toFinset
  have hp := List.toFinset_card_le p.support
  have hlength := p.length_support
  omega

end PartitionedTriangleAbsorption.GoodRemaindersStage261

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Construct a physical edge in the common link adjacent to every member
of a bounded set of good roots. The missing-degree inputs are discharged
from the same exceptional-set definition as the remainder producer. -/

section

namespace PartitionedTriangleAbsorption.GoodRemaindersStage261

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Good roots share a physical link edge; its first endpoint can also be
required to be adjacent to a prescribed vertex s. All roots use the same
two auxiliary vertices, and no unspecified common-neighbor oracle is used. -/
theorem good_roots_have_common_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hn : 0 < Fintype.card V) (hsmall : 1000000 * e ≤ a * a)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + (1 / 4 + e) * Fintype.card V)
    (u v s : V) (Z : Finset V) (hZ : Z.card ≤ 17) :
    let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
    let B := univ.filter (fun x => x ∉ S ∧ a * Fintype.card V / 100 <
      ((S.filter (fun r => ¬ G.Adj x r)).card : ℝ))
    Z ⊆ univ \ (S ∪ B) →
      ∃ x ∈ S, ∃ y ∈ S, G.Adj s x ∧ G.Adj x y ∧
        ∀ r ∈ Z, G.Adj x r ∧ G.Adj y r := by
  classical
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  let B := univ.filter (fun x => x ∉ S ∧ a * Fintype.card V / 100 <
    ((S.filter (fun r => ¬ G.Adj x r)).card : ℝ))
  change Z ⊆ univ \ (S ∪ B) → _
  intro hgood
  have hmiss : ∀ r ∈ Z, ((S.filter (fun x => ¬ G.Adj r x)).card : ℝ) ≤
      a * Fintype.card V / 100 := by
    intro r hr
    have hrSB : r ∉ S ∪ B := (mem_sdiff.mp (hgood hr)).2
    have hrS : r ∉ S := fun h => hrSB (mem_union_left B h)
    by_contra h
    have hrB : r ∈ B := mem_filter.mpr ⟨mem_univ r, hrS, lt_of_not_ge h⟩
    exact hrSB (mem_union_right S hrB)
  obtain ⟨x, hxS, hsx, hx⟩ :=
    common_auxiliary_for_seventeen_roots G a e ha ha1 he hn hsmall hdeg u v Z hZ hmiss s
  obtain ⟨y, hyS, hxy, hy⟩ :=
    common_auxiliary_for_seventeen_roots G a e ha ha1 he hn hsmall hdeg u v Z hZ hmiss x
  exact ⟨x, hxS, y, hyS, hsx, hxy, fun r hr => ⟨hx r hr, hy r hr⟩⟩

end PartitionedTriangleAbsorption.GoodRemaindersStage261

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! # Physical opposite-edge transport

The vertices are actual unordered edges, not arbitrary pairs. Adjacency is
exactly opposition inside a physical K4. Both spokes propagate along a walk
in a common link; no universal neighbor of the entire host is assumed.
-/

section

namespace PartitionedTriangleAbsorption.OppositeEdgeTransportStage259

open Finset

variable {V : Type*} [DecidableEq V]

/-- The opposite-edge graph on the real edges of G. -/
def oppositeEdgeGraph (G : SimpleGraph V) : SimpleGraph G.edgeSet where
  Adj e f := Disjoint e.val.toFinset f.val.toFinset ∧
    ∀ x ∈ e.val.toFinset, ∀ y ∈ f.val.toFinset, G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun _ hx _ hy => (h.2 _ hy _ hx).symm⟩⟩
  loopless := ⟨fun e h => Finset.ne_empty_of_mem (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e.val))
    (disjoint_self.mp h.1)⟩

/-- The actual unordered edge associated to an adjacency proof. -/
def edge (G : SimpleGraph V) {u v : V} (h : G.Adj u v) : G.edgeSet :=
  ⟨s(u, v), h⟩

/-- The four cross-adjacencies certify that two physical edges are opposite. -/
theorem opposite_adj (G : SimpleGraph V) {u v a b : V}
    (huv : G.Adj u v) (hab : G.Adj a b)
    (hua : G.Adj u a) (hub : G.Adj u b) (hva : G.Adj v a) (hvb : G.Adj v b) :
    (oppositeEdgeGraph G).Adj (edge G huv) (edge G hab) := by
  have hc : ∀ x ∈ (edge G huv).val.toFinset,
      ∀ y ∈ (edge G hab).val.toFinset, G.Adj x y := by
    intro x hx y hy
    simp only [edge, Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption
  refine ⟨?_, hc⟩
  rw [disjoint_left]
  intro x hx hy
  exact G.irrefl (hc x hx x hy)

/-- Propagate both spokes from a to b along the common link of an edge uv. -/
theorem propagate_spokes (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    {a b : G.commonNeighbors u v}
    (hp : (G.induce (G.commonNeighbors u v)).Reachable a b) (e : G.edgeSet)
    (ha : (oppositeEdgeGraph G).Reachable e (edge G a.property.1))
    (ha' : (oppositeEdgeGraph G).Reachable e (edge G a.property.2)) :
    (oppositeEdgeGraph G).Reachable e (edge G b.property.1) ∧
      (oppositeEdgeGraph G).Reachable e (edge G b.property.2) := by
  obtain ⟨p⟩ := hp
  induction p with
  | nil => exact ⟨ha, ha'⟩
  | @cons x y z hxy p ih =>
    apply ih
    · exact ha'.trans (opposite_adj G x.property.2 y.property.1
        huv.symm y.property.2 x.property.1.symm hxy).reachable
    · exact ha.trans (opposite_adj G x.property.1 y.property.2
        huv y.property.1 x.property.2.symm hxy).reachable

end PartitionedTriangleAbsorption.OppositeEdgeTransportStage259

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Any two edges inside the good remainder have a common opposite edge.
The two physical K4s are produced from the missing-neighbor estimates. -/

section

namespace PartitionedTriangleAbsorption.GoodRemaindersStage261

open Finset OppositeEdgeTransportStage259

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The opposite-edge distance between two good-remainder edges is at most
two. No triangle or connectivity assumption on that remainder is required. -/
theorem good_edges_have_common_opposite (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hn : 0 < Fintype.card V) (hsmall : 1000000 * e ≤ a * a)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + (1 / 4 + e) * Fintype.card V)
    (u v p q r t : V) (hpq : G.Adj p q) (hrt : G.Adj r t) :
    let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
    let B := univ.filter (fun x => x ∉ S ∧ a * Fintype.card V / 100 <
      ((S.filter (fun y => ¬ G.Adj x y)).card : ℝ))
    let R := univ \ (S ∪ B)
    p ∈ R → q ∈ R → r ∈ R → t ∈ R →
      ∃ f : G.edgeSet,
        (oppositeEdgeGraph G).Adj (edge G hpq) f ∧
        (oppositeEdgeGraph G).Adj f (edge G hrt) := by
  classical
  intro S B R hp hq hr ht
  have hcard : ({p, q, r, t} : Finset V).card ≤ 17 := by
    have h1 := card_insert_le p ({q, r, t} : Finset V)
    have h2 := card_insert_le q ({r, t} : Finset V)
    have h3 := card_insert_le r ({t} : Finset V)
    simp only [card_singleton] at h3
    omega
  have hgood : ({p, q, r, t} : Finset V) ⊆ R := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨x, _, y, _, _, hxy, hall⟩ :=
    good_roots_have_common_edge G a e ha ha1 he hn hsmall hdeg u v u
      {p, q, r, t} hcard hgood
  have hpx := hall p (by simp)
  have hqx := hall q (by simp)
  have hrx := hall r (by simp)
  have htx := hall t (by simp)
  exact ⟨edge G hxy,
    opposite_adj G hpq hxy hpx.1.symm hpx.2.symm hqx.1.symm hqx.2.symm,
    opposite_adj G hxy hrt hrx.1 htx.1 hrx.2 htx.2⟩

end PartitionedTriangleAbsorption.GoodRemaindersStage261

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! # From a triangle in a common link to physical spoke transport

The K5 seed and the component theorem discharge the starting data for the
walk propagation. The triangle-free-link case remains a separate obligation.
-/

section

namespace PartitionedTriangleAbsorption.OppositeEdgeTransportStage259

variable {V : Type*} [DecidableEq V]

/-- A triangle in the common link supplies the two initial spokes via a K5. -/
theorem k5_spokes (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    {a b c : G.commonNeighbors u v}
    (hab : G.Adj a.val b.val) (hac : G.Adj a.val c.val) (hbc : G.Adj b.val c.val) :
    (oppositeEdgeGraph G).Reachable (edge G huv) (edge G a.property.1) ∧
      (oppositeEdgeGraph G).Reachable (edge G huv) (edge G a.property.2) := by
  have hroot := (opposite_adj G huv hbc b.property.1 c.property.1
    b.property.2 c.property.2).reachable
  constructor
  · exact hroot.trans (opposite_adj G hbc a.property.1 b.property.1.symm
      hab.symm c.property.1.symm hac.symm).reachable
  · exact hroot.trans (opposite_adj G hbc a.property.2 b.property.2.symm
      hab.symm c.property.2.symm hac.symm).reachable

/-- A dense common link containing a triangle connects the root edge to both
spokes at every vertex, even if the common link is disconnected. -/
theorem spokes_of_link_triangle [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v)
    (hdeg : ∀ w : G.commonNeighbors u v,
      Fintype.card (G.commonNeighbors u v) <
        3 * (G.induce (G.commonNeighbors u v)).degree w)
    (htri : ∃ a b c : G.commonNeighbors u v,
      G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val)
    (w : G.commonNeighbors u v) :
    (oppositeEdgeGraph G).Reachable (edge G huv) (edge G w.property.1) ∧
      (oppositeEdgeGraph G).Reachable (edge G huv) (edge G w.property.2) := by
  obtain ⟨a, b, c, hwa, hab, hac, hbc⟩ :=
    RobustComponentsStage259.triangle_in_each_component
      (G.induce (G.commonNeighbors u v)) hdeg htri w
  obtain ⟨hu, hv⟩ := k5_spokes G huv hab hac hbc
  exact propagate_spokes G huv hwa.symm (edge G huv) hu hv

end PartitionedTriangleAbsorption.OppositeEdgeTransportStage259

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Connect a cross edge to the good remainder using one auxiliary for the
whole path. Walk.induce preserves the actual host adjacencies. -/

section

namespace PartitionedTriangleAbsorption.GoodRemaindersStage261

open Finset OppositeEdgeTransportStage259

variable {V : Type*} [DecidableEq V]

/-- A path contained in one common link, ending in a triangle, transports
its initial spoke to an edge of that triangle. -/
theorem spoke_to_triangle_along_walk (G : SimpleGraph V) {s a w x y z : V}
    (hsa : G.Adj s a) (p : G.Walk w x)
    (hsupport : ∀ t ∈ p.support, G.Adj s t ∧ G.Adj a t)
    (hy : G.Adj s y ∧ G.Adj a y) (hz : G.Adj s z ∧ G.Adj a z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    (oppositeEdgeGraph G).Reachable
      (edge G (hsupport w p.start_mem_support).1) (edge G hyz) := by
  let w' : G.commonNeighbors s a := ⟨w, hsupport w p.start_mem_support⟩
  let x' : G.commonNeighbors s a := ⟨x, hsupport x p.end_mem_support⟩
  let y' : G.commonNeighbors s a := ⟨y, hy⟩
  let z' : G.commonNeighbors s a := ⟨z, hz⟩
  have hp : (G.induce (G.commonNeighbors s a)).Reachable x' w' :=
    ⟨(p.induce (G.commonNeighbors s a) hsupport).reverse⟩
  obtain ⟨hx1, hx2⟩ := k5_spokes G hsa (a := x') (b := y') (c := z') hxy hxz hyz
  have hw := propagate_spokes G hsa hp (edge G hsa) hx1 hx2
  exact hw.1.symm.trans (opposite_adj G hsa hyz hy.1 hz.1 hy.2 hz.2).reachable

/-- A good path of length at most 14 needs at most 17 simultaneous roots.
The auxiliary is constructed from the original degree hierarchy. -/
theorem good_path_spoke_reaches_triangle [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hn : 0 < Fintype.card V) (hsmall : 1000000 * e ≤ a * a)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + (1 / 4 + e) * Fintype.card V)
    (u v s w x y z : V) (hsw : G.Adj s w) (p : G.Walk w x)
    (hlen : p.length ≤ 14)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    let S := univ.filter (fun t => G.Adj u t ∧ G.Adj v t)
    let B := univ.filter (fun t => t ∉ S ∧ a * Fintype.card V / 100 <
      ((S.filter (fun r => ¬ G.Adj t r)).card : ℝ))
    let R := univ \ (S ∪ B)
    (∀ t ∈ p.support, t ∈ R ∧ G.Adj s t) →
    (y ∈ R ∧ G.Adj s y) → (z ∈ R ∧ G.Adj s z) →
      (oppositeEdgeGraph G).Reachable (edge G hsw) (edge G hyz) := by
  classical
  intro S B R hpath hy hz
  let Z := p.support.toFinset ∪ {x, y, z}
  have hZ : Z.card ≤ 17 := walk_triangle_support_bound G p y z hlen
  have hgood : Z ⊆ R := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · exact (hpath t (List.mem_toFinset.mp ht)).1
    · simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact (hpath _ p.end_mem_support).1
      · exact hy.1
      · exact hz.1
  obtain ⟨aux, _, _, _, hsaux, _, hall⟩ :=
    good_roots_have_common_edge G a e ha ha1 he hn hsmall hdeg u v s Z hZ hgood
  have hsupp : ∀ t ∈ p.support, G.Adj s t ∧ G.Adj aux t := by
    intro t ht
    exact ⟨(hpath t ht).2, (hall t (mem_union_left _ (List.mem_toFinset.mpr ht))).1⟩
  have hay : G.Adj aux y := (hall y (by simp [Z])).1
  have haz : G.Adj aux z := (hall z (by simp [Z])).1
  exact spoke_to_triangle_along_walk G hsaux p hsupp ⟨hy.2, hay⟩ ⟨hz.2, haz⟩ hxy hxz hyz

end PartitionedTriangleAbsorption.GoodRemaindersStage261

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Real-valued degree deficits avoid an unnecessary rounding loss when
connecting link edges and reattaching exceptional edges. -/

section

namespace PartitionedTriangleAbsorption.CoreAssemblyStage262

open Finset TriangleFreeCoreStage260 OppositeEdgeTransportStage259

variable {V : Type*} [Fintype V]

theorem large_set_has_edge_real (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (J : Finset V) (hJ : q < (J.card : ℝ)) :
    ∃ x ∈ J, ∃ y ∈ J, G.Adj x y := by
  have hpos : 0 < J.card := by exact_mod_cast (lt_of_le_of_lt hq hJ)
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  have hlo := restricted_degree_lower G q hdeg J x
  have hp : 0 < (J.filter (G.Adj x)).card := by
    have : (0 : ℝ) < (J.filter (G.Adj x)).card := by linarith
    exact_mod_cast this
  obtain ⟨y, hy⟩ := card_pos.mp hp
  exact ⟨x, hx, y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩

/-- A remainder with few missing neighbors at each of two roots contains
an edge in their common link, provided its residual order exceeds q. -/
theorem common_edge_in_remainder (G : SimpleGraph V) [DecidableRel G.Adj]
    (q d : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (R : Finset V) (u v : V)
    (hu : ((R.filter (fun x => ¬ G.Adj u x)).card : ℝ) ≤ d)
    (hv : ((R.filter (fun x => ¬ G.Adj v x)).card : ℝ) ≤ d)
    (hmargin : q + 2 * d < (R.card : ℝ)) :
    ∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧
      G.Adj u x ∧ G.Adj u y ∧ G.Adj v x ∧ G.Adj v y := by
  classical
  let U := R.filter (fun x => ¬ G.Adj u x) ∪ R.filter (fun x => ¬ G.Adj v x)
  let J := R \ U
  have hU : (U.card : ℝ) ≤ 2 * d := by
    have h := card_union_le (R.filter (fun x => ¬ G.Adj u x))
      (R.filter (fun x => ¬ G.Adj v x))
    have h' : (U.card : ℝ) ≤ (R.filter (fun x => ¬ G.Adj u x)).card +
        (R.filter (fun x => ¬ G.Adj v x)).card := by exact_mod_cast h
    linarith
  have hc : (R.card : ℝ) ≤ J.card + U.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := R) (t := U))
  have hJ : q < (J.card : ℝ) := by linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := large_set_has_edge_real G q hq hdeg J hJ
  have hmem (z : V) (hz : z ∈ J) : z ∈ R ∧ G.Adj u z ∧ G.Adj v z := by
    obtain ⟨hzR, hzU⟩ := mem_sdiff.mp hz
    refine ⟨hzR, ?_, ?_⟩
    · by_contra h
      exact hzU (mem_union_left _ (mem_filter.mpr ⟨hzR, h⟩))
    · by_contra h
      exact hzU (mem_union_right _ (mem_filter.mpr ⟨hzR, h⟩))
  obtain ⟨hxR, hux, hvx⟩ := hmem x hx
  obtain ⟨hyR, huy, hvy⟩ := hmem y hy
  exact ⟨x, hxR, y, hyR, hxy, hux, huy, hvx, hvy⟩

/-- Common-link edge avoiding a small vertex set, without rounding q. -/
theorem common_edge_avoiding_real (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (B : Finset V) (hB : 3 * q + B.card < Fintype.card V) (u v : V) :
    ∃ x y, x ∉ B ∧ y ∉ B ∧ G.Adj x y ∧
      G.Adj u x ∧ G.Adj u y ∧ G.Adj v x ∧ G.Adj v y := by
  classical
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  have hlo := common_link_size_lower G q hdeg u v
  have hc : (S.card : ℝ) ≤ (S \ B).card + B.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := S) (t := B))
  have hJ : q < ((S \ B).card : ℝ) := by
    change (Fintype.card V : ℝ) - 2 * q ≤ S.card at hlo
    linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := large_set_has_edge_real G q hq hdeg (S \ B) hJ
  obtain ⟨hxS, hxB⟩ := mem_sdiff.mp hx
  obtain ⟨hyS, hyB⟩ := mem_sdiff.mp hy
  exact ⟨x, y, hxB, hyB, hxy, (mem_filter.mp hxS).2.1,
    (mem_filter.mp hyS).2.1, (mem_filter.mp hxS).2.2, (mem_filter.mp hyS).2.2⟩

end PartitionedTriangleAbsorption.CoreAssemblyStage262

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Consume an induced short path without replacing its host graph. -/

section

namespace PartitionedTriangleAbsorption.CoreAssemblyStage262

open Finset GoodRemaindersStage261 OppositeEdgeTransportStage259

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Consume the short path in the exact induced-graph representation
returned by the good-remainder producer. -/
theorem induced_good_path_spoke (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hn : 0 < Fintype.card V) (hsmall : 1000000 * e ≤ a * a)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + (1 / 4 + e) * Fintype.card V)
    (u v s : V) :
    let S := univ.filter (fun t => G.Adj u t ∧ G.Adj v t)
    let B := univ.filter (fun t => t ∉ S ∧ a * Fintype.card V / 100 <
      ((S.filter (fun r => ¬ G.Adj t r)).card : ℝ))
    let R := univ \ (S ∪ B)
    let J := R.filter (G.Adj s)
    ∀ w x y z : (↑J : Set V),
      ∀ p : (G.induce (↑J : Set V)).Walk w x,
        p.length ≤ 14 → G.Adj x.val y.val → G.Adj x.val z.val →
        ∀ hyz : G.Adj y.val z.val,
          (oppositeEdgeGraph G).Reachable
            (edge G (mem_filter.mp w.property).2) (edge G hyz) := by
  classical
  intro S B R J w x y z p hlen hxy hxz hyz
  let Q := p.map (SimpleGraph.Embedding.induce (G := G) (↑J : Set V)).toHom
  have hlength : Q.length ≤ 14 := by
    simpa only [Q, SimpleGraph.Walk.length_map] using hlen
  have hsupport : ∀ t ∈ Q.support, t ∈ R ∧ G.Adj s t := by
    intro t ht
    rw [SimpleGraph.Walk.support_map] at ht
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
    exact mem_filter.mp r.property
  exact good_path_spoke_reaches_triangle G a e ha ha1 he hn hsmall hdeg u v s
    w.val x.val y.val z.val (mem_filter.mp w.property).2 Q hlength hxy hxz hyz
    hsupport (mem_filter.mp y.property) (mem_filter.mp z.property)

end PartitionedTriangleAbsorption.CoreAssemblyStage262

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Assemble every core edge and then reattach the exceptional edges.
The conclusion concerns actual physical edges, with no core-connectivity
oracle remaining in the hypotheses. -/

section

namespace PartitionedTriangleAbsorption.CoreAssemblyStage262

open Finset TriangleFreeCoreStage260 GoodRemaindersStage261 OppositeEdgeTransportStage259

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the non-extremal triangle-free-link branch, all physical edges lie
in the same component of the opposite-edge graph. -/
theorem opposite_reachable_of_triangle_free_link (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e b : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hn : 0 < Fintype.card V)
    (hsmall : 1000000 * e ≤ a * a) (hb : a * b = 400 * e)
    (hdeg : ∀ w, (Fintype.card V : ℝ) ≤ G.degree w + (1 / 4 + e) * Fintype.card V)
    (u v : V)
    (htri : ∀ x ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ y ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      ∀ z ∈ univ.filter (fun x => G.Adj u x ∧ G.Adj v x),
      G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hnot : ¬ ((1 - a) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ))) :
    ∀ p q r t, ∀ hpq : G.Adj p q, ∀ hrt : G.Adj r t,
      (oppositeEdgeGraph G).Reachable (edge G hpq) (edge G hrt) := by
  classical
  let n : ℝ := Fintype.card V
  let d : ℝ := (1 / 4 + e) * n
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  let B := univ.filter (fun x => x ∉ S ∧ a * n / 100 <
    ((S.filter (fun s => ¬ G.Adj x s)).card : ℝ))
  let R := univ \ (S ∪ B)
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  obtain ⟨hB, hR, hpaths⟩ :=
    good_remainders_have_triangles G a e b ha ha1 he hn hsmall hb hdeg u v htri hnot
  change (B.card : ℝ) ≤ b * n at hB
  obtain ⟨_, hd, _, hdense, _, _, _⟩ :=
    scaled_remainder_margins a e b n ha ha1 he hn' hsmall hb
  have h3d : 3 * d < n := by
    have hbn : 0 ≤ b := by nlinarith
    dsimp [d]
    nlinarith
  obtain ⟨_, hS, hgeom⟩ := triangle_free_link_geometry G d hd hdeg h3d u v htri
  have hBad : 3 * d + B.card < n := by
    dsimp [d]
    nlinarith [mul_nonneg he hn'.le]
  have hmiss (s : V) (hs : s ∈ S) :
      ((R.filter (fun x => ¬ G.Adj s x)).card : ℝ) ≤ 4 * e * n := by
    have hsub : R.filter (fun x => ¬ G.Adj s x) ⊆
        univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x) := by
      intro x hx
      obtain ⟨hxR, hxs⟩ := mem_filter.mp hx
      have hxS : x ∉ S := fun h => (mem_sdiff.mp hxR).2 (mem_union_left B h)
      exact mem_filter.mpr ⟨mem_univ x, hxS, hxs⟩
    have hc : ((R.filter (fun x => ¬ G.Adj s x)).card : ℝ) ≤
        (univ.filter (fun x => x ∉ S ∧ ¬ G.Adj s x)).card := by
      exact_mod_cast card_le_card hsub
    have hg := (hgeom s hs).2
    dsimp [d] at hg
    change _ ≤ 4 * d - n at hg
    dsimp [d] at hg
    nlinarith
  have hRsize : d + 2 * (4 * e * n) < (R.card : ℝ) := by
    have hc := card_sdiff_add_card_eq_card (s := S ∪ B) (t := (univ : Finset V))
      (subset_univ _)
    have hc' : (R.card : ℝ) + (S ∪ B).card = n := by
      dsimp [R, n]
      exact_mod_cast hc
    have hu : ((S ∪ B).card : ℝ) ≤ S.card + B.card := by
      exact_mod_cast card_union_le S B
    have hm := (RobustTransportMarginsStage258.transport_margins
      a e b ha ha1 hsmall hb).2.2.2.2.2
    have hm' := mul_pos hm hn'
    change (S.card : ℝ) ≤ 2 * d at hS
    dsimp [d] at *
    nlinarith
  obtain ⟨p₀, hp₀, q₀, hq₀, _, _, hpq₀, _, _⟩ := hR.2.1
  let root := edge G hpq₀
  have hRR (x y : V) (hx : x ∈ R) (hy : y ∈ R) (hxy : G.Adj x y) :
      (oppositeEdgeGraph G).Reachable root (edge G hxy) := by
    obtain ⟨f, hf, hf'⟩ := good_edges_have_common_opposite G a e ha ha1 he hn
      hsmall hdeg u v p₀ q₀ x y hpq₀ hxy hp₀ hq₀ hx hy
    exact hf.reachable.trans hf'.reachable
  have hSR (s r : V) (hs : s ∈ S) (hr : r ∈ R) (hsr : G.Adj s r) :
      (oppositeEdgeGraph G).Reachable root (edge G hsr) := by
    let w : (↑(R.filter (G.Adj s)) : Set V) := ⟨r, mem_filter.mpr ⟨hr, hsr⟩⟩
    obtain ⟨x, y, z, p, _, hlen, hxy, hxz, hyz⟩ := (hpaths s hs).2.2 w
    have hsp := induced_good_path_spoke G a e ha ha1 he hn hsmall hdeg u v s
      w x y z p hlen hxy hxz hyz
    exact (hRR y.val z.val (mem_filter.mp y.property).1
      (mem_filter.mp z.property).1 hyz).trans hsp.symm
  have hSS (s t : V) (hs : s ∈ S) (ht : t ∈ S) (hst : G.Adj s t) :
      (oppositeEdgeGraph G).Reachable root (edge G hst) := by
    obtain ⟨x, hx, y, hy, hxy, hsx, hsy, htx, hty⟩ :=
      common_edge_in_remainder G d (4 * e * n) hd hdeg R s t
        (hmiss s hs) (hmiss t ht) hRsize
    exact (hRR x y hx hy hxy).trans
      (opposite_adj G hst hxy hsx hsy htx hty).symm.reachable
  have hcore (x y : V) (hx : x ∉ B) (hy : y ∉ B) (hxy : G.Adj x y) :
      (oppositeEdgeGraph G).Reachable root (edge G hxy) := by
    by_cases hxS : x ∈ S
    · by_cases hyS : y ∈ S
      · exact hSS x y hxS hyS hxy
      · exact hSR x y hxS (by simp [R, hyS, hy]) hxy
    · have hxR : x ∈ R := by simp [R, hxS, hx]
      by_cases hyS : y ∈ S
      · have hrev := hSR y x hyS hxR hxy.symm
        have heq : edge G hxy.symm = edge G hxy := by
          apply Subtype.ext
          exact Sym2.eq_swap
        rw [heq] at hrev
        exact hrev
      · exact hRR x y hxR (by simp [R, hyS, hy]) hxy
  have hall (x y : V) (hxy : G.Adj x y) :
      (oppositeEdgeGraph G).Reachable root (edge G hxy) := by
    obtain ⟨i, j, hi, hj, hij, hxi, hxj, hyi, hyj⟩ :=
      common_edge_avoiding_real G d hd hdeg B hBad x y
    exact (hcore i j hi hj hij).trans
      (opposite_adj G hxy hij hxi hxj hyi hyj).symm.reachable
  intro p q r t hpq hrt
  exact (hall p q hpq).symm.trans (hall r t hrt)

end PartitionedTriangleAbsorption.CoreAssemblyStage262


end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Complete the triangle-containing-link branch and combine both branches.
This proves physical reachability, not bounded diameter or absorption. -/

section

namespace PartitionedTriangleAbsorption.AllLinksStage263

open Finset TriangleFreeCoreStage260 OppositeEdgeTransportStage259

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem common_link_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (hm : 7 * q < 2 * Fintype.card V) (u v : V)
    (w : G.commonNeighbors u v) :
    Fintype.card (G.commonNeighbors u v) <
      3 * (G.induce (G.commonNeighbors u v)).degree w := by
  classical
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  have hS : (↑S : Set V) = G.commonNeighbors u v := by
    ext x
    simp [S, SimpleGraph.commonNeighbors]
  have hc : Fintype.card (G.commonNeighbors u v) = S.card := by
    calc
      _ = Fintype.card (↑S : Set V) :=
        Fintype.card_congr (Equiv.cast (congrArg (fun A : Set V => ↥A) hS.symm))
      _ = S.card := by simp
  have hd : (G.induce (G.commonNeighbors u v)).degree w =
      (S.filter (G.Adj w.val)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      exact mem_filter.mpr ⟨by
        simp only [S, mem_filter, mem_univ, true_and]
        exact (G.mem_commonNeighbors).mp y.property,
        ((G.induce (G.commonNeighbors u v)).mem_neighborFinset w y).mp hy⟩
    · intro y _ z _ hyz
      exact Subtype.ext hyz
    · intro y hy
      obtain ⟨hyS, hwy⟩ := mem_filter.mp hy
      let z : G.commonNeighbors u v := ⟨y, (mem_filter.mp hyS).2⟩
      exact ⟨z, ((G.induce (G.commonNeighbors u v)).mem_neighborFinset w z).mpr hwy, rfl⟩
  have hlo := common_link_size_lower G q hdeg u v
  have hres := restricted_degree_lower G q hdeg S w.val
  change (Fintype.card V : ℝ) - 2 * q ≤ S.card at hlo
  rw [hc, hd]
  have : (S.card : ℝ) < 3 * (S.filter (G.Adj w.val)).card := by linarith
  exact_mod_cast this

omit [DecidableEq V] in
theorem common_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (hm : 3 * q < Fintype.card V) (u v w : V) :
    ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z := by
  classical
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  have hlo := common_link_size_lower G q hdeg u v
  have hres := restricted_degree_lower G q hdeg S w
  change (Fintype.card V : ℝ) - 2 * q ≤ S.card at hlo
  have hp : 0 < (S.filter (G.Adj w)).card := by
    have : (0 : ℝ) < (S.filter (G.Adj w)).card := by linarith
    exact_mod_cast this
  obtain ⟨z, hz⟩ := card_pos.mp hp
  obtain ⟨hzS, hwz⟩ := mem_filter.mp hz
  exact ⟨z, (mem_filter.mp hzS).2.1, (mem_filter.mp hzS).2.2, hwz⟩

theorem incident_reachable (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (hm : 7 * q < 2 * Fintype.card V)
    (htri : ∀ u v, ∃ a b c : G.commonNeighbors u v,
      G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) :
    (oppositeEdgeGraph G).Reachable (edge G huv) (edge G huw) := by
  have h3 : 3 * q < (Fintype.card V : ℝ) := by linarith
  obtain ⟨z, huz, hvz, hwz⟩ := common_three G q hdeg h3 u v w
  have hv := spokes_of_link_triangle G huv (common_link_degree G q hdeg hm u v)
    (htri u v) ⟨z, huz, hvz⟩
  have hw := spokes_of_link_triangle G huw (common_link_degree G q hdeg hm u w)
    (htri u w) ⟨z, huz, hwz⟩
  exact hv.1.trans hw.1.symm

theorem opposite_reachable_of_all_links (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hq : 0 ≤ q)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (hm : 7 * q < 2 * Fintype.card V)
    (htri : ∀ u v, ∃ a b c : G.commonNeighbors u v,
      G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val) :
    ∀ p s r t, ∀ hps : G.Adj p s, ∀ hrt : G.Adj r t,
      (oppositeEdgeGraph G).Reachable (edge G hps) (edge G hrt) := by
  intro p s r t hps hrt
  have h3 : 3 * q < (Fintype.card V : ℝ) := by linarith
  obtain ⟨z, hpz, hrz, _⟩ := common_three G q hdeg h3 p r p
  have h₁ := incident_reachable G q hq hdeg hm htri hps hpz
  have h₂ := incident_reachable G q hq hdeg hm htri hpz.symm hrz.symm
  have h₃ := incident_reachable G q hq hdeg hm htri hrz hrt
  have hp : edge G hpz.symm = edge G hpz := Subtype.ext Sym2.eq_swap
  have hr : edge G hrz.symm = edge G hrz := Subtype.ext Sym2.eq_swap
  rw [hp, hr] at h₂
  exact h₁.trans (h₂.trans h₃)

/-- Both link branches, with the non-extremality and degree assumptions of
the robust transport route. No connectivity hypothesis remains. -/
theorem opposite_reachable_nonextremal (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hn : 0 < Fintype.card V) (hsmall : 1000000 * e ≤ a * a)
    (hdeg : ∀ w, (Fintype.card V : ℝ) ≤ G.degree w + (1 / 4 + e) * Fintype.card V)
    (hnot : ¬ ((1 - a) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ))) :
    ∀ p q r t, ∀ hpq : G.Adj p q, ∀ hrt : G.Adj r t,
      (oppositeEdgeGraph G).Reachable (edge G hpq) (edge G hrt) := by
  classical
  by_cases hall : ∀ u v, ∃ x y z : G.commonNeighbors u v,
      G.Adj x.val y.val ∧ G.Adj x.val z.val ∧ G.Adj y.val z.val
  · have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have he1 : e ≤ 1 / 1000000 := by nlinarith
    apply opposite_reachable_of_all_links G ((1 / 4 + e) * Fintype.card V)
      (mul_nonneg (by linarith) hn'.le) hdeg
    · nlinarith
    · exact hall
  · push Not at hall
    obtain ⟨u, v, huv⟩ := hall
    apply CoreAssemblyStage262.opposite_reachable_of_triangle_free_link
      G a e (400 * e / a) ha ha1 he hn hsmall
      (by rw [mul_comm a, div_mul_cancel₀ _ ha.ne']) hdeg u v
    · intro x hx y hy z hz hxy hxz hyz
      exact huv ⟨x, (mem_filter.mp hx).2⟩ ⟨y, (mem_filter.mp hy).2⟩
        ⟨z, (mem_filter.mp hz).2⟩ hxy hxz hyz
    · exact hnot

end PartitionedTriangleAbsorption.AllLinksStage263

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! Count physical opposite edges through common links and bound transport
paths. The result remains about walks, not signed certificates or absorbers. -/

section

namespace PartitionedTriangleAbsorption.QuantitativeTransportStage264

open Finset TriangleFreeCoreStage260 OppositeEdgeTransportStage259

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
theorem link_edges_le_opposite_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (G.induce (↑(univ.filter (fun x => G.Adj u x ∧ G.Adj v x)) : Set V)).edgeFinset.card ≤
      (oppositeEdgeGraph G).degree (edge G huv) := by
  classical
  let S : Set V := ↑(univ.filter (fun x => G.Adj u x ∧ G.Adj v x))
  let emb := (SimpleGraph.Embedding.induce (G := G) S).mapEdgeSet
  have hmem (f : (G.induce S).edgeSet) :
      (oppositeEdgeGraph G).Adj (edge G huv) (emb f) := by
    rcases f with ⟨f, hf⟩
    induction f using Sym2.ind with
    | _ x y =>
      exact opposite_adj G huv hf (mem_filter.mp x.property).2.1
        (mem_filter.mp y.property).2.1 (mem_filter.mp x.property).2.2
        (mem_filter.mp y.property).2.2
  let fn : (G.induce S).edgeSet → (oppositeEdgeGraph G).neighborSet (edge G huv) :=
    fun f => ⟨emb f, hmem f⟩
  have hinj : Function.Injective fn := by
    intro f g h
    exact emb.injective (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective fn hinj
  simpa only [SimpleGraph.edgeFinset_card, SimpleGraph.card_neighborSet_eq_degree] using hc

omit [DecidableEq V] in
theorem induced_edge_count_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q)
    (S : Finset V) :
    (S.card : ℝ) * (S.card - q) ≤
      2 * (G.induce (↑S : Set V)).edgeFinset.card := by
  classical
  let H := G.induce (↑S : Set V)
  have hlo (x : (↑S : Set V)) : (S.card : ℝ) - q ≤ H.degree x := by
    have h := restricted_degree_lower G q hdeg S x.val
    rw [← GoodRemaindersStage261.induced_degree_eq_filter G S x] at h
    linarith
  have hsum := sum_le_sum (s := (univ : Finset (↑S : Set V))) (fun x _ => hlo x)
  have hs : (∑ x, (H.degree x : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
  rw [hs] at hsum
  have hc : Fintype.card (↑S : Set V) = S.card := by simp
  rw [hc] at hsum
  exact hsum

open scoped Classical in
theorem opposite_degree_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : ℝ) (he1 : e ≤ 1 / 1000000)
    (hdeg : ∀ w, (Fintype.card V : ℝ) ≤ G.degree w + (1 / 4 + e) * Fintype.card V)
    {u v : V} (huv : G.Adj u v) :
    (Fintype.card V : ℝ) ^ 2 / 20 ≤ (oppositeEdgeGraph G).degree (edge G huv) := by
  classical
  let n : ℝ := Fintype.card V
  let q := (1 / 4 + e) * n
  let S := univ.filter (fun x => G.Adj u x ∧ G.Adj v x)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hlo := common_link_size_lower G q hdeg u v
  change n - 2 * q ≤ (S.card : ℝ) at hlo
  have hcount := induced_edge_count_lower G q hdeg S
  have hlink := link_edges_le_opposite_degree G huv
  have hlink' : ((G.induce (↑S : Set V)).edgeFinset.card : ℝ) ≤
      (oppositeEdgeGraph G).degree (edge G huv) := by exact_mod_cast hlink
  have hq : 0 ≤ n - 3 * q := by dsimp [q]; nlinarith
  have hprod : (n - 2 * q) * (n - 3 * q) ≤ (S.card : ℝ) * (S.card - q) := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ (S.card : ℝ) - q by linarith)
    have h₂ := mul_nonneg (show 0 ≤ n - 2 * q by linarith) (sub_nonneg.mpr hlo)
    nlinarith
  have hmargin := RobustTransportMarginsStage258.opposite_degree_margin e he1
  have hscaled := mul_nonneg (sub_nonneg.mpr hmargin) (sq_nonneg n)
  dsimp [q] at hprod hcount
  change n ^ 2 / 20 ≤ _
  nlinarith

open scoped Classical in
theorem reachable_walk_lt_thirty (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : ℝ) (he1 : e ≤ 1 / 1000000)
    (hdeg : ∀ w, (Fintype.card V : ℝ) ≤ G.degree w + (1 / 4 + e) * Fintype.card V)
    {f g : G.edgeSet} (hr : (oppositeEdgeGraph G).Reachable f g) :
    ∃ p : (oppositeEdgeGraph G).Walk f g, p.IsPath ∧ p.length < 30 := by
  classical
  apply GoodRemaindersStage261.reachable_short_walk (oppositeEdgeGraph G) 10 _ hr
  intro f
  have hlow : (Fintype.card V : ℝ) ^ 2 / 20 ≤ (oppositeEdgeGraph G).degree f := by
    rcases f with ⟨f, hf⟩
    induction f using Sym2.ind with
    | _ u v => exact opposite_degree_lower G e he1 hdeg hf
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsumle := sum_le_sum (s := (univ : Finset V)) (fun x _ => (G.degree_lt_card_verts x).le)
  have hup : 2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
    simpa [hsum] using hsumle
  have hup' : 2 * (Fintype.card G.edgeSet : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    rw [← G.edgeFinset_card]
    simpa only [pow_two, Nat.cast_mul, Nat.cast_ofNat] using
      (show (2 * G.edgeFinset.card : ℝ) ≤
        (Fintype.card V : ℝ) * Fintype.card V by exact_mod_cast hup)
  have : (Fintype.card G.edgeSet : ℝ) < 10 * ((oppositeEdgeGraph G).degree f + 1 : ℕ) := by
    push_cast
    linarith
  exact_mod_cast this

open scoped Classical in
/-- Quantitative transport for every pair of physical edges under the
non-extremal hypotheses, without an assumed connectivity certificate. -/
theorem nonextremal_walk_lt_thirty (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hn : 0 < Fintype.card V) (hsmall : 1000000 * e ≤ a * a)
    (hdeg : ∀ w, (Fintype.card V : ℝ) ≤ G.degree w + (1 / 4 + e) * Fintype.card V)
    (hnot : ¬ ((1 - a) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ)))
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) :
    ∃ p : (oppositeEdgeGraph G).Walk (edge G huv) (edge G hxy),
      p.IsPath ∧ p.length < 30 := by
  have he1 : e ≤ 1 / 1000000 := by nlinarith
  exact reachable_walk_lt_thirty G e he1 hdeg
    (AllLinksStage263.opposite_reachable_nonextremal G a e ha ha1 he hn hsmall
      hdeg hnot u v x y huv hxy)

end PartitionedTriangleAbsorption.QuantitativeTransportStage264

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! # BlowupB.Defs — physical (lattice) divisibility for arbitrary families of partitioned triangles

New module of the "Theorem B (blowup)" route. It only adds files; nothing in the existing tree is
modified.

The aggregate divisibility `IsIntDiv` (Definition 13.5) only sees the edge-count vector and the
degree vectors. The absorber machinery needs the stronger **physical** condition: the indicator of
the edge set is an integer combination of indicators of *actual* `F`-copies of `G`.

* `PhysCert p F G E T c` — copies `T j` of `F` in `G` and coefficients `c j` with
  `ind E = ∑ j, c j · ind (E(T j))` at every edge coordinate;
* `PhysDiv`, `PhysDivCost` — existence of a certificate, of cost `∑ |c j|` at most `w`;
* `physCert_of_isDecomp` — a decomposition is a certificate with unit coefficients;
* `isIntDiv_of_physCert` — physical ⇒ aggregate. The converse, on nearly complete blowups, is
  the per-family certificate lemma (`class_lattice_certificate` for `F3`), to be generalized in
  later modules of this route.
-/

section

namespace PartitionedTriangleAbsorption.BlowupB

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}

/-- Integer indicator of an edge set. -/
def indZ (E : Finset (Sym2 V)) (e : Sym2 V) : ℤ := if e ∈ E then 1 else 0

omit [Fintype V] in
theorem indZ_mem {E : Finset (Sym2 V)} {e : Sym2 V} (h : e ∈ E) : indZ E e = 1 := by
  simp [indZ, h]

omit [Fintype V] in
theorem indZ_not_mem {E : Finset (Sym2 V)} {e : Sym2 V} (h : e ∉ E) : indZ E e = 0 := by
  simp [indZ, h]

/-- **Physical signed certificate** for `E`: actual `F`-copies `T j` of `G` with integer
coefficients `c j` whose signed edge-indicator sum is the indicator of `E`, at every edge. -/
def PhysCert (p : V → Fin t) (F : Finset (Multiset (Fin t))) (G : SimpleGraph V)
    (E : Finset (Sym2 V)) {ι : Type*} [Fintype ι] (T : ι → Finset V) (c : ι → ℤ) : Prop :=
  (∀ j, IsCopy p F G (T j)) ∧ ∀ e, indZ E e = ∑ j, c j * indZ (triEdges (T j)) e

/-- `E` lies in the physical lattice generated by the `F`-copies of `G`. -/
def PhysDiv (p : V → Fin t) (F : Finset (Multiset (Fin t))) (G : SimpleGraph V)
    (E : Finset (Sym2 V)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset V) (c : ι → ℤ), PhysCert p F G E T c

/-- `E` has a physical certificate of cost `∑ |c j|` at most `w`. -/
def PhysDivCost (p : V → Fin t) (F : Finset (Multiset (Fin t))) (G : SimpleGraph V)
    (E : Finset (Sym2 V)) (w : ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset V) (c : ι → ℤ),
    PhysCert p F G E T c ∧ ∑ j, |c j| ≤ w

/-! ### Decompositions are certificates -/

/-- A decomposition of `E ⊆ E(G)` into typed triangles is a physical certificate with all
coefficients equal to `1`. -/
theorem physCert_of_isDecomp {p : V → Fin t} {F : Finset (Multiset (Fin t))}
    {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)} (hE : E ⊆ G.edgeFinset)
    {D : Finset (Finset V)} (hD : IsDecomp p F E D) :
    PhysCert p F G E (fun s : D => (s : Finset V)) (fun _ => 1) := by
  obtain ⟨hT, hdisj, hU⟩ := hD
  refine ⟨fun s => ?_, fun e => ?_⟩
  · have hs := hT s s.2
    refine ⟨?_, hs.2⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨fun x hx y hy hxy => ?_, hs.1⟩
    have hmem : s(x, y) ∈ triEdges (s : Finset V) := by
      refine mem_filter.mpr ⟨mem_sym2_iff.mpr ?_, ?_⟩
      · intro a ha
        rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact hx
        · exact hy
      · rw [Sym2.mk_isDiag_iff]; exact hxy
    have hE' : s(x, y) ∈ E := by
      rw [← hU]; exact mem_biUnion.mpr ⟨s, s.2, hmem⟩
    exact SimpleGraph.mem_edgeFinset.mp (hE hE')
  · simp only [one_mul]
    by_cases he : e ∈ E
    · rw [indZ_mem he]
      have he' := he
      rw [← hU] at he'
      obtain ⟨s₀, hs₀, hes₀⟩ := mem_biUnion.mp he'
      rw [Finset.sum_eq_single (⟨s₀, hs₀⟩ : D)]
      · exact (indZ_mem hes₀).symm
      · intro s _ hne
        apply indZ_not_mem
        intro hes
        have hd : Disjoint (triEdges (s : Finset V)) (triEdges s₀) :=
          hdisj s.2 hs₀ (fun h => hne (Subtype.ext h))
        exact Finset.disjoint_left.mp hd hes hes₀
      · intro h; exact absurd (mem_univ _) h
    · rw [indZ_not_mem he]
      symm
      apply Finset.sum_eq_zero
      intro s _
      apply indZ_not_mem
      intro hes
      exact he (hU ▸ mem_biUnion.mpr ⟨s, s.2, hes⟩)

/-! ### Physical ⇒ aggregate -/

/-- The edge-count vector as a weighted sum over all coordinates. -/
theorem edgeVec_eq_sum_indZ (p : V → Fin t) (E : Finset (Sym2 V)) :
    edgeVec p E = ∑ e, indZ E e • pairVec p e := by
  unfold edgeVec
  simp only [indZ, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, univ_inter]

/-- The degree vector as a weighted sum over all coordinates. -/
theorem degVec_eq_sum_indZ (p : V → Fin t) (E : Finset (Sym2 V)) (v : V) :
    degVec p E v = ∑ e, indZ E e • degContrib p v e := by
  unfold degVec
  simp only [indZ, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, univ_inter]

/-- A physical certificate yields the aggregate divisibility of Definition 13.5. -/
theorem isIntDiv_of_physCert {p : V → Fin t} {F : Finset (Multiset (Fin t))}
    {G : SimpleGraph V} {E : Finset (Sym2 V)} {ι : Type*} [Fintype ι] {T : ι → Finset V}
    {c : ι → ℤ} (h : PhysCert p F G E T c) : IsIntDiv p F E := by
  obtain ⟨hcopy, hid⟩ := h
  have hcard : ∀ j, (T j).card = 3 := fun j => (hcopy j).1.card_eq
  have hmem : ∀ j, triType p (T j) ∈ F := fun j => (hcopy j).2
  have hE : edgeVec p E = ∑ j, c j • typeEdgeVec (triType p (T j)) := by
    rw [edgeVec_eq_sum_indZ]
    simp_rw [hid, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, ← edgeVec_eq_sum_indZ, edgeVec_triEdges p (hcard j)]
  refine ⟨⟨fun τ => ∑ j ∈ univ.filter (fun j => triType p (T j) = τ), c j, ?_⟩, fun v => ?_⟩
  · rw [hE, ← Finset.sum_fiberwise_of_maps_to (g := fun j => triType p (T j)) (t := F)
      (fun j _ => hmem j)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  · have hD : degVec p E v = ∑ j, c j • degVec p (triEdges (T j)) v := by
      rw [degVec_eq_sum_indZ]
      simp_rw [hid, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.smul_sum, ← degVec_eq_sum_indZ]
    refine ⟨fun τ => ∑ j ∈ univ.filter (fun j => v ∈ T j ∧ triType p (T j) = τ), c j, ?_⟩
    rw [hD]
    simp_rw [degVec_triEdges p (hcard _) v]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => v ∈ T j)]
    rw [Finset.sum_eq_zero (s := univ.filter (fun j => ¬ v ∈ T j))
      (fun j hj => by rw [if_neg (mem_filter.mp hj).2, smul_zero]), add_zero]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => triType p (T j))
      (t := F.filter (p v ∈ ·))
      (fun j hj => mem_filter.mpr ⟨hmem j, mem_triType (mem_filter.mp hj).2⟩)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_smul, filter_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hv, hτ⟩ := (mem_filter.mp hj).2
    rw [if_pos hv, hτ]

/-- Physical lattice membership implies aggregate divisibility. -/
theorem isIntDiv_of_physDiv {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (h : PhysDiv p F G E) : IsIntDiv p F E := by
  obtain ⟨ι, _, T, c, hc⟩ := h
  exact isIntDiv_of_physCert hc

end PartitionedTriangleAbsorption.BlowupB

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! # BlowupB.IntVec — aggregate divisibility and physical certificates for integer edge vectors

The reduction of the "Theorem B" route manipulates `ℤ`-valued edge functions (indicators of edge
sets with multiplicities and signs). This module provides:

* `edgeVecZ`, `degVecZ` — the aggregate vectors of an integer edge function, agreeing with
  `edgeVec`, `degVec` on indicators, and linear;
* `AggDivZ` — Definition 13.5 for integer edge functions; a lattice (closed under `+`, `-`, `•`),
  agreeing with `IsIntDiv` on indicators, containing every copy;
* `PhysCertZ`, `PhysCostZ` — physical certificates of integer edge functions with cost bounds,
  closed under sums with additive cost, and implying `AggDivZ`.
-/

section

namespace PartitionedTriangleAbsorption.BlowupB

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}

/-! ### Aggregate vectors of integer edge functions -/

/-- The edge-count vector of an integer edge function. -/
def edgeVecZ (p : V → Fin t) (w : Sym2 V → ℤ) : Fin t → Fin t → ℤ :=
  ∑ e, w e • pairVec p e

/-- The degree vector of an integer edge function at `v`. -/
def degVecZ (p : V → Fin t) (w : Sym2 V → ℤ) (v : V) : Fin t → ℤ :=
  ∑ e, w e • degContrib p v e

theorem edgeVecZ_indZ (p : V → Fin t) (E : Finset (Sym2 V)) :
    edgeVecZ p (indZ E) = edgeVec p E :=
  (edgeVec_eq_sum_indZ p E).symm

theorem degVecZ_indZ (p : V → Fin t) (E : Finset (Sym2 V)) (v : V) :
    degVecZ p (indZ E) v = degVec p E v :=
  (degVec_eq_sum_indZ p E v).symm

omit [DecidableEq V] in
theorem edgeVecZ_add (p : V → Fin t) (w₁ w₂ : Sym2 V → ℤ) :
    edgeVecZ p (w₁ + w₂) = edgeVecZ p w₁ + edgeVecZ p w₂ := by
  simp only [edgeVecZ, Pi.add_apply, add_smul, sum_add_distrib]

omit [DecidableEq V] in
theorem edgeVecZ_smul (p : V → Fin t) (a : ℤ) (w : Sym2 V → ℤ) :
    edgeVecZ p (a • w) = a • edgeVecZ p w := by
  simp only [edgeVecZ, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]

omit [DecidableEq V] in
theorem edgeVecZ_neg (p : V → Fin t) (w : Sym2 V → ℤ) :
    edgeVecZ p (-w) = -edgeVecZ p w := by
  simp only [edgeVecZ, Pi.neg_apply, neg_smul, sum_neg_distrib]

omit [DecidableEq V] in
theorem edgeVecZ_sub (p : V → Fin t) (w₁ w₂ : Sym2 V → ℤ) :
    edgeVecZ p (w₁ - w₂) = edgeVecZ p w₁ - edgeVecZ p w₂ := by
  rw [sub_eq_add_neg, edgeVecZ_add, edgeVecZ_neg, sub_eq_add_neg]

omit [DecidableEq V] in
theorem edgeVecZ_zero (p : V → Fin t) : edgeVecZ p (0 : Sym2 V → ℤ) = 0 := by
  simp [edgeVecZ]

theorem degVecZ_add (p : V → Fin t) (w₁ w₂ : Sym2 V → ℤ) (v : V) :
    degVecZ p (w₁ + w₂) v = degVecZ p w₁ v + degVecZ p w₂ v := by
  simp only [degVecZ, Pi.add_apply, add_smul, sum_add_distrib]

theorem degVecZ_smul (p : V → Fin t) (a : ℤ) (w : Sym2 V → ℤ) (v : V) :
    degVecZ p (a • w) v = a • degVecZ p w v := by
  simp only [degVecZ, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]

theorem degVecZ_neg (p : V → Fin t) (w : Sym2 V → ℤ) (v : V) :
    degVecZ p (-w) v = -degVecZ p w v := by
  simp only [degVecZ, Pi.neg_apply, neg_smul, sum_neg_distrib]

theorem degVecZ_sub (p : V → Fin t) (w₁ w₂ : Sym2 V → ℤ) (v : V) :
    degVecZ p (w₁ - w₂) v = degVecZ p w₁ v - degVecZ p w₂ v := by
  rw [sub_eq_add_neg, degVecZ_add, degVecZ_neg, sub_eq_add_neg]

theorem degVecZ_zero (p : V → Fin t) (v : V) : degVecZ p (0 : Sym2 V → ℤ) v = 0 := by
  simp [degVecZ]

/-! ### Aggregate divisibility of integer edge functions -/

/-- **Aggregate `F`-divisibility** of an integer edge function (Definition 13.5): the edge-count
vector lies in the lattice of the type edge vectors and every degree vector lies in the lattice of
the corresponding type degree vectors. -/
def AggDivZ (p : V → Fin t) (F : Finset (Multiset (Fin t))) (w : Sym2 V → ℤ) : Prop :=
  (∃ c : Multiset (Fin t) → ℤ, edgeVecZ p w = ∑ τ ∈ F, c τ • typeEdgeVec τ) ∧
    ∀ v : V, ∃ c : Multiset (Fin t) → ℤ,
      degVecZ p w v = ∑ τ ∈ F with p v ∈ τ, c τ • typeDegVec τ (p v)

theorem aggDivZ_indZ_iff (p : V → Fin t) (F : Finset (Multiset (Fin t)))
    (E : Finset (Sym2 V)) : AggDivZ p F (indZ E) ↔ IsIntDiv p F E := by
  unfold AggDivZ IsIntDiv
  rw [edgeVecZ_indZ]
  simp_rw [degVecZ_indZ]

theorem AggDivZ.zero (p : V → Fin t) (F : Finset (Multiset (Fin t))) :
    AggDivZ p F (0 : Sym2 V → ℤ) :=
  ⟨⟨0, by simp [edgeVecZ_zero]⟩, fun v => ⟨0, by simp [degVecZ_zero]⟩⟩

theorem AggDivZ.add {p : V → Fin t} {F : Finset (Multiset (Fin t))} {w₁ w₂ : Sym2 V → ℤ}
    (h₁ : AggDivZ p F w₁) (h₂ : AggDivZ p F w₂) : AggDivZ p F (w₁ + w₂) := by
  obtain ⟨⟨c₁, hc₁⟩, hl₁⟩ := h₁
  obtain ⟨⟨c₂, hc₂⟩, hl₂⟩ := h₂
  refine ⟨⟨c₁ + c₂, ?_⟩, fun v => ?_⟩
  · rw [edgeVecZ_add, hc₁, hc₂, ← sum_add_distrib]
    exact sum_congr rfl fun τ _ => by rw [Pi.add_apply, add_smul]
  · obtain ⟨d₁, hd₁⟩ := hl₁ v
    obtain ⟨d₂, hd₂⟩ := hl₂ v
    refine ⟨d₁ + d₂, ?_⟩
    rw [degVecZ_add, hd₁, hd₂, ← sum_add_distrib]
    exact sum_congr rfl fun τ _ => by rw [Pi.add_apply, add_smul]

theorem AggDivZ.smul {p : V → Fin t} {F : Finset (Multiset (Fin t))} {w : Sym2 V → ℤ}
    (h : AggDivZ p F w) (a : ℤ) : AggDivZ p F (a • w) := by
  obtain ⟨⟨c, hc⟩, hl⟩ := h
  refine ⟨⟨a • c, ?_⟩, fun v => ?_⟩
  · rw [edgeVecZ_smul, hc, smul_sum]
    exact sum_congr rfl fun τ _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  · obtain ⟨d, hd⟩ := hl v
    refine ⟨a • d, ?_⟩
    rw [degVecZ_smul, hd, smul_sum]
    exact sum_congr rfl fun τ _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem AggDivZ.neg {p : V → Fin t} {F : Finset (Multiset (Fin t))} {w : Sym2 V → ℤ}
    (h : AggDivZ p F w) : AggDivZ p F (-w) := by
  have := h.smul (-1)
  rwa [neg_one_smul] at this

theorem AggDivZ.sub {p : V → Fin t} {F : Finset (Multiset (Fin t))} {w₁ w₂ : Sym2 V → ℤ}
    (h₁ : AggDivZ p F w₁) (h₂ : AggDivZ p F w₂) : AggDivZ p F (w₁ - w₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem AggDivZ.sum {p : V → Fin t} {F : Finset (Multiset (Fin t))} {ι : Type*}
    (s : Finset ι) (f : ι → Sym2 V → ℤ) (h : ∀ i ∈ s, AggDivZ p F (f i)) :
    AggDivZ p F (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact AggDivZ.zero p F
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The indicator of a typed triangle is aggregate divisible. -/
theorem aggDivZ_triEdges {p : V → Fin t} {F : Finset (Multiset (Fin t))} {s : Finset V}
    (hs : s.card = 3) (hF : triType p s ∈ F) : AggDivZ p F (indZ (triEdges s)) := by
  rw [aggDivZ_indZ_iff]
  exact isIntDiv_of_hasDecomp ⟨{s}, ⟨fun x hx => by
      rw [mem_singleton] at hx; subst hx; exact ⟨hs, hF⟩,
    by simp [Set.PairwiseDisjoint, Set.Pairwise], by simp⟩⟩

/-! ### Physical certificates of integer edge functions -/

/-- **Physical certificate** of an integer edge function `w`: `F`-copies `T j` of `G` and integer
coefficients with `w = ∑ j, c j · ind (E(T j))`. -/
def PhysCertZ (p : V → Fin t) (F : Finset (Multiset (Fin t))) (G : SimpleGraph V)
    (w : Sym2 V → ℤ) {ι : Type*} [Fintype ι] (T : ι → Finset V) (c : ι → ℤ) : Prop :=
  (∀ j, IsCopy p F G (T j)) ∧ ∀ e, w e = ∑ j, c j * indZ (triEdges (T j)) e

/-- `w` has a physical certificate of cost at most `K`. -/
def PhysCostZ (p : V → Fin t) (F : Finset (Multiset (Fin t))) (G : SimpleGraph V)
    (w : Sym2 V → ℤ) (K : ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset V) (c : ι → ℤ),
    PhysCertZ p F G w T c ∧ ∑ j, |c j| ≤ K

omit [Fintype V] in
theorem physCertZ_indZ_iff {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {E : Finset (Sym2 V)} {ι : Type*} [Fintype ι] {T : ι → Finset V} {c : ι → ℤ} :
    PhysCertZ p F G (indZ E) T c ↔ PhysCert p F G E T c := Iff.rfl

omit [Fintype V] in
theorem physDivCost_iff_physCostZ {p : V → Fin t} {F : Finset (Multiset (Fin t))}
    {G : SimpleGraph V} {E : Finset (Sym2 V)} {K : ℤ} :
    PhysDivCost p F G E K ↔ PhysCostZ p F G (indZ E) K := Iff.rfl

omit [Fintype V] in
/-- A single copy certifies its own indicator at cost `1`. -/
theorem physCostZ_of_isCopy {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {s : Finset V} (hs : IsCopy p F G s) : PhysCostZ p F G (indZ (triEdges s)) 1 :=
  ⟨Unit, inferInstance, fun _ => s, fun _ => 1, ⟨fun _ => hs, fun e => by simp⟩, by simp⟩

omit [Fintype V] in
theorem PhysCostZ.zero (p : V → Fin t) (F : Finset (Multiset (Fin t))) (G : SimpleGraph V) :
    PhysCostZ p F G (0 : Sym2 V → ℤ) 0 :=
  ⟨Fin 0, inferInstance, fun j => absurd j.2 (Nat.not_lt_zero _), fun _ => 0,
    ⟨fun j => absurd j.2 (Nat.not_lt_zero _), fun e => by simp⟩, by simp⟩

omit [Fintype V] in
theorem PhysCostZ.mono {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {w : Sym2 V → ℤ} {K K' : ℤ} (h : PhysCostZ p F G w K) (hK : K ≤ K') :
    PhysCostZ p F G w K' := by
  obtain ⟨ι, hι, T, c, hc, hK₀⟩ := h
  exact ⟨ι, hι, T, c, hc, hK₀.trans hK⟩

omit [Fintype V] in
theorem PhysCostZ.congr {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {w w' : Sym2 V → ℤ} {K : ℤ} (h : PhysCostZ p F G w K) (hw : w = w') :
    PhysCostZ p F G w' K := hw ▸ h

omit [Fintype V] in
theorem PhysCostZ.add {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {w₁ w₂ : Sym2 V → ℤ} {K₁ K₂ : ℤ} (h₁ : PhysCostZ p F G w₁ K₁) (h₂ : PhysCostZ p F G w₂ K₂) :
    PhysCostZ p F G (w₁ + w₂) (K₁ + K₂) := by
  obtain ⟨ι₁, hι₁, T₁, c₁, ⟨hT₁, hw₁⟩, hK₁⟩ := h₁
  obtain ⟨ι₂, hι₂, T₂, c₂, ⟨hT₂, hw₂⟩, hK₂⟩ := h₂
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim T₁ T₂, Sum.elim c₁ c₂, ⟨?_, fun e => ?_⟩, ?_⟩
  · rintro (j | j)
    · exact hT₁ j
    · exact hT₂ j
  · rw [Pi.add_apply, hw₁ e, hw₂ e, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hK₁ hK₂

omit [Fintype V] in
theorem PhysCostZ.smul {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {w : Sym2 V → ℤ} {K : ℤ} (h : PhysCostZ p F G w K) (a : ℤ) :
    PhysCostZ p F G (a • w) (|a| * K) := by
  obtain ⟨ι, hι, T, c, ⟨hT, hw⟩, hK⟩ := h
  refine ⟨ι, hι, T, a • c, ⟨hT, fun e => ?_⟩, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, hw e, mul_sum]
    exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · calc ∑ j, |(a • c) j| = |a| * ∑ j, |c j| := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      _ ≤ |a| * K := mul_le_mul_of_nonneg_left hK (abs_nonneg a)

omit [Fintype V] in
theorem PhysCostZ.neg {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {w : Sym2 V → ℤ} {K : ℤ} (h : PhysCostZ p F G w K) : PhysCostZ p F G (-w) K := by
  have := h.smul (-1)
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at this

omit [Fintype V] in
theorem PhysCostZ.sub {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {w₁ w₂ : Sym2 V → ℤ} {K₁ K₂ : ℤ} (h₁ : PhysCostZ p F G w₁ K₁) (h₂ : PhysCostZ p F G w₂ K₂) :
    PhysCostZ p F G (w₁ - w₂) (K₁ + K₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

omit [Fintype V] in
theorem PhysCostZ.sum {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {ι : Type*} (s : Finset ι) (f : ι → Sym2 V → ℤ) (K : ι → ℤ)
    (h : ∀ i ∈ s, PhysCostZ p F G (f i) (K i)) :
    PhysCostZ p F G (∑ i ∈ s, f i) (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact PhysCostZ.zero p F G
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-! ### Physical ⇒ aggregate, for integer edge functions -/

/-- A physical certificate of an integer edge function yields aggregate divisibility. -/
theorem aggDivZ_of_physCertZ {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {w : Sym2 V → ℤ} {ι : Type*} [Fintype ι] {T : ι → Finset V} {c : ι → ℤ}
    (h : PhysCertZ p F G w T c) : AggDivZ p F w := by
  obtain ⟨hcopy, hid⟩ := h
  have hw : w = ∑ j, c j • indZ (triEdges (T j)) := by
    funext e; rw [hid e, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul]
  rw [hw]
  exact AggDivZ.sum univ _ fun j _ =>
    (aggDivZ_triEdges (hcopy j).1.card_eq (hcopy j).2).smul (c j)

theorem aggDivZ_of_physCostZ {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    {w : Sym2 V → ℤ} {K : ℤ} (h : PhysCostZ p F G w K) : AggDivZ p F w := by
  obtain ⟨ι, _, T, c, hc, _⟩ := h
  exact aggDivZ_of_physCertZ hc

end PartitionedTriangleAbsorption.BlowupB

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! # BlowupB.CompleteBlowup — complete blowups of a family, representatives, edge indicators

* `ind1 e` — integer indicator of a single edge; `indZ (triEdges {a,b,c})` as a sum of three;
* `AllowedPair F i j` — some type of `F` contains the pair `{i, j}`; `exists_third`;
* `IsCompleteBlowup p F G` — `G.Adj u v ↔ u ≠ v ∧ AllowedPair F (p u) (p v)`; every transversal
  triple of a type of `F` is a copy (`isCopy_of_complete`);
* `Reps p q` — `q` representatives in every class, with avoidance (`exists_avoid`) and a canonical
  representative `canon` of every class different from a given vertex;
* `MeetsReps`, `OnReps` — support predicates for integer edge functions, closed under the lattice
  operations.
-/

section

namespace PartitionedTriangleAbsorption.BlowupB

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}

/-! ### Single-edge indicators -/

/-- The integer indicator of a single edge. -/
def ind1 (e : Sym2 V) : Sym2 V → ℤ := indZ {e}

omit [Fintype V] in
theorem ind1_apply (e f : Sym2 V) : ind1 e f = if f = e then 1 else 0 := by
  simp [ind1, indZ]

omit [Fintype V] in
theorem ind1_self (e : Sym2 V) : ind1 e e = 1 := by simp [ind1_apply]

omit [Fintype V] in
theorem ind1_of_ne {e f : Sym2 V} (h : f ≠ e) : ind1 e f = 0 := by simp [ind1_apply, h]

omit [Fintype V] in
theorem ind1_swap (u v : V) : ind1 s(u, v) = ind1 s(v, u) := by
  rw [Sym2.eq_swap]

omit [Fintype V] in
theorem indZ_insert_of_notMem {e : Sym2 V} {E : Finset (Sym2 V)} (h : e ∉ E) :
    indZ (insert e E) = ind1 e + indZ E := by
  funext f
  simp only [indZ, ind1, Pi.add_apply, mem_insert, mem_singleton]
  by_cases hf : f = e
  · subst hf; simp [h]
  · simp [hf]

omit [Fintype V] in
theorem indZ_eq_sum_ind1 (E : Finset (Sym2 V)) : indZ E = ∑ e ∈ E, ind1 e := by
  classical
  induction E using Finset.induction_on with
  | empty => funext f; simp [indZ]
  | insert a s ha ih => rw [indZ_insert_of_notMem ha, sum_insert ha, ih]

omit [Fintype V] in
theorem indZ_triEdges_three {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    indZ (triEdges ({a, b, c} : Finset V)) = ind1 s(a, b) + ind1 s(a, c) + ind1 s(b, c) := by
  rw [triEdges_three hab hac hbc]
  have h1 : s(a, b) ∉ ({s(a, c), s(b, c)} : Finset (Sym2 V)) := by simp [hab, hac, hbc]
  have h2 : s(a, c) ∉ ({s(b, c)} : Finset (Sym2 V)) := by simp [hab, hac]
  rw [indZ_insert_of_notMem h1, indZ_insert_of_notMem h2, add_assoc]
  rfl

omit [Fintype V] in
theorem ind1_nonzero_iff {e f : Sym2 V} : ind1 e f ≠ 0 ↔ f = e := by
  rw [ind1_apply]; split_ifs with h <;> simp [h]

/-! ### Allowed pairs and complete blowups -/

/-- The pair of classes `{i, j}` is contained in some (3-element) type of `F`. -/
def AllowedPair (F : Finset (Multiset (Fin t))) (i j : Fin t) : Prop :=
  ∃ τ ∈ F, Multiset.card τ = 3 ∧ ({i, j} : Multiset (Fin t)) ≤ τ

theorem AllowedPair.symm {F : Finset (Multiset (Fin t))} {i j : Fin t}
    (h : AllowedPair F i j) : AllowedPair F j i := by
  obtain ⟨τ, hτ, hc, hle⟩ := h
  exact ⟨τ, hτ, hc, by rwa [Multiset.pair_comm]⟩

theorem three_swap23 {α : Type*} (x y z : α) : ({x, y, z} : Multiset α) = {x, z, y} := by
  show x ::ₘ y ::ₘ z ::ₘ 0 = x ::ₘ z ::ₘ y ::ₘ 0
  rw [Multiset.cons_swap y z]

theorem three_swap12 {α : Type*} (x y z : α) : ({x, y, z} : Multiset α) = {y, x, z} := by
  show x ::ₘ y ::ₘ z ::ₘ 0 = y ::ₘ x ::ₘ z ::ₘ 0
  rw [Multiset.cons_swap x y]

theorem pair_le_three_12 {α : Type*} (x y z : α) :
    ({x, y} : Multiset α) ≤ {x, y, z} := by
  show x ::ₘ y ::ₘ 0 ≤ x ::ₘ y ::ₘ z ::ₘ 0
  exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))

theorem pair_le_three_13 {α : Type*} (x y z : α) :
    ({x, z} : Multiset α) ≤ {x, y, z} := by
  rw [three_swap23]; exact pair_le_three_12 x z y

theorem pair_le_three_23 {α : Type*} (x y z : α) :
    ({y, z} : Multiset α) ≤ {x, y, z} := by
  show y ::ₘ z ::ₘ 0 ≤ x ::ₘ y ::ₘ z ::ₘ 0
  exact Multiset.le_cons_self _ _

theorem card_three {α : Type*} (x y z : α) : Multiset.card ({x, y, z} : Multiset α) = 3 := by
  simp

theorem allowedPair_of_three {F : Finset (Multiset (Fin t))} {i j k : Fin t}
    (h : ({i, j, k} : Multiset (Fin t)) ∈ F) :
    AllowedPair F i j ∧ AllowedPair F i k ∧ AllowedPair F j k :=
  ⟨⟨_, h, card_three i j k, pair_le_three_12 i j k⟩,
    ⟨_, h, card_three i j k, pair_le_three_13 i j k⟩,
    ⟨_, h, card_three i j k, pair_le_three_23 i j k⟩⟩

/-- An allowed pair extends to a type of `F`. -/
theorem exists_third {F : Finset (Multiset (Fin t))} {i j : Fin t} (h : AllowedPair F i j) :
    ∃ k, ({i, j, k} : Multiset (Fin t)) ∈ F := by
  obtain ⟨τ, hτ, hc, hle⟩ := h
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  have hu : Multiset.card u = 1 := by
    rw [Multiset.card_add] at hc; simp at hc; omega
  obtain ⟨k, rfl⟩ := Multiset.card_eq_one.mp hu
  exact ⟨k, hτ⟩

/-- A chosen third class completing an allowed pair. -/
noncomputable def third (F : Finset (Multiset (Fin t))) (i j : Fin t) (h : AllowedPair F i j) :
    Fin t :=
  Classical.choose (exists_third h)

theorem third_spec (F : Finset (Multiset (Fin t))) (i j : Fin t) (h : AllowedPair F i j) :
    ({i, j, third F i j h} : Multiset (Fin t)) ∈ F :=
  Classical.choose_spec (exists_third h)

/-- `G` is the **complete `F`-blowup** of the partition `p`: two distinct vertices are adjacent
iff their pair of classes is contained in a type of `F`. -/
def IsCompleteBlowup (p : V → Fin t) (F : Finset (Multiset (Fin t))) (G : SimpleGraph V) :
    Prop :=
  ∀ u v, G.Adj u v ↔ u ≠ v ∧ AllowedPair F (p u) (p v)

omit [Fintype V] in
/-- Every transversal triple of a type of `F` is a copy in the complete blowup. -/
theorem isCopy_of_complete {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    (hG : IsCompleteBlowup p F G) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hτ : ({p a, p b, p c} : Multiset (Fin t)) ∈ F) : IsCopy p F G {a, b, c} := by
  obtain ⟨h12, h13, h23⟩ := allowedPair_of_three hτ
  refine ⟨?_, by rw [map_three p hab hac hbc]; exact hτ⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩⟩
  intro x hx y hy hxy
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rw [hG]
  refine ⟨hxy, ?_⟩
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact h12
  · exact h13
  · exact h12.symm
  · exact absurd rfl hxy
  · exact h23
  · exact h13.symm
  · exact h23.symm
  · exact absurd rfl hxy

omit [Fintype V] [DecidableEq V] in
/-- Edges of a complete blowup are allowed pairs. -/
theorem allowedPair_of_adj {p : V → Fin t} {F : Finset (Multiset (Fin t))} {G : SimpleGraph V}
    (hG : IsCompleteBlowup p F G) {u v : V} (h : G.Adj u v) : AllowedPair F (p u) (p v) :=
  ((hG u v).mp h).2

/-! ### Representatives -/

/-- `q` representatives in every class of `p`, pairwise distinct. -/
structure Reps (p : V → Fin t) (q : ℕ) where
  rep : Fin t → Fin q → V
  inj : ∀ i a i' a', rep i a = rep i' a' → i = i' ∧ a = a'
  cls : ∀ i a, p (rep i a) = i

namespace Reps

variable {p : V → Fin t} {q : ℕ} (R : Reps p q)

/-- The set of all representatives. -/
def set : Finset V := univ.image (fun x : Fin t × Fin q => R.rep x.1 x.2)

omit [Fintype V] in
theorem rep_mem (i : Fin t) (a : Fin q) : R.rep i a ∈ R.set :=
  mem_image.mpr ⟨(i, a), mem_univ _, rfl⟩

omit [Fintype V] in
theorem mem_set_iff {v : V} : v ∈ R.set ↔ ∃ i a, R.rep i a = v := by
  simp [Reps.set]

omit [Fintype V] [DecidableEq V] in
theorem rep_ne_of_cls_ne {i : Fin t} {a : Fin q} {v : V} (h : p v ≠ i) : R.rep i a ≠ v := by
  intro hv; apply h; rw [← hv, R.cls]

omit [Fintype V] [DecidableEq V] in
theorem rep_inj_right {i : Fin t} {a a' : Fin q} (h : R.rep i a = R.rep i a') : a = a' :=
  (R.inj i a i a' h).2

omit [Fintype V] in
/-- Pigeonhole: a representative of class `i` avoiding any set of fewer than `q` vertices. -/
theorem exists_avoid (i : Fin t) (S : Finset V) (hS : S.card < q) : ∃ a, R.rep i a ∉ S := by
  by_contra h
  push_neg at h
  have hsub : univ.image (R.rep i) ⊆ S := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hv
    exact h a
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ (fun a a' h => R.rep_inj_right h), card_univ,
    Fintype.card_fin] at hcard
  omega

/-- The canonical representative of class `i` different from `v` (needs `2 ≤ q`). -/
noncomputable def canon (hq : 2 ≤ q) (i : Fin t) (v : V) : V :=
  if R.rep i ⟨0, by omega⟩ = v then R.rep i ⟨1, by omega⟩ else R.rep i ⟨0, by omega⟩

omit [Fintype V] in
theorem canon_mem (hq : 2 ≤ q) (i : Fin t) (v : V) : R.canon hq i v ∈ R.set := by
  unfold canon; split_ifs <;> exact R.rep_mem _ _

omit [Fintype V] in
theorem canon_cls (hq : 2 ≤ q) (i : Fin t) (v : V) : p (R.canon hq i v) = i := by
  unfold canon; split_ifs <;> exact R.cls _ _

omit [Fintype V] in
theorem canon_ne (hq : 2 ≤ q) (i : Fin t) (v : V) : R.canon hq i v ≠ v := by
  unfold canon
  split_ifs with h
  · intro h'
    have := R.rep_inj_right (h.trans h'.symm)
    simp at this
  · exact h

omit [Fintype V] in
/-- A non-representative sees the representative of index `0` as its canonical one. -/
theorem canon_of_notMem (hq : 2 ≤ q) (i : Fin t) {v : V} (hv : v ∉ R.set) :
    R.canon hq i v = R.rep i ⟨0, by omega⟩ := by
  unfold canon
  rw [if_neg]
  intro h; exact hv (h ▸ R.rep_mem _ _)

end Reps

/-! ### Support predicates -/

/-- Every edge in the support of `w` contains a representative. -/
def MeetsReps {p : V → Fin t} {q : ℕ} (R : Reps p q) (w : Sym2 V → ℤ) : Prop :=
  ∀ e, w e ≠ 0 → ∃ r ∈ R.set, r ∈ e

/-- Every edge in the support of `w` has both endpoints among the representatives. -/
def OnReps {p : V → Fin t} {q : ℕ} (R : Reps p q) (w : Sym2 V → ℤ) : Prop :=
  ∀ e, w e ≠ 0 → ∀ x ∈ e, x ∈ R.set

section Support

variable {p : V → Fin t} {q : ℕ} {R : Reps p q}

omit [Fintype V] in
theorem MeetsReps.zero : MeetsReps R (0 : Sym2 V → ℤ) := fun _ h => absurd rfl h

omit [Fintype V] in
theorem MeetsReps.add {w₁ w₂ : Sym2 V → ℤ} (h₁ : MeetsReps R w₁) (h₂ : MeetsReps R w₂) :
    MeetsReps R (w₁ + w₂) := by
  intro e he
  by_cases h : w₁ e = 0
  · exact h₂ e (by simpa [h] using he)
  · exact h₁ e h

omit [Fintype V] in
theorem MeetsReps.neg {w : Sym2 V → ℤ} (h : MeetsReps R w) : MeetsReps R (-w) :=
  fun e he => h e (by simpa using he)

omit [Fintype V] in
theorem MeetsReps.sub {w₁ w₂ : Sym2 V → ℤ} (h₁ : MeetsReps R w₁) (h₂ : MeetsReps R w₂) :
    MeetsReps R (w₁ - w₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

omit [Fintype V] in
theorem MeetsReps.smul {w : Sym2 V → ℤ} (h : MeetsReps R w) (a : ℤ) : MeetsReps R (a • w) :=
  fun e he => h e (by intro h0; apply he; simp [h0])

omit [Fintype V] in
theorem MeetsReps.sum {ι : Type*} (s : Finset ι) (f : ι → Sym2 V → ℤ)
    (h : ∀ i ∈ s, MeetsReps R (f i)) : MeetsReps R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact MeetsReps.zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

omit [Fintype V] in
theorem MeetsReps.ind1 {e : Sym2 V} (h : ∃ r ∈ R.set, r ∈ e) : MeetsReps R (ind1 e) := by
  intro f hf
  rw [ind1_nonzero_iff] at hf
  subst hf; exact h

omit [Fintype V] in
theorem OnReps.zero : OnReps R (0 : Sym2 V → ℤ) := fun _ h => absurd rfl h

omit [Fintype V] in
theorem OnReps.add {w₁ w₂ : Sym2 V → ℤ} (h₁ : OnReps R w₁) (h₂ : OnReps R w₂) :
    OnReps R (w₁ + w₂) := by
  intro e he
  by_cases h : w₁ e = 0
  · exact h₂ e (by simpa [h] using he)
  · exact h₁ e h

omit [Fintype V] in
theorem OnReps.neg {w : Sym2 V → ℤ} (h : OnReps R w) : OnReps R (-w) :=
  fun e he => h e (by simpa using he)

omit [Fintype V] in
theorem OnReps.sub {w₁ w₂ : Sym2 V → ℤ} (h₁ : OnReps R w₁) (h₂ : OnReps R w₂) :
    OnReps R (w₁ - w₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

omit [Fintype V] in
theorem OnReps.smul {w : Sym2 V → ℤ} (h : OnReps R w) (a : ℤ) : OnReps R (a • w) :=
  fun e he => h e (by intro h0; apply he; simp [h0])

omit [Fintype V] in
theorem OnReps.sum {ι : Type*} (s : Finset ι) (f : ι → Sym2 V → ℤ)
    (h : ∀ i ∈ s, OnReps R (f i)) : OnReps R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact OnReps.zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

omit [Fintype V] in
theorem OnReps.ind1 {u v : V} (hu : u ∈ R.set) (hv : v ∈ R.set) : OnReps R (ind1 s(u, v)) := by
  intro f hf
  rw [ind1_nonzero_iff] at hf
  subst hf
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hu
  · exact hv

omit [Fintype V] in
theorem OnReps.meetsReps {w : Sym2 V → ℤ} (h : OnReps R w) : MeetsReps R w := by
  intro e he
  induction e using Sym2.ind with
  | _ x y => exact ⟨x, h _ he x (Sym2.mem_mk_left x y), Sym2.mem_mk_left x y⟩

end Support

end PartitionedTriangleAbsorption.BlowupB

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! # Signed physical transport in the nonextremal branch

Each step between opposite edges of a physical K4 costs four signed triangles.
Composing the previously constructed paths gives cost at most 116. This is an
integer certificate, not a nonnegative packing or a simultaneous absorber.
-/

section

namespace PartitionedTriangleAbsorption.SignedTransportStage265

open Finset BlowupB OnePart OppositeEdgeTransportStage259

variable {V : Type*} [DecidableEq V]

theorem triangle_cost (G : SimpleGraph V) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    PhysCostZ part1 triFam G (indZ (triEdges {u, v, w})) 1 := by
  apply physCostZ_of_isCopy
  refine ⟨SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩, ?_⟩
  rw [map_three part1 huv.ne huw.ne hvw.ne]
  simp [part1, triFam]

theorem k4_transport_cost (G : SimpleGraph V) {u v a b : V}
    (huv : G.Adj u v) (hab : G.Adj a b)
    (hua : G.Adj u a) (hub : G.Adj u b)
    (hva : G.Adj v a) (hvb : G.Adj v b) :
    PhysCostZ part1 triFam G ((2 : ℤ) • (ind1 s(u, v) - ind1 s(a, b))) 4 := by
  have h := ((triangle_cost G huv hua hva).add (triangle_cost G huv hub hvb)).sub
    ((triangle_cost G hua hub hab).add (triangle_cost G hva hvb hab))
  apply h.congr
  rw [indZ_triEdges_three huv.ne hua.ne hva.ne,
    indZ_triEdges_three huv.ne hub.ne hvb.ne,
    indZ_triEdges_three hua.ne hub.ne hab.ne,
    indZ_triEdges_three hva.ne hvb.ne hab.ne]
  funext e
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem opposite_transport_cost (G : SimpleGraph V) {f g : G.edgeSet}
    (h : (oppositeEdgeGraph G).Adj f g) :
    PhysCostZ part1 triFam G ((2 : ℤ) • (ind1 f.val - ind1 g.val)) 4 := by
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  induction f using Sym2.ind with
  | _ u v =>
    induction g using Sym2.ind with
    | _ a b =>
      exact k4_transport_cost G hf hg
        (h.2 u (by simp) a (by simp)) (h.2 u (by simp) b (by simp))
        (h.2 v (by simp) a (by simp)) (h.2 v (by simp) b (by simp))

theorem walk_transport_cost (G : SimpleGraph V) {f g : G.edgeSet}
    (p : (oppositeEdgeGraph G).Walk f g) :
    PhysCostZ part1 triFam G ((2 : ℤ) • (ind1 f.val - ind1 g.val))
      (4 * (p.length : ℤ)) := by
  induction p with
  | nil => simpa using PhysCostZ.zero part1 triFam G
  | @cons f h g hfh p ih =>
    have hc := (opposite_transport_cost G hfh).add ih
    have hv : (2 : ℤ) • (ind1 f.val - ind1 h.val) +
        (2 : ℤ) • (ind1 h.val - ind1 g.val) =
        (2 : ℤ) • (ind1 f.val - ind1 g.val) := by
      funext e
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simpa [SimpleGraph.Walk.length_cons, Nat.cast_add, mul_add, add_comm] using hc.congr hv

variable [Fintype V]

open scoped Classical in
/-- Every doubled edge difference has a physical signed certificate of cost
at most 116, obtained from the graph hypotheses rather than assumed. -/
theorem nonextremal_transport_cost (G : SimpleGraph V) [DecidableRel G.Adj]
    (a e : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (he : 0 ≤ e)
    (hn : 0 < Fintype.card V) (hsmall : 1000000 * e ≤ a * a)
    (hdeg : ∀ w, (Fintype.card V : ℝ) ≤ G.degree w + (1 / 4 + e) * Fintype.card V)
    (hnot : ¬ ((1 - a) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ)))
    {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) :
    PhysCostZ part1 triFam G ((2 : ℤ) • (ind1 s(u, v) - ind1 s(x, y))) 116 := by
  obtain ⟨p, _, hp⟩ := QuantitativeTransportStage264.nonextremal_walk_lt_thirty
    G a e ha ha1 he hn hsmall hdeg hnot huv hxy
  exact (walk_transport_cost G p).mono (by omega)

end PartitionedTriangleAbsorption.SignedTransportStage265

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! # Transport avoiding previously used edges

Deleting a graph of maximum degree at most beta^2 n / 10^8 preserves enough
degree and nonextremality for signed transport. The certificate is built in
G minus F itself. Vertex deletion and simultaneous congestion are not asserted.
-/

section

namespace PartitionedTriangleAbsorption.DeletedTransportStage266

open Finset BlowupB OnePart

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem degree_le_deleted_add (G F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj] (v : V) :
    G.degree v ≤ (G \ F).degree v + F.degree v := by
  classical
  have hs : G.neighborFinset v ⊆ (G \ F).neighborFinset v ∪ F.neighborFinset v := by
    intro w hw
    by_cases hf : F.Adj v w
    · exact mem_union_right _ (by simpa using hf)
    · exact mem_union_left _ (by simpa using And.intro (G.mem_neighborFinset v w |>.mp hw) hf)
  exact (card_le_card hs).trans (card_union_le _ _)

open scoped Classical in
/-- Extremality of a spanning subgraph transfers to its supergraph when the
lost degree fits inside the change in the extremality parameter. -/
theorem extremal_transfer (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G)
    (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ v, (G.degree v : ℝ) ≤ H.degree v + (b - a) * Fintype.card V)
    (h : (1 - a) * Fintype.card V ≤
      ((univ.filter (fun w => (H.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((H.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ)) :
    (1 - b) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + b) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - b) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ) := by
  classical
  have hn : (0 : ℝ) ≤ Fintype.card V := by positivity
  constructor
  · have hc := card_le_card (show
        univ.filter (fun w => (H.degree w : ℝ) ≤ (3 / 4 + a) * Fintype.card V) ⊆
        univ.filter (fun w => (G.degree w : ℝ) ≤ (3 / 4 + b) * Fintype.card V) from by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      linarith [hd w])
    have hc' : ((univ.filter (fun w => (H.degree w : ℝ) ≤
        (3 / 4 + a) * Fintype.card V)).card : ℝ) ≤
        (univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + b) * Fintype.card V)).card := by exact_mod_cast hc
    nlinarith [h.1, mul_nonneg (sub_nonneg.mpr hab) hn]
  · obtain ⟨T, hT⟩ := h.2
    refine ⟨T, ?_⟩
    have hc := card_le_card (filter_subset_filter
      (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)
      (SimpleGraph.edgeFinset_mono hHG))
    have hc' : ((H.edgeFinset.filter
        (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ) ≤
        (G.edgeFinset.filter
        (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card := by
      exact_mod_cast hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (Fintype.card V : ℝ))]

open scoped Classical in
/-- Physical signed transport avoiding every edge of F. -/
theorem transport_avoiding_edges (G F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj]
    (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (hn : 0 < Fintype.card V)
    (hdeg : ∀ w, (3 / 4 : ℝ) * Fintype.card V ≤ G.degree w)
    (hF : ∀ w, (F.degree w : ℝ) ≤ b ^ 2 / 100000000 * Fintype.card V)
    (hnot : ¬ ((1 - b) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + b) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - b) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ)))
    {u v x y : V} (huv : (G \ F).Adj u v) (hxy : (G \ F).Adj x y) :
    PhysCostZ part1 triFam (G \ F)
      ((2 : ℤ) • (ind1 s(u, v) - ind1 s(x, y))) 116 := by
  classical
  have hbudget : b ^ 2 / 100000000 ≤ b - b / 4 := by nlinarith
  have hloss : ∀ w, (G.degree w : ℝ) ≤ (G \ F).degree w +
      b ^ 2 / 100000000 * Fintype.card V := by
    intro w
    have hd : (G.degree w : ℝ) ≤ (G \ F).degree w + F.degree w := by
      exact_mod_cast degree_le_deleted_add G F w
    linarith [hF w]
  apply SignedTransportStage265.nonextremal_transport_cost (G \ F)
    (b / 4) (b ^ 2 / 100000000) (by positivity) (by linarith) (by positivity)
    hn (by nlinarith [sq_nonneg b]) _ _ huv hxy
  · intro w
    linarith [hloss w, hdeg w]
  · intro hext
    apply hnot
    apply extremal_transfer G (G \ F) sdiff_le (b / 4) b (by linarith) _ hext
    intro w
    have hscale := mul_le_mul_of_nonneg_right hbudget
      (show (0 : ℝ) ≤ Fintype.card V by positivity)
    linarith [hloss w]

end PartitionedTriangleAbsorption.DeletedTransportStage266

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

/-! # Transport after deleting vertices and edges

The retained vertex subtype is explicit. No degree bound on the edges
incident with deleted vertices is assumed.
-/

section

namespace PartitionedTriangleAbsorption.VertexTransportStage268

open Finset BlowupB OnePart

theorem deletion_margins (b z d : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (hz : 0 ≤ z)
    (hzsmall : 100000000 * z ≤ b ^ 2) (hdsmall : 100000000 * d ≤ b ^ 2) :
    0 < 1 - z ∧
    b ^ 2 / 20000000 * (1 - z) ≥ z / 4 + d ∧
    (1 - b / 4) * (1 - z) ≥ 1 - b ∧
    (3 / 4 + b / 4) * (1 - z) + z + d ≤ 3 / 4 + b ∧
    (1 - b / 4) * (1 - z) ^ 2 ≥ 1 - b := by
  have hb2 : b ^ 2 ≤ b := by nlinarith
  have hz1 : z ≤ 1 / 2 := by nlinarith
  have hzb : 100000000 * z ≤ b := hzsmall.trans hb2
  have hdb : 100000000 * d ≤ b := hdsmall.trans hb2
  have hbz := mul_nonneg hb.le hz
  have he := mul_nonneg (sq_nonneg b) (show 0 ≤ 1 / 2 - z by linarith)
  have hsq := mul_nonneg (show 0 ≤ 1 - b / 4 by linarith) (sq_nonneg z)
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩ <;> nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
open scoped Classical in
theorem degree_induce_loss (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : (↑U : Set V)) :
    G.degree v.val + U.card ≤ (G.induce (↑U : Set V)).degree v + Fintype.card V := by
  classical
  have hc := card_union_add_card_inter U (G.neighborFinset v.val)
  have hu := card_le_univ (s := U ∪ G.neighborFinset v.val)
  have heq : U ∩ G.neighborFinset v.val = U.filter (G.Adj v.val) := by
    ext w
    simp
  rw [heq, ← GoodRemaindersStage261.induced_degree_eq_filter G U v,
    SimpleGraph.card_neighborFinset_eq_degree] at hc
  omega

open scoped Classical in
theorem cut_induce_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (T : Finset (↑U : Set V)) :
    ((G.induce (↑U : Set V)).edgeFinset.filter
      (fun e => ∃ x y, e = s(x,y) ∧ x ∈ T ∧ y ∉ T)).card ≤
    (G.edgeFinset.filter
      (fun e => ∃ x y, e = s(x,y) ∧ x ∈ T.image Subtype.val ∧
        y ∉ T.image Subtype.val)).card := by
  classical
  apply card_le_card_of_injOn (fun e => e.map Subtype.val)
  · intro e he
    obtain ⟨heG, x, y, rfl, hx, hy⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨?_, x.val, y.val, rfl, mem_image.mpr ⟨x,hx,rfl⟩, ?_⟩
    · simpa using heG
    · intro hy'
      obtain ⟨w, hw, hwv⟩ := mem_image.mp hy'
      exact hy (Subtype.val_injective hwv ▸ hw)
  · intro e he f hf hef
    exact (Sym2.map.injective Subtype.val_injective) hef

set_option maxHeartbeats 800000 in
-- Nonlinear rescaling of the induced graph and both extremality witnesses.
open scoped Classical in
/-- Simultaneous exclusion: the certificate lives on the retained vertices
and uses only edges outside the forbidden graph. -/
theorem transport_avoiding_vertices_edges (G F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj] (U : Finset V)
    (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (hn : 0 < Fintype.card V)
    (hU : (Fintype.card V : ℝ) - U.card ≤ b ^ 2 / 100000000 * Fintype.card V)
    (hdeg : ∀ w, (3 / 4 : ℝ) * Fintype.card V ≤ G.degree w)
    (hF : ∀ w, (F.degree w : ℝ) ≤ b ^ 2 / 100000000 * Fintype.card V)
    (hnot : ¬ ((1 - b) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤
        (3 / 4 + b) * Fintype.card V)).card : ℝ) ∧
      ∃ T : Finset V, (1 - b) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
        ((G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ)))
    {u v x y : (↑U : Set V)}
    (huv : ((G \ F).induce (↑U : Set V)).Adj u v)
    (hxy : ((G \ F).induce (↑U : Set V)).Adj x y) :
    PhysCostZ part1 triFam ((G \ F).induce (↑U : Set V))
      ((2 : ℤ) • (ind1 s(u,v) - ind1 s(x,y))) 116 := by
  classical
  let n : ℝ := Fintype.card V
  let N : ℝ := U.card
  let z := (n-N)/n
  let d := b^2/100000000
  let H := (G \ F).induce (↑U : Set V)
  have hnpos : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hNle : N ≤ n := by dsimp [N,n]; exact_mod_cast card_le_univ (s := U)
  have hzrel : z*n = n-N := div_mul_cancel₀ _ hnpos.ne'
  have hNrel : (1-z)*n = N := by nlinarith [hzrel]
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hNle) hnpos.le
  have hzs : 100000000*z ≤ b^2 := by
    apply (mul_le_mul_iff_left₀ hnpos).mp
    dsimp [n,N] at hzrel ⊢
    nlinarith [hU]
  obtain ⟨hpos, he, hcount, hhigh, hcut⟩ :=
    deletion_margins b z d hb hb1 hz hzs (by dsimp [d]; linarith)
  have hcard : (Fintype.card (↑U : Set V) : ℝ) = N := by simp [N]
  have hNpos : 0 < N := by rw [← hNrel]; positivity
  have hlos (w : (↑U : Set V)) :
      (G.degree w.val : ℝ) ≤ H.degree w + (z+d)*n := by
    have h1 : (G.degree w.val : ℝ) ≤ (G \ F).degree w.val + F.degree w.val := by
      exact_mod_cast DeletedTransportStage266.degree_le_deleted_add G F w.val
    have h2 : ((G \ F).degree w.val : ℝ) + N ≤ H.degree w + n := by
      dsimp [N,H,n]
      exact_mod_cast degree_induce_loss (G \ F) U w
    have hf : (F.degree w.val : ℝ) ≤ d*n := hF w.val
    nlinarith [hzrel]
  apply SignedTransportStage265.nonextremal_transport_cost H (b/4) (b^2/20000000)
    (by positivity) (by linarith) (by positivity) _ (by nlinarith [sq_nonneg b]) _ _ huv hxy
  · have : (0 : ℝ) < Fintype.card (↑U : Set V) := by rwa [hcard]
    exact_mod_cast this
  · intro w
    rw [hcard]
    have hscaled := mul_le_mul_of_nonneg_right he hnpos.le
    rw [mul_assoc, hNrel] at hscaled
    have hw : (3/4:ℝ)*n ≤ G.degree w.val := hdeg w.val
    nlinarith [hlos w, hzrel]
  · intro hext
    apply hnot
    have hscaleCount := mul_le_mul_of_nonneg_right hcount hnpos.le
    rw [mul_assoc, hNrel] at hscaleCount
    have hscaleHigh := mul_le_mul_of_nonneg_right hhigh hnpos.le
    have hscaleCut := mul_le_mul_of_nonneg_right hcut (sq_nonneg n)
    have hcutN : (1-b)*n^2 ≤ (1-b/4)*N^2 := by
      rw [← hNrel]
      nlinarith [hscaleCut]
    constructor
    · let L := univ.filter (fun w : (↑U : Set V) =>
        (H.degree w : ℝ) ≤ (3/4+b/4)*Fintype.card (↑U : Set V))
      have hsub : L.image Subtype.val ⊆ univ.filter (fun w =>
          (G.degree w : ℝ) ≤ (3/4+b)*Fintype.card V) := by
        intro w hw
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
        have hv' : (H.degree v : ℝ) ≤ (3/4+b/4)*N := by
          simpa only [L, mem_filter, mem_univ, true_and, hcard] using hv
        simp only [mem_filter, mem_univ, true_and]
        change (G.degree v.val : ℝ) ≤ (3/4+b)*n
        nlinarith [hlos v, hNrel]
      have hc := card_le_card hsub
      rw [card_image_iff.mpr (fun _ _ _ _ h => Subtype.val_injective h)] at hc
      have hc' : (L.card : ℝ) ≤ (univ.filter (fun w =>
          (G.degree w : ℝ) ≤ (3/4+b)*Fintype.card V)).card := by exact_mod_cast hc
      have hel : (1-b/4)*N ≤ (L.card : ℝ) := by simpa only [L,hcard] using hext.1
      exact hscaleCount.trans (hel.trans hc')
    · obtain ⟨T,hT⟩ := hext.2
      refine ⟨T.image Subtype.val, ?_⟩
      have hc := cut_induce_le (G \ F) U T
      have hc2 : ((@SimpleGraph.edgeFinset V (G \ F) (G \ F).fintypeEdgeSet).filter
          (fun edge => ∃ x y, edge = s(x,y) ∧
            x ∈ T.image Subtype.val ∧ y ∉ T.image Subtype.val)).card ≤
          (G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x,y) ∧
            x ∈ T.image Subtype.val ∧ y ∉ T.image Subtype.val)).card := by
        apply card_le_card
        intro edge hedge
        obtain ⟨he, x, y, rfl, hx, hy⟩ := mem_filter.mp hedge
        refine mem_filter.mpr ⟨?_, x, y, rfl, hx, hy⟩
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
        exact he.1
      have hc' : ((H.edgeFinset.filter (fun edge => ∃ x y,
          edge = s(x,y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ) ≤
          (G.edgeFinset.filter (fun edge => ∃ x y,
          edge = s(x,y) ∧ x ∈ T.image Subtype.val ∧ y ∉ T.image Subtype.val)).card := by
        exact_mod_cast hc.trans hc2
      rw [hcard] at hT
      change (1-b)*n^2/4 ≤ _
      linarith

end PartitionedTriangleAbsorption.VertexTransportStage268

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Robust parity filling of physical quadrilaterals (Stage 256, formalized)

For a finite simple graph `G` on `n` vertices with `n ≤ deg v + (1/4 + ε) n` for every `v`
(i.e. `δ(G) ≥ (3/4 - ε) n`), `0 ≤ ε ≤ 1/20`, which is not `a`-extremal for some `a ≥ 8ε`
(raw Definition 12.2 formula, as in Stage 265), every physical closed walk `a b c d` of length
four is, modulo two, a sum of at most `28` actual triangles of `G`:
`[ab] + [bc] + [cd] + [da] = g + 2 h`, where `g` has a physical `PhysCostZ` certificate of cost
`≤ 28` and `h` is an integer edge function supported on `E(G)`.

The proof is the alternative of Stage 256: either `b, d` are joined by a path in the common link
`G[N(a) ∩ N(c)]`, or `a, c` by a path in `G[N(b) ∩ N(d)]`; if both fail, `G` is extremal.  Paths
have length `≤ 14` (closed neighbourhoods along a shortest path).  Note that the extremality
margin needed is only `8ε ≤ a` (the note uses `32ε`).
-/

namespace NashWilliams18.ParityFill

open Finset PartitionedTriangleAbsorption PartitionedTriangleAbsorption.BlowupB
  PartitionedTriangleAbsorption.OnePart

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An integer edge function supported on the edges of `G`. -/
def GEdge (G : SimpleGraph V) (h : Sym2 V → ℤ) : Prop := ∀ e, h e ≠ 0 → e ∈ G.edgeSet

omit [Fintype V] [DecidableEq V] in
theorem GEdge.zero (G : SimpleGraph V) : GEdge G (0 : Sym2 V → ℤ) := fun _ h => (h rfl).elim

omit [Fintype V] [DecidableEq V] in
theorem GEdge.add {G : SimpleGraph V} {f g : Sym2 V → ℤ} (hf : GEdge G f) (hg : GEdge G g) :
    GEdge G (f + g) := by
  intro e he
  by_contra hn
  exact he (by simp [show f e = 0 by by_contra h; exact hn (hf e h),
    show g e = 0 by by_contra h; exact hn (hg e h)])

omit [Fintype V] [DecidableEq V] in
theorem GEdge.neg {G : SimpleGraph V} {f : Sym2 V → ℤ} (hf : GEdge G f) : GEdge G (-f) :=
  fun e he => hf e (by simpa using he)

omit [Fintype V] [DecidableEq V] in
theorem GEdge.sub {G : SimpleGraph V} {f g : Sym2 V → ℤ} (hf : GEdge G f) (hg : GEdge G g) :
    GEdge G (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

omit [Fintype V] [DecidableEq V] in
theorem GEdge.smul {G : SimpleGraph V} {f : Sym2 V → ℤ} (hf : GEdge G f) (c : ℤ) :
    GEdge G (c • f) := fun e he => hf e (by
  intro h0; apply he; simp [h0])

omit [Fintype V] [DecidableEq V] in
theorem GEdge.sum {G : SimpleGraph V} {ι : Type*} (s : Finset ι) (f : ι → Sym2 V → ℤ)
    (h : ∀ i ∈ s, GEdge G (f i)) : GEdge G (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GEdge.zero G
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

omit [Fintype V] in
theorem GEdge.ind1 {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : GEdge G (ind1 s(u, v)) := by
  intro e he
  rw [ind1_apply] at he
  split_ifs at he with hh
  · subst hh; exact h
  · exact (he rfl).elim

open scoped Classical in
/-- The raw `a`-extremality formula of Definition 12.2 (verbatim as in Stage 265). -/
def ExtrF (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) : Prop :=
  (1 - a) * Fintype.card V ≤
      ((univ.filter (fun w => (G.degree w : ℝ) ≤ (3 / 4 + a) * Fintype.card V)).card : ℝ) ∧
    ∃ T : Finset V, (1 - a) * (Fintype.card V : ℝ) ^ 2 / 4 ≤
      ((G.edgeFinset.filter (fun edge => ∃ x y, edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ)

/-- The common link of `r, s`. -/
def link (G : SimpleGraph V) [DecidableRel G.Adj] (r s : V) : Finset V :=
  univ.filter (fun x => G.Adj r x ∧ G.Adj s x)

/-- The two spokes from `r, s` to `x`. -/
def spoke (r s x : V) : Sym2 V → ℤ := ind1 s(r, x) + ind1 s(s, x)

/-- The closed walk `a b c d` as an integer edge function. -/
def quad (a b c d : V) : Sym2 V → ℤ := ind1 s(a, b) + ind1 s(b, c) + ind1 s(c, d) + ind1 s(d, a)

omit [Fintype V] in
/-- A triangle has a physical certificate of cost `1`. -/
theorem tri_cost (G : SimpleGraph V) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    PhysCostZ part1 triFam G (ind1 s(u, v) + ind1 s(u, w) + ind1 s(v, w)) 1 := by
  have h := SignedTransportStage265.triangle_cost G huv huw hvw
  rwa [indZ_triEdges_three huv.ne huw.ne hvw.ne] at h

/-- **Filling along a link path.** A walk `x → y` in the common link of `r, s` gives
`spoke x + spoke y = g + 2h` with `g` of cost `≤ 2·length`. -/
theorem link_walk_fill (G : SimpleGraph V) [DecidableRel G.Adj] (r s : V) :
    ∀ {x y : (↑(link G r s) : Set V)} (p : (G.induce (↑(link G r s) : Set V)).Walk x y),
    ∃ g h : Sym2 V → ℤ, PhysCostZ part1 triFam G g (2 * (p.length : ℤ)) ∧ GEdge G h ∧
      spoke r s x.val + spoke r s y.val = g + (2 : ℤ) • h := by
  intro x y p
  induction p with
  | nil =>
    rename_i x
    have hx := (mem_filter.mp (show x.val ∈ link G r s from x.property)).2
    refine ⟨0, spoke r s x.val, by simpa using PhysCostZ.zero part1 triFam G,
      (GEdge.ind1 hx.1).add (GEdge.ind1 hx.2), ?_⟩
    funext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  | @cons x z y hxz p ih =>
    obtain ⟨g, h, hg, hh, he⟩ := ih
    have hx := (mem_filter.mp (show x.val ∈ link G r s from x.property)).2
    have hz := (mem_filter.mp (show z.val ∈ link G r s from z.property)).2
    have hxz' : G.Adj x.val z.val := hxz
    have t1 := tri_cost G hx.1 hz.1 hxz'
    have t2 := tri_cost G hx.2 hz.2 hxz'
    refine ⟨_ + _ + g, h - ind1 s(x.val, z.val) - spoke r s z.val,
      ((t1.add t2).add hg).mono (by rw [SimpleGraph.Walk.length_cons]; push_cast; linarith), ?_, ?_⟩
    · exact (hh.sub (GEdge.ind1 hxz')).sub ((GEdge.ind1 hz.1).add (GEdge.ind1 hz.2))
    · have he' := congrFun he
      funext e
      have := he' e
      simp only [spoke, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
      linarith

/-! ### Splitting a link that does not connect two of its vertices -/

/-- If `x, y ∈ L` are not joined in `G[L]`, then (with `q`-bounded non-degrees) every `u ∈ L`
has degree `≤ n - |L| + q`, at most `q` neighbours in `L`, and is not adjacent to both `x, y`. -/
theorem link_split (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℝ)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + q) (L : Finset V)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L)
    (hnr : ¬ (G.induce (↑L : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∀ u ∈ L, (G.degree u : ℝ) ≤ Fintype.card V - L.card + q ∧
      ((L.filter (G.Adj u)).card : ℝ) ≤ q ∧ ¬ (G.Adj x u ∧ G.Adj y u) := by
  classical
  let H := G.induce (↑L : Set V)
  let A := L.filter (fun z => ∃ hz : z ∈ L, H.Reachable ⟨x, hx⟩ ⟨z, hz⟩)
  let B := L \ A
  have hAL : A ⊆ L := filter_subset _ _
  have hxA : x ∈ A := mem_filter.mpr ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
  have hyB : y ∈ B := by
    refine mem_sdiff.mpr ⟨hy, fun h => ?_⟩
    obtain ⟨_, hz, hr⟩ := mem_filter.mp h
    exact hnr hr
  -- no edges between `A` and `B`
  have hnoAB : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv huv
    obtain ⟨huL, _, hr⟩ := mem_filter.mp hu
    obtain ⟨hvL, hvA⟩ := mem_sdiff.mp hv
    apply hvA
    refine mem_filter.mpr ⟨hvL, hvL, hr.trans ?_⟩
    exact (show H.Adj ⟨u, huL⟩ ⟨v, hvL⟩ from huv).reachable
  have hfA : ∀ u ∈ A, L.filter (G.Adj u) ⊆ A := by
    intro u hu v hv
    obtain ⟨hvL, huv⟩ := mem_filter.mp hv
    by_contra hvA
    exact hnoAB u hu v (mem_sdiff.mpr ⟨hvL, hvA⟩) huv
  have hfB : ∀ u ∈ B, L.filter (G.Adj u) ⊆ B := by
    intro u hu v hv
    obtain ⟨hvL, huv⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨hvL, fun hvA => ?_⟩
    exact hnoAB v hvA u hu huv.symm
  have hrl := fun v => TriangleFreeCoreStage260.restricted_degree_lower G q hdeg L v
  have hAcard : (L.card : ℝ) - q ≤ A.card := by
    have := card_le_card (hfA x hxA)
    have h2 := hrl x
    have : ((L.filter (G.Adj x)).card : ℝ) ≤ A.card := by exact_mod_cast this
    linarith
  have hBcard : (L.card : ℝ) - q ≤ B.card := by
    have := card_le_card (hfB y hyB)
    have h2 := hrl y
    have : ((L.filter (G.Adj y)).card : ℝ) ≤ B.card := by exact_mod_cast this
    linarith
  have hABL : (A.card : ℝ) + B.card = L.card := by
    have h' : B.card + A.card = L.card := card_sdiff_add_card_eq_card hAL
    exact_mod_cast (by omega : A.card + B.card = L.card)
  have hdegle : ∀ u (C : Finset V), (∀ v ∈ C, ¬ G.Adj u v) →
      (G.degree u : ℝ) ≤ Fintype.card V - C.card := by
    intro u C hC
    have hsub : G.neighborFinset u ⊆ univ \ C := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _, fun hvC => hC v hvC ((G.mem_neighborFinset u v).mp hv)⟩
    have := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ C), card_univ,
      SimpleGraph.card_neighborFinset_eq_degree] at this
    have hC := card_le_univ C
    have : (G.degree u : ℝ) ≤ ((Fintype.card V - C.card : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub hC] at this
  intro u hu
  by_cases huA : u ∈ A
  · refine ⟨?_, ?_, ?_⟩
    · have := hdegle u B (fun v hv => hnoAB u huA v hv)
      linarith
    · have := card_le_card (hfA u huA)
      have : ((L.filter (G.Adj u)).card : ℝ) ≤ A.card := by exact_mod_cast this
      linarith
    · rintro ⟨_, hyu⟩
      exact hnoAB u huA y hyB hyu.symm
  · have huB : u ∈ B := mem_sdiff.mpr ⟨hu, huA⟩
    refine ⟨?_, ?_, ?_⟩
    · have := hdegle u A (fun v hv h => hnoAB v hv u huB h.symm)
      linarith
    · have := card_le_card (hfB u huB)
      have : ((L.filter (G.Adj u)).card : ℝ) ≤ B.card := by exact_mod_cast this
      linarith
    · rintro ⟨hxu, _⟩
      exact hnoAB x hxA u huB hxu

omit [DecidableEq V] in
/-- `u ∈ link G r s ↔ r ~ u ∧ s ~ u`. -/
theorem mem_link {G : SimpleGraph V} [DecidableRel G.Adj] {r s u : V} :
    u ∈ link G r s ↔ G.Adj r u ∧ G.Adj s u := by simp [link]

/-- **Both link paths fail ⇒ extremal** (Stage 256, §1–2).  If `b, d` are not joined in
`G[N(a) ∩ N(c)]` and `a, c` are not joined in `G[N(b) ∩ N(d)]`, then `G` is `a₀`-extremal
whenever `8ε ≤ a₀`. -/
theorem extremal_of_both_links_fail (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε a₀ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1 / 20) (ha : 8 * ε ≤ a₀)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + (1 / 4 + ε) * Fintype.card V)
    {a b c d : V} (hb : b ∈ link G a c) (hd : d ∈ link G a c)
    (ha' : a ∈ link G b d) (hc : c ∈ link G b d)
    (hS : ¬ (G.induce (↑(link G a c) : Set V)).Reachable ⟨b, hb⟩ ⟨d, hd⟩)
    (hT : ¬ (G.induce (↑(link G b d) : Set V)).Reachable ⟨a, ha'⟩ ⟨c, hc⟩) :
    ExtrF G a₀ := by
  classical
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  set q : ℝ := (1 / 4 + ε) * n with hq
  have hn0 : 0 ≤ n := by positivity
  set S := link G a c
  set T := link G b d
  have hSq := link_split G q hdeg S hb hd hS
  have hTq := link_split G q hdeg T ha' hc hT
  have hSlo : n - 2 * q ≤ S.card := TriangleFreeCoreStage260.common_link_size_lower G q hdeg a c
  have hTlo : n - 2 * q ≤ T.card := TriangleFreeCoreStage260.common_link_size_lower G q hdeg b d
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro u huS huT
    exact (hSq u huS).2.2 (mem_link.mp huT)
  have hlowS : ∀ u ∈ S, (G.degree u : ℝ) ≤ (3 / 4 + a₀) * n := by
    intro u hu
    have := (hSq u hu).1
    nlinarith
  have hlowT : ∀ u ∈ T, (G.degree u : ℝ) ≤ (3 / 4 + a₀) * n := by
    intro u hu
    have := (hTq u hu).1
    nlinarith
  refine ⟨?_, S, ?_⟩
  · have hsub : S ∪ T ⊆ univ.filter (fun w => (G.degree w : ℝ) ≤ (3 / 4 + a₀) * n) := by
      intro u hu
      rcases mem_union.mp hu with hu | hu
      · exact mem_filter.mpr ⟨mem_univ _, hlowS u hu⟩
      · exact mem_filter.mpr ⟨mem_univ _, hlowT u hu⟩
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at h1
    have h2 : (S.card : ℝ) + T.card ≤
        ((univ.filter (fun w => (G.degree w : ℝ) ≤ (3 / 4 + a₀) * n)).card : ℝ) := by
      exact_mod_cast h1
    have : (1 - a₀) * n ≤ (S.card : ℝ) + T.card := by nlinarith
    convert this.trans h2 using 3
  · have hcut := TriangleFreeCoreStage260.cross_degree_sum_le_cut G S
    have hrow : ∀ u ∈ S, n - 2 * q ≤
        ((univ.filter (fun y => G.Adj u y ∧ y ∉ S)).card : ℝ) := by
      intro u hu
      have hsplit : G.neighborFinset u ⊆
          S.filter (G.Adj u) ∪ univ.filter (fun y => G.Adj u y ∧ y ∉ S) := by
        intro y hy
        have hy' := (G.mem_neighborFinset u y).mp hy
        by_cases hyS : y ∈ S
        · exact mem_union_left _ (mem_filter.mpr ⟨hyS, hy'⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hy', hyS⟩)
      have h1 := (card_le_card hsplit).trans (card_union_le _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      have h2 : (G.degree u : ℝ) ≤ (S.filter (G.Adj u)).card +
          (univ.filter (fun y => G.Adj u y ∧ y ∉ S)).card := by exact_mod_cast h1
      have := (hSq u hu).2.1
      have := hdeg u
      linarith
    have hsum : (S.card : ℝ) * (n - 2 * q) ≤
        ∑ x ∈ S, ((univ.filter (fun y => G.Adj x y ∧ y ∉ S)).card : ℝ) := by
      have := sum_le_sum hrow
      rw [sum_const, nsmul_eq_mul] at this
      exact this
    have hnq : 0 ≤ n - 2 * q := by nlinarith
    have hsq : (n - 2 * q) * (n - 2 * q) ≤ (S.card : ℝ) * (n - 2 * q) :=
      mul_le_mul_of_nonneg_right hSlo hnq
    have hfin : (1 - a₀) * n ^ 2 / 4 ≤ (n - 2 * q) * (n - 2 * q) := by
      rw [hq]; nlinarith [sq_nonneg n, sq_nonneg ε]
    have := hfin.trans (hsq.trans (hsum.trans hcut))
    convert this using 3

omit [DecidableEq V] in
/-- **Short link paths** (Stage 256, §3): inside a common link, reachable vertices are joined
by a walk of length `≤ 14`. -/
theorem link_short_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (he1 : ε ≤ 1 / 20)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + (1 / 4 + ε) * Fintype.card V)
    (r s : V) {x y : (↑(link G r s) : Set V)}
    (hr : (G.induce (↑(link G r s) : Set V)).Reachable x y) :
    ∃ p : (G.induce (↑(link G r s) : Set V)).Walk x y, p.length ≤ 14 := by
  classical
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ)
  set q : ℝ := (1 / 4 + ε) * n
  have hn0 : 0 ≤ n := by positivity
  have hlo : n - 2 * q ≤ (link G r s).card :=
    TriangleFreeCoreStage260.common_link_size_lower G q hdeg r s
  obtain ⟨p, _, hp⟩ := GoodRemaindersStage261.reachable_walk_le_fourteen _ (fun z => by
    rw [GoodRemaindersStage261.induced_degree_eq_filter G (link G r s) z]
    have h1 := TriangleFreeCoreStage260.restricted_degree_lower G q hdeg (link G r s) z.val
    have hc : Fintype.card (↑(link G r s) : Set V) = (link G r s).card := by simp
    rw [hc]
    have h13 : 13 * q ≤ 4 * n := by simp only [q]; nlinarith
    have : ((link G r s).card : ℝ) ≤ 5 * ((link G r s).filter (G.Adj z.val)).card := by
      linarith
    exact_mod_cast this) hr
  exact ⟨p, hp⟩

/-- **Robust parity filling of a physical quadrilateral** (Stage 256).  If `G` has
`δ ≥ (3/4 - ε) n` with `0 ≤ ε ≤ 1/20` and is not `a₀`-extremal with `8ε ≤ a₀`, then every closed
walk `a b c d` of `G` satisfies `[ab]+[bc]+[cd]+[da] = g + 2h` with `g` certified by at most `28`
actual triangles of `G` and `h` supported on `E(G)`. -/
theorem quad_fill (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε a₀ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1 / 20) (ha : 8 * ε ≤ a₀)
    (hdeg : ∀ v, (Fintype.card V : ℝ) ≤ G.degree v + (1 / 4 + ε) * Fintype.card V)
    (hnot : ¬ ExtrF G a₀)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    ∃ g h : Sym2 V → ℤ, PhysCostZ part1 triFam G g 28 ∧ GEdge G h ∧
      quad a b c d = g + (2 : ℤ) • h := by
  classical
  have h0 : PhysCostZ part1 triFam G (0 : Sym2 V → ℤ) 28 :=
    (PhysCostZ.zero part1 triFam G).mono (by norm_num)
  by_cases hac : a = c
  · subst hac
    refine ⟨0, ind1 s(a, b) + ind1 s(a, d), h0,
      (GEdge.ind1 hab).add (GEdge.ind1 hda.symm), ?_⟩
    funext e
    simp only [quad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := d) (b := a)]
    ring
  by_cases hbd : b = d
  · subst hbd
    refine ⟨0, ind1 s(a, b) + ind1 s(b, c), h0,
      (GEdge.ind1 hab).add (GEdge.ind1 hbc), ?_⟩
    funext e
    simp only [quad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Sym2.eq_swap (a := c) (b := b), Sym2.eq_swap (a := b) (b := a)]
    ring
  have hb : b ∈ link G a c := mem_link.mpr ⟨hab, hbc.symm⟩
  have hd : d ∈ link G a c := mem_link.mpr ⟨hda.symm, hcd⟩
  have ha' : a ∈ link G b d := mem_link.mpr ⟨hab.symm, hda⟩
  have hc : c ∈ link G b d := mem_link.mpr ⟨hbc, hcd.symm⟩
  by_cases hS : (G.induce (↑(link G a c) : Set V)).Reachable ⟨b, hb⟩ ⟨d, hd⟩
  · obtain ⟨p, hp⟩ := link_short_walk G ε he1 hdeg a c hS
    obtain ⟨g, h, hg, hh, heq⟩ := link_walk_fill G a c p
    refine ⟨g, h, hg.mono (by push_cast; linarith [(by exact_mod_cast hp : (p.length : ℤ) ≤ 14)]),
      hh, ?_⟩
    rw [← heq]
    funext e
    simp only [quad, spoke, Pi.add_apply, Sym2.eq_swap (a := c) (b := b),
      Sym2.eq_swap (a := a) (b := d)]
    ring
  by_cases hT : (G.induce (↑(link G b d) : Set V)).Reachable ⟨a, ha'⟩ ⟨c, hc⟩
  · obtain ⟨p, hp⟩ := link_short_walk G ε he1 hdeg b d hT
    obtain ⟨g, h, hg, hh, heq⟩ := link_walk_fill G b d p
    refine ⟨g, h, hg.mono (by push_cast; linarith [(by exact_mod_cast hp : (p.length : ℤ) ≤ 14)]),
      hh, ?_⟩
    rw [← heq]
    funext e
    simp only [quad, spoke, Pi.add_apply, Sym2.eq_swap (a := b) (b := a),
      Sym2.eq_swap (a := d) (b := c)]
    ring
  exact (hnot (extremal_of_both_links_fail G ε a₀ he he1 ha hdeg hb hd ha' hc hS hT)).elim

end NashWilliams18.ParityFill

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Complete bounded signed triangle certificates in the non-extremal branch

Combining the robust quadrilateral parity filling (`QuadParity.lean`, Stage 256) with the
doubled-edge transport of Stage 265 (`SignedTransportStage265.nonextremal_transport_cost`), we
prove: under exactly the hypotheses of Stage 265 (`δ ≥ (3/4 - e) n`, not `a`-extremal,
`0 < a ≤ 1`, `0 ≤ e`, `10⁶ e ≤ a²`, `n > 0`), every integer edge function `w` supported on `E(G)`
with all weighted degrees even and total weight divisible by `3` has a physical certificate
`w = ∑ c_j · [T_j]` by actual triangles `T_j` of `G`, of cost `∑ |c_j| ≤ 16741 · ‖w‖₁`.

Construction.
* *Parity.*  A root `r` and, for each vertex `v`, a common neighbour `m(v)` of `r, v` give, for
  every edge `uv`, the closed walk `r m(u) u v m(v)` of length five.  Each closed 5-walk is
  `quad + triangle + quad` modulo two (using a common neighbour of three of its vertices), so it
  is `g + 2h` with `g` of cost `≤ 57`.  Summing `w(uv)` times these walks gives
  `w + ∑_v deg_w(v) π_v`, and `deg_w(v)` is even, so `w = G' + 2U`.
* *Doubled edges.*  `2U = ∑_f U(f) · 2([f] - [f₀]) + 2(∑U)[f₀]`; the first part is Stage 265
  transport, and `∑U ≡ 0 (mod 3)` because `w` and `G'` have total weight `≡ 0 (mod 3)`; finally
  `6[f₀] = 2Δ − 2([f₁] - [f₀]) − 2([f₂] - [f₀])` for a triangle `Δ = f₀f₁f₂`.

This is a signed (integer) certificate: it is not a nonnegative decomposition and it does not
construct absorbers.
-/

namespace NashWilliams18.ParityFill

open Finset PartitionedTriangleAbsorption PartitionedTriangleAbsorption.BlowupB
  PartitionedTriangleAbsorption.OnePart

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed walk `v₀ v₁ v₂ v₃ v₄` as an integer edge function. -/
def pent (v₀ v₁ v₂ v₃ v₄ : V) : Sym2 V → ℤ :=
  ind1 s(v₀, v₁) + ind1 s(v₁, v₂) + ind1 s(v₂, v₃) + ind1 s(v₃, v₄) + ind1 s(v₄, v₀)

/-- The weighted degree of `v` in the integer edge function `w`. -/
def degw (w : Sym2 V → ℤ) (v : V) : ℤ := ∑ e, if v ∈ e then w e else 0

/-- The `ℓ¹` norm of an integer edge function. -/
def l1 (w : Sym2 V → ℤ) : ℤ := ∑ e, |w e|

/-! ### Basic facts on physical certificates -/

theorem sum_indZ (E : Finset (Sym2 V)) : ∑ e, indZ E e = E.card := by
  simp [indZ, sum_ite_mem]

omit [Fintype V] in
theorem card_triEdges_of_card {s : Finset V} (hs : s.card = 3) : (triEdges s).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hs
  rw [triEdges_three hab hac hbc]
  have h1 : s(a, b) ∉ ({s(a, c), s(b, c)} : Finset (Sym2 V)) := by simp [hab, hac, hbc]
  have h2 : s(a, c) ∉ ({s(b, c)} : Finset (Sym2 V)) := by simp [hab, hac]
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_singleton]

/-- A physical certificate of cost `K` has `ℓ¹` norm at most `3K` and total weight divisible
by `3`. -/
theorem physCostZ_l1_le_and_dvd {G : SimpleGraph V} {g : Sym2 V → ℤ} {K : ℤ}
    (h : PhysCostZ part1 triFam G g K) : l1 g ≤ 3 * K ∧ (3 : ℤ) ∣ ∑ e, g e := by
  obtain ⟨ι, _, T, c, ⟨hT, hg⟩, hK⟩ := h
  have hcard : ∀ j, ∑ e, indZ (triEdges (T j)) e = 3 := by
    intro j
    rw [sum_indZ, card_triEdges_of_card (hT j).1.card_eq]; rfl
  constructor
  · calc l1 g = ∑ e, |∑ j, c j * indZ (triEdges (T j)) e| := by
          simp only [l1, hg]
      _ ≤ ∑ e, ∑ j, |c j| * indZ (triEdges (T j)) e := by
          refine sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine sum_congr rfl fun j _ => ?_
          rw [abs_mul]
          congr 1
          simp only [indZ]; split_ifs <;> simp
      _ = ∑ j, |c j| * 3 := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum, hcard]
      _ ≤ 3 * K := by rw [← sum_mul]; linarith
  · refine ⟨∑ j, c j, ?_⟩
    calc ∑ e, g e = ∑ e, ∑ j, c j * indZ (triEdges (T j)) e := by simp only [hg]
      _ = ∑ j, c j * 3 := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum, hcard]
      _ = 3 * ∑ j, c j := by rw [← sum_mul, mul_comm]

/-- Every integer edge function is the sum of its weighted indicators. -/
theorem eq_sum_ind1 (w : Sym2 V → ℤ) : w = ∑ e, w e • ind1 e := by
  funext f
  rw [Finset.sum_apply]
  simp [ind1_apply]

/-! ### The hypotheses of Stage 265 -/

/-- The Stage 265 hypotheses on `G`: `δ(G) ≥ (3/4 - e) n` (as `n ≤ deg v + (1/4 + e) n`),
`G` not `a`-extremal (raw Definition 12.2), `0 < a ≤ 1`, `0 ≤ e`, `10⁶ e ≤ a²`, `n > 0`. -/
structure NonextHyp (G : SimpleGraph V) [DecidableRel G.Adj] (a e : ℝ) : Prop where
  ha : 0 < a
  ha1 : a ≤ 1
  he : 0 ≤ e
  hn : 0 < Fintype.card V
  hsmall : 1000000 * e ≤ a * a
  hdeg : ∀ w, (Fintype.card V : ℝ) ≤ G.degree w + (1 / 4 + e) * Fintype.card V
  hnot : ¬ ExtrF G a

namespace NonextHyp

variable {G : SimpleGraph V} [DecidableRel G.Adj] {a e : ℝ}

theorem e_le (H : NonextHyp G a e) : e ≤ 1 / 1000000 := by
  have := H.hsmall; have := H.ha; have := H.ha1; nlinarith

theorem eight_e_le (H : NonextHyp G a e) : 8 * e ≤ a := by
  have := H.hsmall; have := H.ha; have := H.ha1; have := H.he; nlinarith

/-- Stage 265 doubled-edge transport. -/
theorem transport (H : NonextHyp G a e) {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) :
    PhysCostZ part1 triFam G ((2 : ℤ) • (ind1 s(u, v) - ind1 s(x, y))) 116 :=
  SignedTransportStage265.nonextremal_transport_cost G a e H.ha H.ha1 H.he H.hn H.hsmall
    H.hdeg H.hnot huv hxy

/-- Stage 256 quadrilateral filling under the Stage 265 hypotheses. -/
theorem quad (H : NonextHyp G a e) {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂)
    (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀) :
    ∃ g h : Sym2 V → ℤ, PhysCostZ part1 triFam G g 28 ∧ GEdge G h ∧
      quad v₀ v₁ v₂ v₃ = g + (2 : ℤ) • h :=
  quad_fill G e a H.he (by linarith [H.e_le]) H.eight_e_le H.hdeg H.hnot h01 h12 h23 h30

/-- Any three vertices have a common neighbour. -/
theorem common3 (H : NonextHyp G a e) (u v w : V) :
    ∃ z, G.Adj u z ∧ G.Adj v z ∧ G.Adj w z := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast H.hn
  have := H.e_le
  exact AllLinksStage263.common_three G ((1 / 4 + e) * Fintype.card V) H.hdeg
    (by nlinarith) u v w

end NonextHyp

/-- **Parity filling of a closed 5-walk**: `pent = g + 2h`, `g` of cost `≤ 57`. -/
theorem pent_fill {G : SimpleGraph V} [DecidableRel G.Adj] {a e : ℝ} (H : NonextHyp G a e)
    {v₀ v₁ v₂ v₃ v₄ : V} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀) :
    ∃ g h : Sym2 V → ℤ, PhysCostZ part1 triFam G g 57 ∧ GEdge G h ∧
      pent v₀ v₁ v₂ v₃ v₄ = g + (2 : ℤ) • h := by
  obtain ⟨y, h0y, h2y, h3y⟩ := H.common3 v₀ v₂ v₃
  obtain ⟨g₁, k₁, hg₁, hk₁, e₁⟩ := H.quad h01 h12 h2y h0y.symm
  obtain ⟨g₂, k₂, hg₂, hk₂, e₂⟩ := H.quad h0y h3y.symm h34 h40
  have ht := tri_cost G h2y.symm h3y.symm h23
  refine ⟨g₁ + _ + g₂, k₁ + k₂ - (ind1 s(v₂, y) + ind1 s(v₀, y) + ind1 s(v₃, y)),
    ((hg₁.add ht).add hg₂).mono (by norm_num), ?_, ?_⟩
  · exact (hk₁.add hk₂).sub (((GEdge.ind1 h2y).add (GEdge.ind1 h0y)).add (GEdge.ind1 h3y))
  · have f₁ := congrFun e₁
    have f₂ := congrFun e₂
    funext x
    have := f₁ x
    have := f₂ x
    simp only [pent, quad, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    rw [Sym2.eq_swap (a := y) (b := v₀), Sym2.eq_swap (a := y) (b := v₂),
      Sym2.eq_swap (a := y) (b := v₃)] at *
    linarith

/-! ### Hub walks and the parity reduction -/

/-- The hub path `r - m(v) - v`. -/
def hubPath (r : V) (m : V → V) (v : V) : Sym2 V → ℤ := ind1 s(r, m v) + ind1 s(m v, v)

/-- Sum of the hub paths of the endpoints of `e`. -/
def hubPhi (r : V) (m : V → V) (e : Sym2 V) : Sym2 V → ℤ :=
  ∑ x, if x ∈ e then hubPath r m x else 0

theorem sum_smul_hubPhi (r : V) (m : V → V) (w : Sym2 V → ℤ) :
    ∑ e, w e • hubPhi r m e = ∑ v, degw w v • hubPath r m v := by
  simp only [hubPhi, degw, smul_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem hubPhi_mk (r : V) (m : V → V) {u v : V} (huv : u ≠ v) :
    hubPhi r m s(u, v) = hubPath r m u + hubPath r m v := by
  have : (univ.filter (fun x => x ∈ s(u, v))) = {u, v} := by
    ext x; simp
  rw [hubPhi, ← sum_filter, this, sum_pair huv]

theorem ind1_add_hubPhi (r : V) (m : V → V) {u v : V} (huv : u ≠ v) :
    ind1 s(u, v) + hubPhi r m s(u, v) = pent r (m u) u v (m v) := by
  rw [hubPhi_mk r m huv]
  funext x
  simp only [hubPath, pent, Pi.add_apply, Sym2.eq_swap (a := v) (b := m v),
    Sym2.eq_swap (a := m v) (b := r)]
  ring

theorem NonextHyp.common2 {G : SimpleGraph V} [DecidableRel G.Adj] {a e : ℝ}
    (H : NonextHyp G a e) (u v : V) : ∃ z, G.Adj u z ∧ G.Adj v z := by
  obtain ⟨z, h1, h2, _⟩ := H.common3 u v v
  exact ⟨z, h1, h2⟩

/-- **Parity reduction.**  An integer edge function `w` supported on `E(G)` with all weighted
degrees even is `G' + 2U`, where `G'` has a physical certificate of cost `≤ 57‖w‖₁` and `U` is
supported on `E(G)`. -/
theorem parity_reduction {G : SimpleGraph V} [DecidableRel G.Adj] {a e : ℝ}
    (H : NonextHyp G a e) (w : Sym2 V → ℤ) (hw : GEdge G w) (hdeg2 : ∀ v, 2 ∣ degw w v) :
    ∃ g U : Sym2 V → ℤ, PhysCostZ part1 triFam G g (57 * l1 w) ∧ GEdge G U ∧
      w = g + (2 : ℤ) • U := by
  classical
  obtain ⟨r⟩ : Nonempty V := Fintype.card_pos_iff.mp H.hn
  choose m hm using fun v => H.common2 r v
  have key : ∀ f : Sym2 V, ∃ g h : Sym2 V → ℤ, PhysCostZ part1 triFam G g 57 ∧ GEdge G h ∧
      (f ∈ G.edgeSet → ind1 f + hubPhi r m f = g + (2 : ℤ) • h) := by
    intro f
    induction f using Sym2.ind with
    | _ u v =>
      by_cases huv : G.Adj u v
      · obtain ⟨g, h, hg, hh, he⟩ :=
          pent_fill H (hm u).1 (hm u).2.symm huv (hm v).2 (hm v).1.symm
        exact ⟨g, h, hg, hh, fun _ => by rw [ind1_add_hubPhi r m huv.ne, he]⟩
      · exact ⟨0, 0, (PhysCostZ.zero part1 triFam G).mono (by norm_num), GEdge.zero G,
          fun h => absurd h huv⟩
  choose g h hg hh heq using key
  refine ⟨∑ f, w f • g f, ∑ f, w f • h f - ∑ v, (degw w v / 2) • hubPath r m v, ?_, ?_, ?_⟩
  · refine (PhysCostZ.sum univ (fun f => w f • g f) (fun f => |w f| * 57)
      (fun f _ => (hg f).smul (w f))).mono (le_of_eq ?_)
    rw [l1, mul_sum]; exact sum_congr rfl fun f _ => mul_comm _ _
  · refine (GEdge.sum _ _ fun f _ => (hh f).smul (w f)).sub
      (GEdge.sum _ _ fun v _ => ((GEdge.ind1 (hm v).1).add (GEdge.ind1 (hm v).2.symm)).smul _)
  · have h1 : ∑ f, w f • (ind1 f + hubPhi r m f) = ∑ f, w f • (g f + (2 : ℤ) • h f) := by
      refine sum_congr rfl fun f _ => ?_
      by_cases hwf : w f = 0
      · simp [hwf]
      · rw [heq f (hw f hwf)]
    simp only [smul_add, sum_add_distrib, ← eq_sum_ind1, sum_smul_hubPhi] at h1
    have h2 : ∑ v, degw w v • hubPath r m v =
        (2 : ℤ) • ∑ v, (degw w v / 2) • hubPath r m v := by
      rw [smul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [smul_smul, Int.mul_ediv_cancel' (hdeg2 v)]
    have h3 : ∑ f, w f • (2 : ℤ) • h f = (2 : ℤ) • ∑ f, w f • h f := by
      rw [smul_sum]; exact sum_congr rfl fun f _ => smul_comm _ _ _
    rw [h2, h3] at h1
    rw [smul_sub]
    have h4 := eq_sub_of_add_eq h1
    calc w = _ := h4
      _ = _ := by abel

/-! ### Doubled edge functions and the complete certificate -/

/-- **Doubled edge functions.**  If `U` is supported on `E(G)` and `3 ∣ ∑ U`, then `2U` has a
physical certificate of cost `≤ 194 ‖U‖₁` (Stage 265 transport to a fixed edge `f₀`, plus
`6[f₀] = 2Δ − 2([f₁]-[f₀]) − 2([f₂]-[f₀])`). -/
theorem doubled_cert {G : SimpleGraph V} [DecidableRel G.Adj] {a e : ℝ}
    (H : NonextHyp G a e) (U : Sym2 V → ℤ) (hU : GEdge G U) (h3 : (3 : ℤ) ∣ ∑ f, U f) :
    PhysCostZ part1 triFam G ((2 : ℤ) • U) (194 * l1 U) := by
  classical
  obtain ⟨x₀⟩ : Nonempty V := Fintype.card_pos_iff.mp H.hn
  obtain ⟨y₀, hxy, _⟩ := H.common2 x₀ x₀
  obtain ⟨z₀, hxz, hyz, _⟩ := H.common3 x₀ y₀ y₀
  have h6 : PhysCostZ part1 triFam G ((6 : ℤ) • ind1 s(x₀, y₀)) 234 := by
    have := (((tri_cost G hxy hxz hyz).smul 2).sub (H.transport hxz hxy)).sub
      (H.transport hyz hxy)
    refine (this.congr ?_).mono (by norm_num)
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨k, hk⟩ := h3
  have hterm : ∀ f, PhysCostZ part1 triFam G (U f • ((2 : ℤ) • (ind1 f - ind1 s(x₀, y₀))))
      (|U f| * 116) := by
    intro f
    induction f using Sym2.ind with
    | _ u v =>
      by_cases hz : U s(u, v) = 0
      · rw [hz, zero_smul, abs_zero, zero_mul]; exact PhysCostZ.zero part1 triFam G
      · exact (H.transport (hU _ hz) hxy).smul _
  have hsum := PhysCostZ.sum univ _ _ (fun f _ => hterm f)
  have htot := hsum.add (h6.smul k)
  have hid : ∑ f, U f • ((2 : ℤ) • (ind1 f - ind1 s(x₀, y₀))) +
      k • (6 : ℤ) • ind1 s(x₀, y₀) = (2 : ℤ) • U := by
    have hU' := eq_sum_ind1 U
    have : ∑ f, U f • ((2 : ℤ) • (ind1 f - ind1 s(x₀, y₀))) =
        (2 : ℤ) • ∑ f, U f • ind1 f - (2 * ∑ f, U f) • ind1 s(x₀, y₀) := by
      simp only [smul_sub, sum_sub_distrib, smul_sum, smul_comm (U _) (2 : ℤ)]
      congr 1
      rw [mul_smul, sum_smul, smul_sum]
    rw [this, ← hU', hk, smul_smul, show (2 : ℤ) * (3 * k) = k * 6 by ring, sub_add_cancel]
  rw [hid] at htot
  refine htot.mono ?_
  have habs : 3 * |k| ≤ l1 U := by
    have : |∑ f, U f| ≤ l1 U := abs_sum_le_sum_abs _ _
    rw [hk, abs_mul] at this
    simpa using this
  have hsumK : ∑ f, |U f| * 116 = 116 * l1 U := by rw [l1, mul_sum]; simp [mul_comm]
  rw [hsumK]
  linarith

/-- **Complete bounded signed certificate (non-extremal branch).**  Under the Stage 265
hypotheses, every integer edge function `w` supported on `E(G)`, with every weighted degree even
and total weight divisible by `3`, is an integer combination of actual triangles of `G` with
total coefficient size at most `16741 ‖w‖₁`. -/
theorem signed_certificate {G : SimpleGraph V} [DecidableRel G.Adj] {a e : ℝ}
    (H : NonextHyp G a e) (w : Sym2 V → ℤ) (hw : GEdge G w) (hdeg2 : ∀ v, 2 ∣ degw w v)
    (h3 : (3 : ℤ) ∣ ∑ f, w f) :
    PhysCostZ part1 triFam G w (16741 * l1 w) := by
  obtain ⟨g, U, hg, hU, hwgU⟩ := parity_reduction H w hw hdeg2
  obtain ⟨hgl1, hg3⟩ := physCostZ_l1_le_and_dvd hg
  have hsum : ∑ f, w f = ∑ f, g f + 2 * ∑ f, U f := by
    conv_lhs => rw [hwgU]
    simp [sum_add_distrib, mul_sum]
  have hU3 : (3 : ℤ) ∣ ∑ f, U f := by omega
  have hl1U : 2 * l1 U ≤ l1 w + l1 g := by
    rw [l1, l1, l1, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    have := congrFun hwgU f
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    have := abs_sub_le_iff.mp (le_refl |g f + 2 * U f - g f|)
    cases abs_cases (U f) <;> cases abs_cases (g f) <;> cases abs_cases (g f + 2 * U f) <;>
      linarith
  have hd := doubled_cert H U hU hU3
  have htot := hg.add hd
  rw [← hwgU] at htot
  refine htot.mono ?_
  have : 0 ≤ l1 w := sum_nonneg fun f _ => abs_nonneg _
  linarith

end NashWilliams18.ParityFill

end

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/

section

/-!
# Signed certificates on the actual 12.4 hosts and on their robust residues

* `signed_certificate_edgeSet`: the certificate for a divisible edge set `E ⊆ E(G)`
  (`Even3 E`: `3 ∣ |E|` and all degrees even, i.e. `IsIntDiv part1 triFam E`).
* `nonextHyp_of_host`: a 12.4 host (`3n ≤ 4δ(G)`, not `IsExtremal β G`, `0 < β ≤ 1`, `n > 0`)
  satisfies the Stage 265 hypotheses with `a = β`, `e = 0`.
* `nonextHyp_residual`: the residual graph `(G - F)[U]` of Stage 268 (with
  `n - |U| ≤ β² n / 10⁸` and `Δ(F) ≤ β² n / 10⁸`) satisfies them with `a = β/4`,
  `e = β² / (2·10⁷)`; this re-derives the residual degree and non-extremality exactly as in
  `VertexTransportStage268.transport_avoiding_vertices_edges`.
* `robust_signed_certificate`: hence every divisible edge set of `(G - F)[U]` has a physical
  signed certificate inside `(G - F)[U]` of cost `≤ 16741 |E|`.
-/

namespace NashWilliams18.ParityFill

open Finset PartitionedTriangleAbsorption PartitionedTriangleAbsorption.BlowupB
  PartitionedTriangleAbsorption.OnePart

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem degw_indZ (E : Finset (Sym2 V)) (v : V) :
    degw (indZ E) v = AntiEdgeSelection.incidentLoad E v := by
  rw [degw, AntiEdgeSelection.incidentLoad, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  rw [← sum_subset (subset_univ E)]
  · refine sum_congr rfl fun e he => ?_
    simp [indZ, he]
  · intro e _ he
    simp [indZ, he]

theorem l1_indZ (E : Finset (Sym2 V)) : l1 (indZ E) = E.card := by
  rw [l1, ← sum_indZ]
  refine sum_congr rfl fun e _ => ?_
  simp only [indZ]; split_ifs <;> simp

/-- **Certificate for a divisible piece.**  Under the Stage 265 hypotheses, every edge set
`E ⊆ E(G)` with `3 ∣ |E|` and all degrees even has a physical signed triangle certificate in
`G` of cost `≤ 16741 |E|`. -/
theorem signed_certificate_edgeSet {G : SimpleGraph V} [DecidableRel G.Adj] {a e : ℝ}
    (H : NonextHyp G a e) (E : Finset (Sym2 V)) (hE : ∀ f ∈ E, f ∈ G.edgeSet)
    (hdiv : Even3 E) :
    PhysCostZ part1 triFam G (indZ E) (16741 * E.card) := by
  have := signed_certificate H (indZ E) (fun f hf => hE f (by
      by_contra h; exact hf (by simp [indZ, h])))
    (fun v => by
      rw [degw_indZ]
      obtain ⟨k, hk⟩ := hdiv.2 v
      exact ⟨k, by rw [hk]; push_cast; ring⟩)
    (by rw [sum_indZ]; exact_mod_cast hdiv.1)
  rwa [l1_indZ] at this

/-- A 12.4 host satisfies the Stage 265 hypotheses with `a = β`, `e = 0`. -/
theorem nonextHyp_of_host (G : SimpleGraph V) [DecidableRel G.Adj] {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hn : 0 < Fintype.card V)
    (hδ : 3 * Fintype.card V ≤ 4 * G.minDegree) (hnx : ¬ IsExtremal β G) :
    NonextHyp G β 0 := by
  refine ⟨hβ, hβ1, le_rfl, hn, by nlinarith, fun v => ?_, fun hext => hnx ?_⟩
  · have h1 : (3 : ℝ) * Fintype.card V ≤ 4 * G.minDegree := by exact_mod_cast hδ
    have h2 : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast G.minDegree_le_degree v
    linarith
  · obtain ⟨h1, T, hT⟩ := hext
    refine ⟨by convert h1 using 3, T, ?_⟩
    unfold NashWilliams18.cutSize
    convert hT using 3

open scoped Classical in
/-- **Residual hypotheses** (Stage 268 parameters): if `δ(G) ≥ 3n/4`, `G` is not `b`-extremal,
`n - |U| ≤ b² n / 10⁸` and `Δ(F) ≤ b² n / 10⁸`, then `(G - F)[U]` satisfies the Stage 265
hypotheses with `a = b/4` and `e = b² / (2·10⁷)`. -/
theorem nonextHyp_residual (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (U : Finset V) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) (hn : 0 < Fintype.card V)
    (hU : (Fintype.card V : ℝ) - U.card ≤ b ^ 2 / 100000000 * Fintype.card V)
    (hdeg : ∀ w, (3 / 4 : ℝ) * Fintype.card V ≤ G.degree w)
    (hF : ∀ w, (F.degree w : ℝ) ≤ b ^ 2 / 100000000 * Fintype.card V)
    (hnot : ¬ ExtrF G b) :
    NonextHyp ((G \ F).induce (↑U : Set V)) (b / 4) (b ^ 2 / 20000000) := by
  classical
  let n : ℝ := Fintype.card V
  let N : ℝ := U.card
  let z := (n - N) / n
  let d := b ^ 2 / 100000000
  let H := (G \ F).induce (↑U : Set V)
  have hnpos : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hNle : N ≤ n := by dsimp [N, n]; exact_mod_cast card_le_univ (s := U)
  have hzrel : z * n = n - N := div_mul_cancel₀ _ hnpos.ne'
  have hNrel : (1 - z) * n = N := by nlinarith [hzrel]
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hNle) hnpos.le
  have hzs : 100000000 * z ≤ b ^ 2 := by
    apply (mul_le_mul_iff_left₀ hnpos).mp
    dsimp [n, N] at hzrel ⊢
    nlinarith [hU]
  obtain ⟨hpos, he, hcount, hhigh, hcut⟩ :=
    VertexTransportStage268.deletion_margins b z d hb hb1 hz hzs (by dsimp [d]; linarith)
  have hcard : (Fintype.card (↑U : Set V) : ℝ) = N := by simp [N]
  have hNpos : 0 < N := by rw [← hNrel]; positivity
  have hlos (w : (↑U : Set V)) :
      (G.degree w.val : ℝ) ≤ H.degree w + (z + d) * n := by
    have h1 : (G.degree w.val : ℝ) ≤ (G \ F).degree w.val + F.degree w.val := by
      exact_mod_cast DeletedTransportStage266.degree_le_deleted_add G F w.val
    have h2 : ((G \ F).degree w.val : ℝ) + N ≤ H.degree w + n := by
      dsimp [N, H, n]
      exact_mod_cast VertexTransportStage268.degree_induce_loss (G \ F) U w
    have hf : (F.degree w.val : ℝ) ≤ d * n := hF w.val
    nlinarith [hzrel]
  refine ⟨by positivity, by linarith, by positivity, ?_, by nlinarith [sq_nonneg b], ?_, ?_⟩
  · have : (0 : ℝ) < Fintype.card (↑U : Set V) := by rwa [hcard]
    exact_mod_cast this
  · intro w
    rw [hcard]
    have hscaled := mul_le_mul_of_nonneg_right he hnpos.le
    rw [mul_assoc, hNrel] at hscaled
    have hw : (3 / 4 : ℝ) * n ≤ G.degree w.val := hdeg w.val
    nlinarith [hlos w, hzrel]
  · intro hext
    apply hnot
    have hscaleCount := mul_le_mul_of_nonneg_right hcount hnpos.le
    rw [mul_assoc, hNrel] at hscaleCount
    have hscaleHigh := mul_le_mul_of_nonneg_right hhigh hnpos.le
    have hscaleCut := mul_le_mul_of_nonneg_right hcut (sq_nonneg n)
    have hcutN : (1 - b) * n ^ 2 ≤ (1 - b / 4) * N ^ 2 := by
      rw [← hNrel]
      nlinarith [hscaleCut]
    constructor
    · let L := univ.filter (fun w : (↑U : Set V) =>
        (H.degree w : ℝ) ≤ (3 / 4 + b / 4) * Fintype.card (↑U : Set V))
      have hsub : L.image Subtype.val ⊆ univ.filter (fun w =>
          (G.degree w : ℝ) ≤ (3 / 4 + b) * Fintype.card V) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
        have hv' : (H.degree v : ℝ) ≤ (3 / 4 + b / 4) * N := by
          simpa only [L, mem_filter, mem_univ, true_and, hcard] using hv
        simp only [mem_filter, mem_univ, true_and]
        change (G.degree v.val : ℝ) ≤ (3 / 4 + b) * n
        nlinarith [hlos v, hNrel]
      have hc := card_le_card hsub
      rw [card_image_iff.mpr (fun _ _ _ _ h => Subtype.val_injective h)] at hc
      have hc' : (L.card : ℝ) ≤ (univ.filter (fun w =>
          (G.degree w : ℝ) ≤ (3 / 4 + b) * Fintype.card V)).card := by exact_mod_cast hc
      have hel : (1 - b / 4) * N ≤ (L.card : ℝ) := by simpa only [L, hcard] using hext.1
      exact hscaleCount.trans (hel.trans hc')
    · obtain ⟨T, hT⟩ := hext.2
      refine ⟨T.image Subtype.val, ?_⟩
      have hc := VertexTransportStage268.cut_induce_le (G \ F) U T
      have hc2 : ((@SimpleGraph.edgeFinset V (G \ F) (G \ F).fintypeEdgeSet).filter
          (fun edge => ∃ x y, edge = s(x, y) ∧
            x ∈ T.image Subtype.val ∧ y ∉ T.image Subtype.val)).card ≤
          (G.edgeFinset.filter
          (fun edge => ∃ x y, edge = s(x, y) ∧
            x ∈ T.image Subtype.val ∧ y ∉ T.image Subtype.val)).card := by
        apply card_le_card
        intro edge hedge
        obtain ⟨he, x, y, rfl, hx, hy⟩ := mem_filter.mp hedge
        refine mem_filter.mpr ⟨?_, x, y, rfl, hx, hy⟩
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
        exact he.1
      have hc' : ((H.edgeFinset.filter (fun edge => ∃ x y,
          edge = s(x, y) ∧ x ∈ T ∧ y ∉ T)).card : ℝ) ≤
          (G.edgeFinset.filter (fun edge => ∃ x y,
          edge = s(x, y) ∧ x ∈ T.image Subtype.val ∧ y ∉ T.image Subtype.val)).card := by
        exact_mod_cast hc.trans hc2
      rw [hcard] at hT
      change (1 - b) * n ^ 2 / 4 ≤ _
      linarith

open scoped Classical in
/-- **Robust signed certificate for divisible pieces.**  If `δ(G) ≥ 3n/4`, `G` is not
`b`-extremal (`0 < b ≤ 1`), at most `b² n/10⁸` vertices are deleted (`U` is kept) and the removed
graph `F` has maximum degree `≤ b² n/10⁸`, then every edge set `E` of `(G - F)[U]` with
`3 ∣ |E|` and all degrees even has a physical signed triangle certificate **inside**
`(G - F)[U]`, of cost `≤ 16741 |E|`. -/
theorem robust_signed_certificate (G F : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel F.Adj] (U : Finset V) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (hn : 0 < Fintype.card V)
    (hU : (Fintype.card V : ℝ) - U.card ≤ b ^ 2 / 100000000 * Fintype.card V)
    (hdeg : ∀ w, (3 / 4 : ℝ) * Fintype.card V ≤ G.degree w)
    (hF : ∀ w, (F.degree w : ℝ) ≤ b ^ 2 / 100000000 * Fintype.card V)
    (hnot : ¬ ExtrF G b)
    (E : Finset (Sym2 (↑U : Set V)))
    (hE : ∀ f ∈ E, f ∈ ((G \ F).induce (↑U : Set V)).edgeSet) (hdiv : Even3 E) :
    PhysCostZ part1 triFam ((G \ F).induce (↑U : Set V)) (indZ E) (16741 * E.card) :=
  signed_certificate_edgeSet (nonextHyp_residual G F U b hb hb1 hn hU hdeg hF hnot) E hE hdiv

end NashWilliams18.ParityFill

end

namespace DLP.PaperD.Below
open Finset SimpleGraph
open Classical
#print axioms NashWilliams18.theorem_2_6
#print axioms NashWilliams18.lemma_14_4_configs
section Cut
open NashWilliams18

/-- The cut condition rules out the extremal branch of Theorem 2.6,
    even after any degree-budgeted deletion of edges. -/
theorem regular_of_cut :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → (3/4-ε)*(Fintype.card V : ℝ) ≤ G.minDegree →
      (∀ S, (cutSize G S : ℝ) ≤ (1-ρ)*(Fintype.card V : ℝ)^2/4) →
      ∃ w, IsRegularFracDecomp G C w := by
  obtain ⟨σ,hσ,h⟩ := theorem_2_6
  refine ⟨2*σ,by positivity,?_⟩
  intro ρ hρ hρ'
  obtain ⟨ε,hε,C,hC,N,hN⟩ := h (ρ/2) (by positivity) (by linarith)
  refine ⟨ε,hε,C,hC,max N 1,?_⟩
  intro V _ _ G _ hn hd hcut
  by_contra hno
  obtain ⟨_,S,hS⟩ := hN V G ((le_max_left _ _).trans hn) hd hno
  have hp : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V from (le_max_right _ _).trans hn)
  linarith only [hcut S,hS,mul_pos hρ (sq_pos_of_pos hp)]

#print axioms DLP.PaperD.Below.regular_of_cut
end Cut

section Cut
open NashWilliams18 NashWilliams18.ParityFill PartitionedTriangleAbsorption
  PartitionedTriangleAbsorption.BlowupB PartitionedTriangleAbsorption.OnePart

/-- A strict gap is used on induced hosts, after the loss of saturated vertices. -/
theorem certificate_of_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ρ h : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hh : 0 ≤ h) (hsmall : h ≤ ρ^2/1000000000)
    (hn : 0 < Fintype.card V)
    (hd : ∀ v, (3/4-4*h) * (Fintype.card V : ℝ) ≤ G.degree v)
    (hcut : ∀ S, (cutSize G S : ℝ) < (1-ρ/2)*(Fintype.card V : ℝ)^2/4)
    (E : Finset (Sym2 V)) (hE : ∀ f ∈ E, f ∈ G.edgeSet) (hdiv : 3 ∣ E.card ∧ ∀ v, 2 ∣ (E.filter (fun e => v ∈ e)).card) :
    PhysCostZ part1 triFam G (indZ E) (16741 * E.card) := by
  have hev : Even3 E := ⟨hdiv.1,fun v => even_iff_two_dvd.mpr (hdiv.2 v)⟩
  refine signed_certificate_edgeSet (a := ρ/2) (e := 4*h) ?_ E hE hev
  refine ⟨by positivity,by linarith,by positivity,hn,by nlinarith [sq_nonneg ρ],?_,?_⟩
  · intro v
    linarith [hd v]
  · rintro ⟨_,S,hS⟩
    apply (hcut S).not_ge
    unfold NashWilliams18.cutSize
    convert hS using 3


#print axioms DLP.PaperD.Below.certificate_of_cut
end Cut
end DLP.PaperD.Below
-- END CHECK
