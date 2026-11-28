module

public import Mathlib

@[expose] public section

/-!
# Triangle decompositions in dense simplicial complexes

A complex consists of a graph and a prescribed family of its triangles.
Paper A compares the ordinary and permitted integer spans and characterizes
exact decomposition. Paper B counts designs using maximum fractional entropy.
-/

open Finset
noncomputable section

namespace DLP


structure Complex (V : Type*) where
  graph : SimpleGraph V
  faces : Finset (Finset V)
  face_valid : ∀ T ∈ faces, graph.IsNClique 3 T

end DLP

namespace DLP.Complex
variable {V : Type*} [Fintype V] [DecidableEq V]

def order (C : Complex V) : ℝ := Fintype.card V

def Tri (C : Complex V) (u v w : V) : Prop := {u, v, w} ∈ C.faces

def nbrs (C : Complex V) (u : V) : Finset V := by
  classical
  exact univ.filter (C.graph.Adj u)

def degree (C : Complex V) (u : V) : ℝ := (C.nbrs u).card

def common (C : Complex V) (u v : V) : Finset V := C.nbrs u ∩ C.nbrs v

def link (C : Complex V) (u v : V) : Finset V := by
  classical
  exact univ.filter (C.Tri u v)

def missing (C : Complex V) (u v : V) : Finset V := C.common u v \ C.link u v

structure Dense (C : Complex V) (d₁ d₂ : ℝ) : Prop where
  degree : ∀ u, (1 - d₁) * C.order ≤ C.degree u
  missing : ∀ u v, C.graph.Adj u v → ((C.missing u v).card : ℝ) ≤ d₂ * C.order

end DLP.Complex

namespace TypedTriangle
open Classical

structure Host (V I : Type*) where
  G : SimpleGraph V
  lab : V → I

end TypedTriangle

namespace TypedTriangle
open Classical
variable {V I : Type*} [Fintype V]

def triEdges (T : Finset V) : Finset (Sym2 V) := T.sym2.filter (fun e => ¬ e.IsDiag)

def edges (H : Host V I) : Finset (Sym2 V) := univ.filter (fun e => e ∈ H.G.edgeSet)

def IsAllowed (H : Host V I) (F : Set (Multiset I)) (T : Finset V) : Prop :=
  T.card = 3 ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.G.Adj x y) ∧ T.val.map H.lab ∈ F

def IsDecomposition (H : Host V I) (F : Set (Multiset I)) (J : Finset (Sym2 V))
    (D : Finset (Finset V)) : Prop :=
  (∀ T ∈ D, IsAllowed H F T) ∧ (D : Set (Finset V)).PairwiseDisjoint triEdges ∧
    D.biUnion triEdges = J

def ind (J : Finset (Sym2 V)) : Sym2 V → ℤ := fun e => if e ∈ J then 1 else 0

def lattice (H : Host V I) (F : Set (Multiset I)) : Submodule ℤ (Sym2 V → ℤ) :=
  Submodule.span ℤ ((fun T => ind (triEdges T)) '' {T | IsAllowed H F T})

end TypedTriangle

namespace DLP.TypedEncoding
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def host (C : Complex V) : TypedTriangle.Host V V := ⟨C.graph, id⟩

def types (C : Complex V) : Set (Multiset V) :=
  {m | ∃ t ∈ C.faces, t.val = m}

end DLP.TypedEncoding

namespace DLP.Trades
open scoped Classical
variable {V : Type*}

def faceLattice (faces : Finset (Finset V)) : Submodule ℤ (Sym2 V → ℤ) :=
  Submodule.span ℤ ((fun T => TypedTriangle.ind (TypedTriangle.triEdges T)) ''
    (faces : Set (Finset V)))

end DLP.Trades

namespace DLP.Round14
open Classical
variable {V : Type*} [Fintype V]
open TypedTriangle

abbrev LatticeQuotient (C : Complex V) :=
  let B := Trades.faceLattice (C.graph.cliqueFinset 3)
  B ⧸ (lattice (TypedEncoding.host C) (TypedEncoding.types C)).comap B.subtype

end DLP.Round14

namespace DLP.Round15
open Classical
variable {V : Type*} [Fintype V]

def signedEdgeDegree (f : Sym2 V → ℤ) (v : V) : ℤ :=
  ∑ e, if v ∈ e then f e else 0

def OrdinaryArithmetic (G : SimpleGraph V) (f : Sym2 V → ℤ) : Prop :=
  (∀ e ∉ G.edgeSet, f e = 0) ∧
    (∀ v, Even (signedEdgeDegree f v)) ∧ (3 : ℤ) ∣ ∑ e, f e

end DLP.Round15

namespace DLP.ComplexIncidence
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Face (C : Complex V) := {t : Finset V // t ∈ C.faces}

noncomputable instance faceFintype (C : Complex V) : Fintype (Face C) :=
  Fintype.ofFinite _

end DLP.ComplexIncidence

namespace DLP.R10
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
open ComplexIncidence TypedTriangle

abbrev UnorderedEdge (C : Complex V) := ↥C.graph.edgeFinset

def unorderedMatrix (C : Complex V) : Matrix (UnorderedEdge C) (Face C) ℝ :=
  fun e t => if e.val ∈ triEdges t.val then 1 else 0

end DLP.R10

namespace DLP.R10
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
open TypedTriangle

def exactDesigns (C : Complex V) : Finset (Finset (Finset V)) :=
  univ.filter (IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)))

end DLP.R10

namespace DLP.OptimizedAnalytic


def alpha : ℝ := 137 / 637

def beta : ℝ := 137 / 500
def alpha : ℝ := 137 / 637

end DLP.OptimizedAnalytic
namespace DLP.Palomar
open Classical Finset TypedTriangle SimpleGraph Round14 Round15 ComplexIncidence OptimizedAnalytic R10

theorem paperA_integral_triangle_decomposition (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ}, N ≤ n →
      C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      (Finite (LatticeQuotient C) ∧ Nat.card (LatticeQuotient C) ≤ 2) ∧
      (Nontrivial (LatticeQuotient C) →
        ∃ p : (↥C.graph.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4,
          ∀ f : Sym2 (Fin n) → ℤ, OrdinaryArithmetic C.graph f →
            let b := p (fun e => f e.val)
            (b = 0 ↔ f ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C)) ∧ (b = 0 ∨ b = 2)) ∧
      ((∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) F) ↔
        ind (edges (TypedEncoding.host C)) ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C)) := by
  sorry

theorem paperB_entropy_enumeration (σ s : ℝ) (hσ : 0 < σ)
    (hs : 0 < s) (hs₁ : s < 1/24) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁/alpha+d₂/beta ≤ 1-σ →
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        let S := ∑ T, Real.negMulLog (x T)
        let m := (C.graph.edgeFinset.card : ℝ)
        ((exactDesigns C).card : ℝ) ≤ Real.exp (S-(2/3:ℝ)*m+K*C.order^(3/2 : ℝ)) ∧
        (ind (edges (TypedEncoding.host C)) ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C) →
          (exactDesigns C).Nonempty ∧
          |Real.log (exactDesigns C).card-(S-(2/3:ℝ)*m)| ≤ K*C.order^(2-s)) := by
  sorry

end DLP.Palomar
