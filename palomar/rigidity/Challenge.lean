module

public import Mathlib

@[expose] public section

/-!
# Exact Steiner triple system codegree threshold and stability

At every sufficiently large admissible order, the first theorem gives
the minimum pair codegree forcing a spanning Steiner triple system.
The second bounds the number of face edits to an extremal Lee obstruction
on the same vertex set.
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


namespace DLP.PaperC
def CompleteCodegreeAtLeast {V : Type} [Fintype V] [DecidableEq V]
    (C : Complex V) (k : ℕ) : Prop :=
  ∀ u v, u ≠ v → k ≤ (C.link u v).card
end DLP.PaperC

namespace DLP.PaperC.Palomar
open Finset SimpleGraph TypedTriangle
open scoped Classical symmDiff

theorem paperC_exact_sts_codegree_threshold :
    ∃ N : ℕ, ∀ n, N ≤ n → (n%6 = 1 ∨ n%6 = 3) →
      (∀ C : Complex (Fin n), C.graph = ⊤ → CompleteCodegreeAtLeast C (3*n/4-1) →
        ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) ∧
      (∃ C : Complex (Fin n), C.graph = ⊤ ∧ CompleteCodegreeAtLeast C (3*n/4-2) ∧
        ¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) := by
  sorry

theorem paperC_complete_sts_face_stability :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) (M : ℕ),
      N ≤ n → C.graph = ⊤ → (n%6 = 1 ∨ n%6 = 3) →
      200*M ≤ 51*n → (∀ u v, u ≠ v → (C.missing u v).card ≤ M) →
      (¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (edges (TypedEncoding.host C)) Q) →
      ∃ H : Complex (Fin n), H.graph = ⊤ ∧ CompleteCodegreeAtLeast H (3*n/4-2) ∧
        (¬ ∃ Q, IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
          (edges (TypedEncoding.host H)) Q) ∧
        (C.faces ∆ H.faces).card ≤ n.choose 2 * (4*M+2-n)/3 + (4*M-n)*(n-1).choose 2 := by
  sorry

end DLP.PaperC.Palomar
