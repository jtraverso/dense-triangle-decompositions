module

public import Mathlib

@[expose] public section

open Finset
noncomputable section
open Classical
namespace TypedTriangle

structure Host (V I : Type*) where
  G : SimpleGraph V
  lab : V → I

variable {V I : Type*} [Fintype V]

/-- `E(T)`: las aristas (pares no diagonales) de un conjunto de vértices `T`. -/
def triEdges (T : Finset V) : Finset (Sym2 V) := T.sym2.filter (fun e => ¬ e.IsDiag)

/-- Las aristas del host como `Finset`. -/
def edges (H : Host V I) : Finset (Sym2 V) := univ.filter (fun e => e ∈ H.G.edgeSet)

/-- Triángulo permitido: tres vértices distintos, mutuamente adyacentes, cuyo multiconjunto
de etiquetas está en `F`. -/
def IsAllowed (H : Host V I) (F : Set (Multiset I)) (T : Finset V) : Prop :=
  T.card = 3 ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.G.Adj x y) ∧ T.val.map H.lab ∈ F

/-- `𝒯(G)`: la familia de triángulos permitidos. -/
def allowed (H : Host V I) (F : Set (Multiset I)) : Finset (Finset V) :=
  univ.filter (IsAllowed H F)

/-- (D1) `D` es una descomposición permitida del conjunto de aristas `J`. -/
def IsDecomposition (H : Host V I) (F : Set (Multiset I)) (J : Finset (Sym2 V))
    (D : Finset (Finset V)) : Prop :=
  (∀ T ∈ D, IsAllowed H F T) ∧ (D : Set (Finset V)).PairwiseDisjoint triEdges ∧
    D.biUnion triEdges = J

end TypedTriangle
end


open Finset
noncomputable section
namespace DLP

structure Complex (V : Type*) where
  graph : SimpleGraph V
  faces : Finset (Finset V)
  face_valid : ∀ T ∈ faces, graph.IsNClique 3 T

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Complex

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

end Complex
end DLP
end


noncomputable section

namespace DLP.TypedEncoding

open Finset Classical TypedTriangle

variable {V : Type*} [Fintype V] [DecidableEq V]

def host (C : Complex V) : TypedTriangle.Host V V := ⟨C.graph, id⟩

def types (C : Complex V) : Set (Multiset V) :=
  {m | ∃ t ∈ C.faces, t.val = m}

end DLP.TypedEncoding
end


namespace DLP.PaperC

abbrev LeeColor := ZMod 2 × ZMod 2

end DLP.PaperC


open DLP Finset TypedTriangle
open scoped Classical BigOperators
noncomputable section
namespace DLP.PaperC.SlackTransfer.LeeFamily

def color (i : Fin 4) : LeeColor := ![0, (1, 0), (0, 1), (1, 1)] i

def leeWeight (a b : LeeColor) : ZMod 4 :=
  if a = 0 then
    if b = 0 then 2 else -1
  else if b = 0 then -1
  else if a = b then 0 else 2

theorem leeWeight_symm (a b : LeeColor) : leeWeight a b = leeWeight b a := by
  revert a b
  decide

variable {V : Type*} [Fintype V]

def leeEdgeWeight (c : V → LeeColor) : Sym2 V → ZMod 4 :=
  Sym2.lift ⟨fun x y => leeWeight (c x) (c y), fun x y => leeWeight_symm (c x) (c y)⟩

end DLP.PaperC.SlackTransfer.LeeFamily
end


namespace DLP.PaperC
open DLP Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily
open scoped Classical BigOperators symmDiff
noncomputable section

def CompleteCodegreeAtLeast {V : Type} [Fintype V] [DecidableEq V]
    (C : Complex V) (k : ℕ) : Prop :=
  ∀ u v, u ≠ v → k ≤ (C.link u v).card

theorem paperC_exact_sts_codegree_threshold :
    ∃ N : ℕ, ∀ n, N ≤ n → (n%6 = 1 ∨ n%6 = 3) →
      (∀ C : Complex (Fin n), C.graph = ⊤ → CompleteCodegreeAtLeast C (3*n/4-1) →
        ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) ∧
      (∃ C : Complex (Fin n), C.graph = ⊤ ∧ CompleteCodegreeAtLeast C (3*n/4-2) ∧
        ¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) := by sorry


theorem paperC_complete_sts_face_stability :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) (M : ℕ),
      N ≤ n → C.graph = ⊤ → (n%6 = 1 ∨ n%6 = 3) →
      200*M ≤ 51*n → (∀ u v, u ≠ v → (C.missing u v).card ≤ M) →
      (¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (edges (TypedEncoding.host C)) Q) →
      ∃ H : Complex (Fin n), H.graph = ⊤ ∧ CompleteCodegreeAtLeast H (3*n/4-2) ∧
        (¬ ∃ Q, IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
          (edges (TypedEncoding.host H)) Q) ∧
        (C.faces ∆ H.faces).card ≤ n.choose 2 * (4*M+2-n)/3 + (4*M-n)*(n-1).choose 2 := by sorry


theorem paperC_complete_sts_maximal_obstruction :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) (M : ℕ),
      N ≤ n → C.graph = ⊤ → (n % 6 = 1 ∨ n % 6 = 3) →
      200 * M ≤ 51 * n →
      (∀ u v, u ≠ v → (C.missing u v).card ≤ M) →
      (¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (edges (TypedEncoding.host C)) Q) →
      (∀ H : Complex (Fin n), H.graph = ⊤ → C.faces ⊆ H.faces →
        (¬ ∃ Q, IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
          (edges (TypedEncoding.host H)) Q) → H.faces ⊆ C.faces) →
      ∃ c : Fin n → Fin 4,
        (∀ i, Fintype.card {v : Fin n // c v = i} ≤ M) ∧
        (∑ e ∈ C.graph.edgeFinset, leeEdgeWeight (color ∘ c) e) = 2 ∧
        ∀ T : Finset (Fin n), T ∈ C.faces ↔ T.card = 3 ∧ (∑ v ∈ T, color (c v)) ≠ 0 := by sorry


end
end DLP.PaperC
