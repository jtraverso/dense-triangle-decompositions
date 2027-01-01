module

public import DLP.Complex
public import RequestProject.TypedTriangle.Seed

@[expose] public section

/-!
# Exact encoding of prescribed faces in the existing triangle API

Giving each vertex its own label represents an arbitrary prescribed family of
faces exactly.  This encoding is used only for results needing a fractional
seed, such as weighted packing and its finite-sum identities.  It supplies no
common-neighbour or hinge hypothesis for the integral absorption theorem.
-/

noncomputable section

namespace DLP.TypedEncoding

open Finset Classical TypedTriangle

variable {V : Type*} [Fintype V] [DecidableEq V]

def host (C : Complex V) : TypedTriangle.Host V V := ⟨C.graph, id⟩

def types (C : Complex V) : Set (Multiset V) :=
  {m | ∃ t ∈ C.faces, t.val = m}

@[simp] theorem isAllowed_iff (C : Complex V) (t : Finset V) :
    TypedTriangle.IsAllowed (host C) (types C) t ↔ t ∈ C.faces := by
  constructor
  · intro h
    obtain ⟨s, hs, heq⟩ := h.2.2
    have hst : s = t := Finset.val_injective (by simpa [host] using heq)
    simpa [hst] using hs
  · intro ht
    have hc := C.face_valid t ht
    refine ⟨hc.card_eq, ?_, ?_⟩
    · intro u hu v hv huv
      exact hc.isClique hu hv huv
    · change ∃ s ∈ C.faces, s.val = t.val.map id
      exact ⟨t, ht, by simp⟩

@[simp] theorem allowed_eq (C : Complex V) :
    TypedTriangle.allowed (host C) (types C) = C.faces := by
  ext t
  simp [TypedTriangle.allowed]

/-- The input consists precisely of diffuse face weights and exact edge loads. -/
theorem seed_of_weights (C : Complex V) (B : ℝ) (μ : Finset V → ℝ)
    (hbound : ∀ t ∈ C.faces,
      1 / (B * Fintype.card V) ≤ μ t ∧ μ t ≤ B / Fintype.card V)
    (hload : ∀ u v, C.graph.Adj u v →
      ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, μ t = 1) :
    TypedTriangle.IsDiffuseSeed (host C) (types C) B μ := by
  refine ⟨fun t ht => hbound t ((isAllowed_iff C t).mp ht), ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : C.graph.Adj u v := by simpa [host] using he
    rw [allowed_eq]
    calc
      _ = ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, μ t := by
        simp only [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : u ∈ t ∧ v ∈ t
        · have heT : s(u, v) ∈ TypedTriangle.triEdges t :=
            TypedTriangle.mem_triEdges.mpr ⟨ht.1, ht.2, huv.ne⟩
          simp [ht, heT]
        · have heT : s(u, v) ∉ TypedTriangle.triEdges t := by
            intro h
            exact ht ⟨(TypedTriangle.mem_triEdges.mp h).1,
              (TypedTriangle.mem_triEdges.mp h).2.1⟩
          simp [ht, heT]
      _ = 1 := hload u v huv

end DLP.TypedEncoding
