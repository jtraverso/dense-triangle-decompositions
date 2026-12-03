module

public import R14SwitchOccurrencePairing
public import R14SwitchRelation

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle Round15

noncomputable section
open Classical

variable {V : Type} [Fintype V]

abbrev TriangleOccurrence (w : Finset V → ℕ) :=
  Σ T : Finset V, Fin (w T)

abbrev OccurrenceEdge (w : Finset V → ℕ) :=
  Σ o : TriangleOccurrence w, ↥(triEdges o.1)

def occurrenceByEdge (w : Finset V → ℕ) : OccurrenceEdge w ≃ Σ e : Sym2 V, EdgeOccurrence w e where
  toFun := fun ⟨⟨T,i⟩,⟨e,he⟩⟩ => ⟨e,⟨⟨T,he⟩,i⟩⟩
  invFun := fun ⟨e,⟨⟨T,he⟩,i⟩⟩ => ⟨⟨T,i⟩,⟨e,he⟩⟩
  left_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
  right_inv := by rintro ⟨_,⟨⟨_,_⟩,_⟩⟩; rfl

def positiveCopies (r : Finset V → ℤ) (T : Finset V) : ℕ := (r T).toNat

def negativeCopies (r : Finset V → ℤ) (T : Finset V) : ℕ := (-r T).toNat

/-- The complete signed incidence pairing, now indexed by triangle
occurrences on both sides, preserving the physical edge label. -/
def signedOccurrenceMatching (r : Finset V → ℤ) (hr : signedTriangleIncidence r = 0) :
    OccurrenceEdge (positiveCopies r) ≃ OccurrenceEdge (negativeCopies r) :=
  (occurrenceByEdge (positiveCopies r)).trans
    ((Equiv.sigmaCongrRight (fun e => Classical.choice (signed_edge_occurrence_pairing r hr e))).trans
      (occurrenceByEdge (negativeCopies r)).symm)

theorem signedOccurrenceMatching_edge (r : Finset V → ℤ) (hr : signedTriangleIncidence r = 0)
    (o : OccurrenceEdge (positiveCopies r)) : (signedOccurrenceMatching r hr o).2.val = o.2.val := by
  obtain ⟨⟨T,i⟩,⟨e,he⟩⟩ := o
  rfl

private theorem occurrence_card (w : Finset V → ℕ) :
    Fintype.card (TriangleOccurrence w) = ∑ T, w T := by
  rw [Fintype.card_sigma]
  simp

private theorem triangular_occurrence_edges_card (w : Finset V → ℕ)
    (hw : ∀ T, 0 < w T → T.card = 3) :
    Fintype.card (OccurrenceEdge w) = 3*Fintype.card (TriangleOccurrence w) := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _ : TriangleOccurrence w, 3 := by
      apply sum_congr rfl
      intro o _
      simp only [Fintype.card_coe]
      exact card_triEdges_three (hw o.1 (Nat.zero_le o.2.val |>.trans_lt o.2.isLt))
    _ = _ := by simp [mul_comm]

/-- The placement budgets scale linearly with the input integer
certificate, even when physical triangles appear repeatedly. -/
theorem signedOccurrenceCounts (C : Complex V) (r : Finset V → ℤ)
    (hr : r ∈ ordinaryCoefficientSubmodule C.graph) :
    ((Fintype.card (TriangleOccurrence (positiveCopies r)) : ℕ) : ℤ)+
        Fintype.card (TriangleOccurrence (negativeCopies r)) = coefficientL1 r ∧
      Fintype.card (OccurrenceEdge (positiveCopies r)) =
        3*Fintype.card (TriangleOccurrence (positiveCopies r)) ∧
      Fintype.card (OccurrenceEdge (negativeCopies r)) =
        3*Fintype.card (TriangleOccurrence (negativeCopies r)) := by
  have hT (T : Finset V) (hn : r T ≠ 0) : T.card = 3 := by
    by_contra hh
    apply hn
    exact hr T (fun h => hh h.card_eq)
  refine ⟨?_,triangular_occurrence_edges_card _ (fun T h => hT T ?_),
    triangular_occurrence_edges_card _ (fun T h => hT T ?_)⟩
  · rw [occurrence_card,occurrence_card,coefficientL1]
    push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro T _
    dsimp only [positiveCopies,negativeCopies]
    by_cases hn : 0 ≤ r T
    · rw [abs_of_nonneg hn]
      omega
    · rw [abs_of_neg (lt_of_not_ge hn)]
      omega
  · by_contra! hzero
    simp [positiveCopies,hzero] at h
  · by_contra! hzero
    simp [negativeCopies,hzero] at h

end
end DLP.Round14

#print axioms DLP.Round14.signedOccurrenceMatching_edge
#print axioms DLP.Round14.signedOccurrenceCounts
