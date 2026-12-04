module

public import CharacterRecognition
public import SlackTransferLeeCharacter
public import SlackTransferLeeFamily

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily
open Classical

noncomputable section

variable {V : Type} [Fintype V]

private theorem leeCharacter_ind (c : V → LeeColor) (J : Finset (Sym2 V)) :
    leeCharacter c (ind J) = ∑ e ∈ J, leeEdgeWeight c e := by
  change (∑ e, (ind J e) • leeEdgeWeight c e) = _
  simp only [ind, ite_smul, one_smul, zero_smul, sum_ite_mem, univ_inter]

/-- A four-color obstruction, with the quantitative class margin from
the mixed recognition region. The graph-edge sum counts each edge once. -/
def FourClassObstruction (C : Complex V) (D : ℕ) : Prop :=
  ∃ c : V → Fin 4,
    (∀ i, 4 * D + 1 < Fintype.card {v : V // c v = i}) ∧
    (∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0) ∧
    (∑ e ∈ C.graph.edgeFinset, leeEdgeWeight (color ∘ c) e) = 2

theorem no_decomposition_of_four_class_obstruction (C : Complex V) {D : ℕ}
    (h : FourClassObstruction C D) :
    ¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
      (edges (TypedEncoding.host C)) Q := by
  obtain ⟨c, _, hc, htarget⟩ := h
  rintro ⟨Q, hQ⟩
  have hzero : ∀ T ∈ Q, leeCharacter (color ∘ c) (ind (triEdges T)) = 0 := by
    intro T hT
    have ht := (TypedEncoding.isAllowed_iff C T).mp (hQ.1 T hT)
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := card_eq_three.mp (C.face_valid T ht).card_eq
    have hs : color (c a) + color (c b) + color (c d) ≠ 0 := by
      simpa [sum_insert, hab, had, hbd, add_assoc] using hc _ ht
    change leeCharacter (color ∘ c) (Trades.triangleVector a b d) = 0
    rw [leeCharacter_triangle (color ∘ c) hab had hbd]
    simp only [Function.comp_apply, ite_eq_right hs]
  have h : leeCharacter (color ∘ c) (ind (edges (TypedEncoding.host C))) = 0 := by
    rw [ind_eq_sum_of_decomposition hQ, map_sum]
    exact sum_eq_zero hzero
  rw [SlackTransfer.encoded_edges, leeCharacter_ind, htarget] at h
  exact (by decide : (2 : ZMod 4) ≠ 0) h

/-- A Lee representation on ordinary triangles gives the same target
charge, and forces every permitted face to have nonzero color sum. -/
theorem four_class_obstruction_of_recognized_character (C : Complex V) (D : ℕ)
    (c : V → Fin 4) (p : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4)
    (hclass : ∀ i, 4 * D + 1 < Fintype.card {v : V // c v = i})
    (hzero : ∀ T ∈ C.faces, p (ind (triEdges T)) = 0)
    (hspan : ind C.graph.edgeFinset ∈ Trades.faceLattice (C.graph.cliqueFinset 3))
    (htarget : p (ind C.graph.edgeFinset) = 2)
    (hagree : ∀ T, C.graph.IsNClique 3 T →
      p (ind (triEdges T)) = leeCharacter (color ∘ c) (ind (triEdges T))) :
    FourClassObstruction C D := by
  refine ⟨c, hclass, ?_, ?_⟩
  · intro T hT
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := card_eq_three.mp (C.face_valid T hT).card_eq
    have hz := (hagree _ (C.face_valid _ hT)).symm.trans (hzero _ hT)
    change leeCharacter (color ∘ c) (Trades.triangleVector a b d) = 0 at hz
    intro hsum
    have hs : color (c a) + color (c b) + color (c d) = 0 := by
      simpa [sum_insert, hab, had, hbd, add_assoc] using hsum
    rw [leeCharacter_triangle (color ∘ c) hab had hbd] at hz
    simp only [Function.comp_apply, ite_eq_left hs] at hz
    exact (by decide : (2 : ZMod 4) ≠ 0) hz
  · have heq := characters_agree_on_ordinary C p (leeCharacter (color ∘ c)) hagree hspan
    rw [leeCharacter_ind] at heq
    exact heq.symm.trans htarget

#print axioms no_decomposition_of_four_class_obstruction
#print axioms four_class_obstruction_of_recognized_character

end
end DLP.PaperC
