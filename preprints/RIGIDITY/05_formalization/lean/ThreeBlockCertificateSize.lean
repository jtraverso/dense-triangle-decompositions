import ThreeBlockGroupedCertificate

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type} [Fintype V] [Fintype C]
  {G : Host V I} {F : Set (Multiset I)} {cell : V → C} {adj : C → C → Bool}
  {named : Finset C} {W b b' : ℕ}

theorem PlacementGroupedCertificate.diagram_card (A : PlacementGroupedCertificate G F cell adj named W b b') :
    A.diagram.card ≤ b * Fintype.card (Finset C) := by
  have h : recordTinyFaces cell A.diagram b = A.diagram := by
    apply filter_eq_self.mpr
    intro T hT
    have ht := (A.tinyTypes T hT).2
    have hcard := A.tinyCount (T.image cell) ht
    change (recordTypeFaces cell A.diagram (T.image cell)).card < b
    rw [hcard]
    exact ht
  rw [← h]
  exact record_tiny_card cell A.diagram b

theorem PlacementGroupedCertificate.marked_card (A : PlacementGroupedCertificate G F cell adj named W b b')
    (hNamed : ∀ x ∈ named, ∃ u, cell u = x ∧ ∀ v, cell v = x → v = u) :
    (placementMarkedVertices cell named A.diagram).card ≤ named.card + 3 * (b*Fintype.card (Finset C)) := by
  let singletons : Finset V := univ.filter (fun v => cell v ∈ named)
  have hSingle : singletons.card ≤ named.card := by
    apply card_le_card_of_injOn cell (fun v hv => (mem_filter.mp hv).2)
    intro u hu v _ huv
    obtain ⟨w,_,hw⟩ := hNamed (cell u) (mem_filter.mp hu).2
    exact (hw u rfl).trans (hw v huv.symm).symm
  have hDiagram : (A.diagram.biUnion id).card ≤ 3*A.diagram.card := by
    refine card_biUnion_le.trans ?_
    change (∑ T ∈ A.diagram, T.card) ≤ _
    rw [sum_congr rfl (fun T hT => (A.diagramDecomposes.1 T hT).1)]
    simp [Nat.mul_comm]
  exact (card_union_le singletons _).trans
    (Nat.add_le_add hSingle (hDiagram.trans (Nat.mul_le_mul_left 3 A.diagram_card)))

#print axioms PlacementGroupedCertificate.diagram_card
#print axioms PlacementGroupedCertificate.marked_card

end

end DLP.PaperC
