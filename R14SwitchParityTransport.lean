module

public import R14SwitchIncidenceTransport
public import DLP.IntegralAudit.ParityLedger

@[expose] public section

namespace DLP.Round14
open Finset

noncomputable section
open Classical

variable {V : Type} [Fintype V]

private theorem occurrence_sum (w : Finset V → ℕ) (f : Finset V → ZMod 2) :
    (∑ i : TriangleOccurrence w, f i.1) = ∑ T, w T • f T := by
  rw [Fintype.sum_sigma]
  simp only [sum_const,card_univ,Fintype.card_fin]

/-- The signed certificate and its two unfolded occurrence lists
have the same marked parity, even for repeated triangles. -/
theorem hard_signed_occurrence_parity (C : Complex V) (r : Finset V → ℤ) :
    (∑ i : TriangleOccurrence (positiveCopies r), if i.1 ∈ hardLayer C 4 then (1 : ZMod 2) else 0) +
    (∑ i : TriangleOccurrence (negativeCopies r), if i.1 ∈ hardLayer C 4 then (1 : ZMod 2) else 0) =
      hardTriangleParity C r := by
  let f (T : Finset V) := if T ∈ hardLayer C 4 then (1 : ZMod 2) else 0
  change (∑ i : TriangleOccurrence (positiveCopies r), f i.1)+
    (∑ i : TriangleOccurrence (negativeCopies r), f i.1) = ∑ T, r T • f T
  rw [occurrence_sum,occurrence_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  have hsplit : (positiveCopies r T : ℤ)-(negativeCopies r T : ℤ) = r T := by
    dsimp only [positiveCopies,negativeCopies]
    omega
  have hneg : ∀ z : ZMod 2, -z = z := by decide
  rw [← hsplit,sub_zsmul,natCast_zsmul,natCast_zsmul]
  exact congrArg (fun z : ZMod 2 => positiveCopies r T • f T + z)
    (hneg (negativeCopies r T • f T)).symm

/-- Subdivision contributions cancel between matched copies because
the matching is a bijection on edge occurrences. -/
theorem matched_route_parity_cancels (r : Finset V → ℤ) (h : Round15.signedTriangleIncidence r = 0)
    (mark : OccurrenceEdge (positiveCopies r) → ZMod 2) :
    (∑ i : OccurrenceEdge (positiveCopies r), mark i) +
      (∑ j : OccurrenceEdge (negativeCopies r), mark ((signedOccurrenceMatching r h).symm j)) = 0 := by
  have hf := Equiv.sum_comp (signedOccurrenceMatching r h).symm mark
  rw [hf]
  exact (by decide : ∀ z : ZMod 2, z+z = 0) _

/-- Either one local comparison switches the mark or the sum of the
private changes is odd, which switches the global modes. -/
theorem switch_local_or_global_odd {I : Type*} [Fintype I]
    (old subdivision privateDiff : I → ZMod 2)
    (hSub : (∑ i, subdivision i) = 0) (hOld : (∑ i, old i) = 1) :
    (∃ i, old i+subdivision i+privateDiff i = 1) ∨ (∑ i, privateDiff i) = 1 := by
  by_cases h : ∃ i, old i+subdivision i+privateDiff i = 1
  · exact Or.inl h
  · have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact Or.inr (DLP.IntegralAudit.switch_cancellation old subdivision privateDiff
      (fun i => (hbit _).resolve_right (fun h' => h ⟨i,h'⟩)) hSub hOld)

end
end DLP.Round14

#print axioms DLP.Round14.hard_signed_occurrence_parity
#print axioms DLP.Round14.matched_route_parity_cancels
#print axioms DLP.Round14.switch_local_or_global_odd


