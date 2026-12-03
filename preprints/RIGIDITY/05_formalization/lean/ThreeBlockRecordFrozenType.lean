import ThreeBlockRecordEdgeExchange

namespace DLP.PaperC

open Finset
open scoped Classical

/-- If the old occurrences of a type are all frozen, every record of
that type survives balancing. The frozen edges give the coordinatewise
lower bounds. The conserved total makes all of them equalities. -/
theorem record_frozen_type_degrees {V C L : Type*} [Fintype V]
    {cell : V → C} {adj : C → C → Bool} {through : C → C → L → Bool}
    (A P : RecordEdgeLabeling cell adj through) (diagram : Finset (Sym2 V))
    (hFreeze : ∀ b w, s(b,w) ∈ diagram → P.label b w = A.label b w)
    (hTotal : ∀ c j, (∑ b ∈ recordCell cell c, P.degrees b j) =
      ∑ b ∈ recordCell cell c, A.degrees b j)
    (j : L) (hType : ∀ b w, w ∈ recordNeighbors cell adj b →
      A.label b w = j → s(b,w) ∈ diagram)
    (a : V) (hSupport : ∃ c, through (cell a) c j = true) :
    P.degrees a j = A.degrees a j := by
  obtain ⟨c,hc⟩ := hSupport
  have hCompare (b : V) (hb : b ∈ recordCell cell (cell a)) :
      A.degrees b j ≤ P.degrees b j := by
    have hb' := (mem_filter.mp hb).2
    have hc' : through (cell b) c j = true := by simpa only [hb'] using hc
    have hA := A.valid b (c,j)
    have hP := P.valid b (c,j)
    change (if through (cell b) c j then A.degrees b j else 0) = _ at hA
    change (if through (cell b) c j then P.degrees b j else 0) = _ at hP
    rw [ite_eq_left hc'] at hA hP
    rw [hA,hP]
    apply sum_le_sum
    intro w hw
    by_cases hl : (cell w,A.label b w) = (c,j)
    · have h := hFreeze b w (hType b w hw (congrArg Prod.snd hl))
      rw [h]
    · simp only [recordLabelScore,ite_eq_right hl]
      split_ifs <;> omega
  have ha : a ∈ recordCell cell (cell a) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  apply le_antisymm _ (hCompare a ha)
  by_contra! h
  have hStrict : (∑ b ∈ recordCell cell (cell a), A.degrees b j) <
      ∑ b ∈ recordCell cell (cell a), P.degrees b j :=
    sum_lt_sum hCompare ⟨a,ha,h⟩
  exact (ne_of_gt hStrict) (hTotal (cell a) j)

#print axioms record_frozen_type_degrees

end DLP.PaperC
