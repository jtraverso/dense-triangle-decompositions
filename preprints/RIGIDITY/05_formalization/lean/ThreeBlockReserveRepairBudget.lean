import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Int

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable def reserveCommonIn {Q V : Type*} (pool : Finset V) (queries : Finset Q)
    (N : Q → Finset V) : Finset V :=
  pool.filter (fun v => ∀ q ∈ queries, v ∈ N q)

/-- Changing the reserve labels at a bounded list of roots changes
their common-neighbor count by at most their total changed degree.
Only the queried roots contribute to the error. -/
theorem reserve_common_change {Q V : Type*} (pool : Finset V) (queries : Finset Q)
    (before after : Q → Finset V) :
    (((reserveCommonIn pool queries before).card : ℤ) -
        ((reserveCommonIn pool queries after).card : ℤ)).natAbs ≤
      ∑ q ∈ queries, ((before q \ after q) ∪ (after q \ before q)).card := by
  let A := reserveCommonIn pool queries before
  let B := reserveCommonIn pool queries after
  let changes (q : Q) := (before q \ after q) ∪ (after q \ before q)
  let U := queries.biUnion changes
  have hContain (first second : Q → Finset V)
      (hDiff : ∀ q ∈ queries, first q \ second q ⊆ changes q) :
      reserveCommonIn pool queries first ⊆ reserveCommonIn pool queries second ∪ U := by
    intro v hv
    obtain ⟨hp,hf⟩ := mem_filter.mp hv
    by_cases hU : v ∈ U
    · exact mem_union.mpr (Or.inr hU)
    · apply mem_union.mpr
      apply Or.inl
      apply mem_filter.mpr
      refine ⟨hp,?_⟩
      intro q hq
      by_contra hn
      apply hU
      exact mem_biUnion.mpr ⟨q,hq,hDiff q hq (mem_sdiff.mpr ⟨hf q hq,hn⟩)⟩
  have hab : A ⊆ B ∪ U := hContain before after (fun _ _ _ h => mem_union_left _ h)
  have hba : B ⊆ A ∪ U := hContain after before (fun _ _ _ h => mem_union_right _ h)
  have hab' : A.card ≤ B.card + U.card := (card_le_card hab).trans (card_union_le _ _)
  have hba' : B.card ≤ A.card + U.card := (card_le_card hba).trans (card_union_le _ _)
  have hU : U.card ≤ ∑ q ∈ queries, (changes q).card := card_biUnion_le
  change ((A.card : ℤ) - (B.card : ℤ)).natAbs ≤ ∑ q ∈ queries, (changes q).card
  omega

#print axioms reserve_common_change

end DLP.PaperC
