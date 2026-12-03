import ThreeBlockReservePairLedger

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

theorem reserve_card_filter_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) :
    ((univ : Finset X).filter (fun x => P (e x))).card = (univ.filter P).card := by
  have he : ((univ : Finset X).filter (fun x => P (e x))).map e.toEmbedding = univ.filter P := by
    ext y
    simp only [mem_map,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact h
    · intro h
      exact ⟨e.symm y,by simpa using h,e.apply_symm_apply y⟩
  rw [← he,card_map]

namespace ReservePairLedger

variable {R S R' S' L : Type*} [Fintype R] [Fintype S] [Fintype R'] [Fintype S']

/-- Transport a pair ledger to an equivalent pair of vertex sets. -/
def reindex (D : ReservePairLedger R S L) (er : R' ≃ R) (ec : S' ≃ S) :
    ReservePairLedger R' S' L where
  labels := D.labels
  nonempty := D.nonempty
  live r c := D.live (er r) (ec c)
  mass := D.mass
  left r l := D.left (er r) l
  right c l := D.right (ec c) l
  leftSum r := (D.leftSum (er r)).trans (reserve_card_filter_equiv ec (D.live (er r))).symm
  rightSum c := (D.rightSum (ec c)).trans (reserve_card_filter_equiv er (fun r => D.live r (ec c))).symm
  leftMass l := (er.sum_comp (fun r => D.left r l)).trans (D.leftMass l)
  rightMass l := (ec.sum_comp (fun c => D.right c l)).trans (D.rightMass l)

theorem reindex_base (D : ReservePairLedger R S L) (er : R' ≃ R) (ec : S' ≃ S)
    (l : D.labels) : (D.reindex er ec).base l = D.base l := by
  simp only [base,reindex,Fintype.card_congr er,Fintype.card_congr ec]

end ReservePairLedger

#print axioms ReservePairLedger.reindex_base

end

end DLP.PaperC
