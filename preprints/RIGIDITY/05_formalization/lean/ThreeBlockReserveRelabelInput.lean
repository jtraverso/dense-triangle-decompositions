import ThreeBlockReserveSparseInput

namespace DLP.PaperC

open Finset

noncomputable section

namespace ReserveSparsePairInput

variable {X Y L L' : Type*} [Fintype X] [Fintype Y]

/-- Embed the abundant labels of one pair into the common label
alphabet used by all pairs of a group. -/
def mapLabels (T : ReserveSparsePairInput X Y L) (e : L ↪ L') :
    ReserveSparsePairInput X Y L' where
  labels := T.labels.map e
  nonempty := T.nonempty.map
  old := T.old
  sparse := T.sparse
  dx := T.dx
  dy := T.dy
  mass := fun l => T.mass ((T.labels.equivMap e).symm l)
  left := fun r l => T.left r ((T.labels.equivMap e).symm l)
  right := fun c l => T.right c ((T.labels.equivMap e).symm l)
  leftOld := T.leftOld
  rightOld := T.rightOld
  margins := T.margins
  leftCapacity r := by
    rw [show (∑ l : ↥(T.labels.map e), T.left r ((T.labels.equivMap e).symm l)) = ∑ l, T.left r l from
      (T.labels.equivMap e).symm.sum_comp (T.left r)]
    exact T.leftCapacity r
  rightCapacity c := by
    rw [show (∑ l : ↥(T.labels.map e), T.right c ((T.labels.equivMap e).symm l)) = ∑ l, T.right c l from
      (T.labels.equivMap e).symm.sum_comp (T.right c)]
    exact T.rightCapacity c
  leftMass l := T.leftMass ((T.labels.equivMap e).symm l)
  rightMass l := T.rightMass ((T.labels.equivMap e).symm l)

theorem mapLabels_record (T : ReserveSparsePairInput X Y L) (e : L ↪ L') (l : T.labels) :
    (T.mapLabels e).mass (T.labels.equivMap e l) = T.mass l ∧
    (∀ r, (T.mapLabels e).left r (T.labels.equivMap e l) = T.left r l) ∧
    (∀ c, (T.mapLabels e).right c (T.labels.equivMap e l) = T.right c l) := by
  simp only [mapLabels,Equiv.symm_apply_apply,true_and,implies_true]

theorem mapLabels_bounds {T : ReserveSparsePairInput X Y L} (e : L ↪ L')
    {n : ℕ} {η γ ε : ℝ} (h : T.Bounds n η γ ε) : (T.mapLabels e).Bounds n η γ ε :=
  ⟨h.leftSize,h.rightSize,h.leftLe,h.rightLe,
    fun l => h.abundant ((T.labels.equivMap e).symm l),h.leftHoles,h.rightHoles,
    fun r l => h.leftWidth r ((T.labels.equivMap e).symm l),
    fun c l => h.rightWidth c ((T.labels.equivMap e).symm l)⟩

#print axioms mapLabels_record
#print axioms mapLabels_bounds

end ReserveSparsePairInput

end

end DLP.PaperC
