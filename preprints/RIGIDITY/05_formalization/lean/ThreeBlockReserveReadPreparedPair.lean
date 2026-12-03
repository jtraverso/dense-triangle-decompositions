import ThreeBlockPlacementRectangularAssembly
import ThreeBlockReservePrepareGroupPair

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {X Y L : Type*} [Fintype X] [Fintype Y]

/-- The sampling input and its relation to the original pair records. -/
structure ReservePreparedPair (D : ReservePairLedger X Y L)
    (old : Finset (X × Y)) (γ : ℝ) where
  input : ReserveSparsePairInput X Y L
  read : input.labels → D.labels
  old_eq : input.old = old
  read_value : ∀ l : input.labels, (read l).1 = l.1
  abundant : ∀ l : D.labels, l.1 ∈ input.labels ↔ γ ≤ D.base l
  sparse_records : List.Forall₂ (fun l (d : ReserveSparseDemand X Y) => d.total = D.mass l ∧
    (∀ r, d.left r = D.left r l) ∧ (∀ c, d.right c = D.right c l))
    (reserveSortedLabels (univ.filter (fun l => D.base l < γ)) D.mass) input.sparse
  mass : ∀ l : input.labels, input.mass l = D.mass (read l)
  left : ∀ r (l : input.labels), input.left r l = D.left r (read l)
  right : ∀ c (l : input.labels), input.right c l = D.right c (read l)

/-- Reading the group sample partitions all available pairs and
identifies each abundant part with the actual color class. Its
density is still the original ledger density. -/
theorem reserve_read_prepared_pair {D : ReservePairLedger X Y L}
    {old : Finset (X × Y)} {γ : ℝ} (P : ReservePreparedPair D old γ)
    (E : ReservePairLedger X Y L) (A : X → Y → Option E.labels)
    (pieces : List (Finset (X × Y))) (hReal : P.input.Realizes pieces E)
    (hLive : ∀ r c, (A r c).isSome ↔ E.live r c)
    (hLeft : ∀ r l, reserveRowCount A r l = E.left r l)
    (hRight : ∀ c l, reserveColumnCount A c l = E.right c l) :
    ∃ part : D.labels → Finset (X × Y),
      Pairwise (fun l l' => Disjoint (part l) (part l')) ∧
      (∀ e, e ∉ old ↔ ∃ l, e ∈ part l) ∧
      (∀ l, (part l).card = D.mass l ∧
        (∀ r, (placementPartners (part l) Prod.snd Prod.fst r).card = D.left r l) ∧
        (∀ c, (placementPartners (part l) Prod.fst Prod.snd c).card = D.right c l)) ∧
      (∀ l : D.labels, l.1 ∈ E.labels ↔ γ ≤ D.base l) ∧
      ∀ k : E.labels, ∃ l : D.labels, l.1 = k.1 ∧
        E.base k = D.base l ∧ part l = reserveColorPairs A k := by
  obtain ⟨hEq,hMass,hRow,hCol⟩ := hReal.records
  let index (k : E.labels) : P.input.labels := ⟨k.1,hEq ▸ k.2⟩
  let read (k : E.labels) := P.read (index k)
  have hValue (k : E.labels) : (read k).1 = k.1 := P.read_value (index k)
  have hRead : Function.Injective read := by
    intro k k' he
    exact Subtype.ext ((hValue k).symm.trans ((congrArg Subtype.val he).trans (hValue k')))
  have hLabels (l : D.labels) : l.1 ∈ E.labels ↔ γ ≤ D.base l := by
    rw [hEq]
    exact P.abundant l
  have hDense (l : D.labels) : γ ≤ D.base l ↔ ∃ k, read k = l := by
    constructor
    · intro h
      let k : E.labels := ⟨l.1,(hLabels l).mpr h⟩
      exact ⟨k,Subtype.ext (hValue k)⟩
    · rintro ⟨k,rfl⟩
      exact (hLabels (read k)).mp ((hValue k).symm ▸ k.2)
  have hSparse := reserve_join_sparse_records D P.sparse_records hReal.realizes
  have hSupport (r : X) (c : Y) : (A r c).isSome ↔ (r,c) ∉ old ∪ reserveSparseUnion pieces := by
    simp only [hLive,hReal.available,P.old_eq,mem_union]
  have hAway (E' : Finset (X × Y)) (hE' : E' ∈ pieces) : Disjoint E' old := by
    rw [← P.old_eq]
    exact hReal.avoids E' hE'
  have hLeft' (r : X) (k : E.labels) : reserveRowCount A r k = D.left r (read k) :=
    (hLeft r k).trans (congrArg (fun t : ℕ => (t : ℤ)) ((hRow r k).trans (P.left r (index k))))
  have hRight' (c : Y) (k : E.labels) : reserveColumnCount A c k = D.right c (read k) :=
    (hRight c k).trans (congrArg (fun t : ℕ => (t : ℤ)) ((hCol c k).trans (P.right c (index k))))
  obtain ⟨part,hDisj,hCover,hCounts,hColor⟩ :=
    reserve_merge_rectangular_labels_read D old γ pieces A read hRead
      hSparse hReal.disjoint hAway hDense hSupport hLeft' hRight'
  refine ⟨part,hDisj,hCover,hCounts,hLabels,?_⟩
  intro k
  refine ⟨read k,hValue k,?_,hColor k⟩
  unfold ReservePairLedger.base
  rw [(hMass k).trans (P.mass (index k))]

#print axioms reserve_read_prepared_pair

end

end DLP.PaperC
