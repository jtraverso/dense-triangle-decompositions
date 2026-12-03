import ThreeBlockReserveSparseLedger
import ThreeBlockReservePairRealization

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable local instance (priority := 2000) (p : Prop) : Decidable p := Classical.propDecidable p

/-- The pair records before the sparse labels are placed. The
capacity identities account for the already unavailable entries. -/
structure ReserveSparsePairInput (X Y L : Type*) [Fintype X] [Fintype Y] where
  labels : Finset L
  nonempty : labels.Nonempty
  old : Finset (X × Y)
  sparse : List (ReserveSparseDemand X Y)
  dx : ℕ
  dy : ℕ
  mass : labels → ℕ
  left : X → labels → ℕ
  right : Y → labels → ℕ
  leftOld : ∀ r, (placementPartners old Prod.snd Prod.fst r).card ≤ dx
  rightOld : ∀ c, (placementPartners old Prod.fst Prod.snd c).card ≤ dy
  margins : ReserveSparseMargins dx dy sparse
  leftCapacity : ∀ r, (∑ l, left r l) + (placementPartners old Prod.snd Prod.fst r).card +
    (sparse.map (fun d => d.left r)).sum = Fintype.card Y
  rightCapacity : ∀ c, (∑ l, right c l) + (placementPartners old Prod.fst Prod.snd c).card +
    (sparse.map (fun d => d.right c)).sum = Fintype.card X
  leftMass : ∀ l, ∑ r, left r l = mass l
  rightMass : ∀ l, ∑ c, right c l = mass l

namespace ReserveSparsePairInput

variable {X Y L : Type*} [Fintype X] [Fintype Y]
variable (T : ReserveSparsePairInput X Y L)

noncomputable def base (l : T.labels) : ℝ :=
  (T.mass l : ℝ) / (Fintype.card X * Fintype.card Y)

structure Bounds (n : ℕ) (η γ ε : ℝ) : Prop where
  leftSize : η*n ≤ (Fintype.card X : ℝ)
  rightSize : η*n ≤ (Fintype.card Y : ℝ)
  leftLe : Fintype.card X ≤ n
  rightLe : Fintype.card Y ≤ n
  abundant : ∀ l, γ ≤ T.base l
  leftHoles : ∀ r, ((placementPartners T.old Prod.snd Prod.fst r).card : ℝ) +
    (T.sparse.map (fun d => d.left r)).sum ≤ ε*Fintype.card Y
  rightHoles : ∀ c, ((placementPartners T.old Prod.fst Prod.snd c).card : ℝ) +
    (T.sparse.map (fun d => d.right c)).sum ≤ ε*Fintype.card X
  leftWidth : ∀ r l, |(T.left r l : ℝ) - T.base l * Fintype.card Y| ≤ ε*n
  rightWidth : ∀ c l, |(T.right c l : ℝ) - T.base l * Fintype.card X| ≤ ε*n

structure Realizes (pieces : List (Finset (X × Y))) (D : ReservePairLedger X Y L) : Prop where
  realizes : List.Forall₂ ReserveSparseRealizes T.sparse pieces
  disjoint : pieces.Pairwise Disjoint
  avoids : ∀ P ∈ pieces, Disjoint P T.old
  available : ∀ r c, D.live r c ↔ (r,c) ∉ T.old ∪ reserveSparseUnion pieces
  records : ∃ h : D.labels = T.labels,
    (∀ l, D.mass l = T.mass ⟨l.1,h ▸ l.2⟩) ∧
    (∀ r l, D.left r l = T.left r ⟨l.1,h ▸ l.2⟩) ∧
    (∀ c l, D.right c l = T.right c ⟨l.1,h ▸ l.2⟩)

/-- Place every sparse label, preserving the exact residual degree
identities and passing the stated hole budgets to the abundant phase. -/
theorem place (n : ℕ) {η γ ε : ℝ} (hB : T.Bounds n η γ ε) :
    ∃ pieces D, T.Realizes pieces D ∧ ReservePairBounds D n η γ ε := by
  obtain ⟨pieces,D,hReal,hPair,hAway,hLive,hLeft,hRight,hEq,hMass,hRow,hCol⟩ :=
    reserve_pair_ledger_after_sparse T.labels T.nonempty T.old T.sparse T.dx T.dy
      T.mass T.left T.right T.leftOld T.rightOld T.margins T.leftCapacity T.rightCapacity
      T.leftMass T.rightMass
  have hBase (l : D.labels) : D.base l = T.base ⟨l.1,hEq ▸ l.2⟩ := by
    simp only [ReservePairLedger.base,base,hMass]
  refine ⟨pieces,D,⟨hReal,hPair,hAway,hLive,hEq,hMass,hRow,hCol⟩,
    hB.leftSize,hB.rightSize,hB.leftLe,hB.rightLe,?_,?_,?_,?_,?_⟩
  · intro l
    rw [hBase]
    exact hB.abundant _
  · intro r
    rw [← Nat.cast_sub (card_le_univ _),hLeft,Nat.cast_add]
    exact hB.leftHoles r
  · intro c
    rw [← Nat.cast_sub (card_le_univ _),hRight,Nat.cast_add]
    exact hB.rightHoles c
  · intro r l
    rw [hRow,hBase]
    exact hB.leftWidth _ _
  · intro c l
    rw [hCol,hBase]
    exact hB.rightWidth _ _

end ReserveSparsePairInput

#print axioms ReserveSparsePairInput.place

end DLP.PaperC
