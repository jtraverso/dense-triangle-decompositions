import ThreeBlockReserveSparsePair

namespace DLP.PaperC

open Finset
open scoped Classical

/-- The two degree lists for one sparse label. The totals and uniform
degree bounds are retained with the label when ordering the list. -/
structure ReserveSparseDemand (X Y : Type*) [Fintype X] [Fintype Y] where
  left : X → ℕ
  right : Y → ℕ
  total : ℕ
  dx : ℕ
  dy : ℕ
  leftTotal : ∑ x : X, left x = total
  rightTotal : ∑ y : Y, right y = total
  leftBound : ∀ x, left x ≤ dx
  rightBound : ∀ y, right y ≤ dy

def ReserveSparseMargins {X Y : Type*} [Fintype X] [Fintype Y] (hx hy : ℕ) :
    List (ReserveSparseDemand X Y) → Prop
  | [] => True
  | d :: ds =>
    d.dy*(hx+d.dx) + d.dx*(hy+d.dy) + d.dx + d.dy < d.total ∧
      ReserveSparseMargins (hx + d.dx) (hy + d.dy) ds

noncomputable def ReserveSparseRealizes {X Y : Type*} [Fintype X] [Fintype Y]
    (d : ReserveSparseDemand X Y) (S : Finset (X × Y)) : Prop :=
  S.card = d.total ∧
    (∀ x, (placementPartners S Prod.snd Prod.fst x).card = d.left x) ∧
    (∀ y, (placementPartners S Prod.fst Prod.snd y).card = d.right y)

private theorem reserve_partner_union_le {E A B : Type*} [DecidableEq E]
    (U S : Finset E) (a : E → A) (b : E → B) (v : B) :
    (placementPartners (U ∪ S) a b v).card ≤
      (placementPartners U a b v).card + (placementPartners S a b v).card := by
  unfold placementPartners
  rw [filter_union,image_union]
  exact card_union_le _ _

/-- Place all the sparse labels in order. At every step the bounds on
previously forbidden degrees are the old bounds plus the degrees of
the labels already placed. -/
theorem reserve_place_sparse_labels {X Y : Type*} [Fintype X] [Fintype Y]
    (labels : List (ReserveSparseDemand X Y)) (used : Finset (X × Y)) (hx hy : ℕ)
    (hHX : ∀ x, (placementPartners used Prod.snd Prod.fst x).card ≤ hx)
    (hHY : ∀ y, (placementPartners used Prod.fst Prod.snd y).card ≤ hy)
    (hMargins : ReserveSparseMargins hx hy labels) :
    ∃ pieces : List (Finset (X × Y)), List.Forall₂ ReserveSparseRealizes labels pieces ∧
      pieces.Pairwise Disjoint ∧ ∀ S ∈ pieces, Disjoint S used := by
  induction labels generalizing used hx hy with
  | nil =>
    exact ⟨[],List.Forall₂.nil,List.Pairwise.nil,by simp⟩
  | cons d ds ih =>
    obtain ⟨hSize,hTail⟩ := hMargins
    obtain ⟨S,hAvoid,hCard,hX,hY⟩ := reserve_place_sparse_pair used d.left d.right d.total
      d.dx d.dy hx hy d.leftTotal d.rightTotal d.leftBound d.rightBound hHX hHY hSize
    have hBoundX (x : X) : (placementPartners (used ∪ S) Prod.snd Prod.fst x).card ≤ hx+d.dx :=
      (reserve_partner_union_le used S Prod.snd Prod.fst x).trans
        (Nat.add_le_add (hHX x) ((hX x).trans_le (d.leftBound x)))
    have hBoundY (y : Y) : (placementPartners (used ∪ S) Prod.fst Prod.snd y).card ≤ hy+d.dy :=
      (reserve_partner_union_le used S Prod.fst Prod.snd y).trans
        (Nat.add_le_add (hHY y) ((hY y).trans_le (d.rightBound y)))
    obtain ⟨tail,hReal,hDisj,hFree⟩ := ih (used ∪ S) (hx+d.dx) (hy+d.dy) hBoundX hBoundY hTail
    refine ⟨S :: tail,List.Forall₂.cons ⟨hCard,hX,hY⟩ hReal,List.pairwise_cons.mpr ⟨?_,hDisj⟩,?_⟩
    · intro T ht
      exact ((hFree T ht).mono_right (subset_union_right (s₁ := used))).symm
    · intro T ht
      rcases List.mem_cons.mp ht with rfl | he
      · exact hAvoid
      · exact (hFree T he).mono_right (subset_union_left (s₂ := S))

#print axioms reserve_place_sparse_labels

end DLP.PaperC
