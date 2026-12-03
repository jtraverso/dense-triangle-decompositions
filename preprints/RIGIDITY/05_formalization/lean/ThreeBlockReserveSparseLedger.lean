import ThreeBlockReserveSparseLabels
import ThreeBlockReservePairLedger

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

local instance (priority := 2000) (p : Prop) : Decidable p := Classical.propDecidable p

variable {X Y L : Type*} [Fintype X] [Fintype Y]

def reserveSparseUnion (pieces : List (Finset (X × Y))) : Finset (X × Y) :=
  pieces.foldr (· ∪ ·) ∅

theorem reserve_mem_sparseUnion (pieces : List (Finset (X × Y))) (e : X × Y) :
    e ∈ reserveSparseUnion pieces ↔ ∃ P ∈ pieces, e ∈ P := by
  induction pieces with
  | nil => simp [reserveSparseUnion]
  | cons P Ps ih =>
    change e ∈ P ∪ reserveSparseUnion Ps ↔ _
    simp [mem_union,ih]

private theorem reserve_sparse_union_disjoint (U : Finset (X × Y))
    (pieces : List (Finset (X × Y))) (h : ∀ P ∈ pieces, Disjoint U P) :
    Disjoint U (reserveSparseUnion pieces) := by
  refine disjoint_left.mpr (fun e he hs => ?_)
  obtain ⟨P,hP,hMem⟩ := (reserve_mem_sparseUnion pieces e).mp hs
  exact disjoint_left.mp (h P hP) he hMem

private theorem reserve_partner_disjoint {E A B : Type*} (U S : Finset E)
    (a : E → A) (b : E → B) (v : B)
    (h : Disjoint U S) (hInj : ∀ x y, a x = a y → b x = b y → x = y) :
    Disjoint (placementPartners U a b v) (placementPartners S a b v) := by
  refine disjoint_left.mpr ?_
  intro z hU hS
  obtain ⟨u,hu,huz⟩ := mem_image.mp hU
  obtain ⟨s,hs,hsz⟩ := mem_image.mp hS
  obtain ⟨hu,hv⟩ := mem_filter.mp hu
  obtain ⟨hs,hw⟩ := mem_filter.mp hs
  have he := hInj u s (huz.trans hsz.symm) (hv.trans hw.symm)
  exact disjoint_left.mp h hu (he ▸ hs)

private theorem reserve_partner_card_add {E A B : Type*} (U S : Finset E)
    (a : E → A) (b : E → B) (v : B)
    (h : Disjoint U S) (hInj : ∀ x y, a x = a y → b x = b y → x = y) :
    (placementPartners (U ∪ S) a b v).card =
      (placementPartners U a b v).card + (placementPartners S a b v).card := by
  unfold placementPartners
  rw [filter_union,image_union]
  exact card_union_of_disjoint (reserve_partner_disjoint U S a b v h hInj)

private theorem reserve_sparse_fold_count {A B : Type*} (a : X × Y → A) (b : X × Y → B)
    (v : B) (hInj : ∀ x y, a x = a y → b x = b y → x = y)
    (degree : ReserveSparseDemand X Y → ℕ)
    (d : List (ReserveSparseDemand X Y)) (pieces : List (Finset (X × Y)))
    (hPair : pieces.Pairwise Disjoint)
    (hCounts : List.Forall₂ (fun k S => (placementPartners S a b v).card = degree k) d pieces) :
    (placementPartners (reserveSparseUnion pieces) a b v).card = (d.map degree).sum := by
  induction hCounts with
  | nil => simp [reserveSparseUnion,placementPartners]
  | @cons k S ks Ss hHead hTail ih =>
    obtain ⟨hAway,hRest⟩ := List.pairwise_cons.mp hPair
    change (placementPartners (S ∪ reserveSparseUnion Ss) a b v).card = degree k + (ks.map degree).sum
    rw [reserve_partner_card_add S (reserveSparseUnion Ss) a b v
      (reserve_sparse_union_disjoint S Ss hAway) hInj,hHead,ih hRest]

theorem reserve_sparse_live_row (U : Finset (X × Y)) (r : X) :
    (univ.filter (fun c : Y => (r,c) ∉ U)).card + (placementPartners U Prod.snd Prod.fst r).card =
      Fintype.card Y := by
  have he : placementPartners U Prod.snd Prod.fst r = univ.filter (fun c : Y => (r,c) ∈ U) := by
    ext c
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hb,hc⟩ := mem_image.mp h
      obtain ⟨hab,hr⟩ := mem_filter.mp hb
      simp only [Prod.fst,Prod.snd] at hr hc
      subst a
      subst b
      exact mem_filter.mpr ⟨mem_univ _,hab⟩
    · intro h
      exact mem_image.mpr ⟨(r,c),mem_filter.mpr ⟨(mem_filter.mp h).2,rfl⟩,rfl⟩
  rw [he,add_comm,card_filter_add_card_filter_not]
  simp

theorem reserve_sparse_live_col (U : Finset (X × Y)) (c : Y) :
    (univ.filter (fun r : X => (r,c) ∉ U)).card + (placementPartners U Prod.fst Prod.snd c).card =
      Fintype.card X := by
  have he : placementPartners U Prod.fst Prod.snd c = univ.filter (fun r : X => (r,c) ∈ U) := by
    ext r
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,ha,hr⟩ := mem_image.mp h
      obtain ⟨hab,hc⟩ := mem_filter.mp ha
      simp only [Prod.fst,Prod.snd] at hr hc
      subst a
      subst b
      exact mem_filter.mpr ⟨mem_univ _,hab⟩
    · intro h
      exact mem_image.mpr ⟨(r,c),mem_filter.mpr ⟨(mem_filter.mp h).2,rfl⟩,rfl⟩
  rw [he,add_comm,card_filter_add_card_filter_not]
  simp

/-- Place the sparse pieces and compute the exact remaining records.
The bounds on unavailable degrees are the initial degrees plus the
specified sparse degrees, with no dependence on how they were placed. -/
theorem reserve_pair_ledger_after_sparse (labels : Finset L) (hLabels : labels.Nonempty)
    (used : Finset (X × Y)) (sparse : List (ReserveSparseDemand X Y))
    (dx dy : ℕ) (mass : labels → ℕ) (left : X → labels → ℕ) (right : Y → labels → ℕ)
    (hDX : ∀ r, (placementPartners used Prod.snd Prod.fst r).card ≤ dx)
    (hDY : ∀ c, (placementPartners used Prod.fst Prod.snd c).card ≤ dy)
    (hMargins : ReserveSparseMargins dx dy sparse)
    (hx : ∀ r, (∑ l, left r l) + (placementPartners used Prod.snd Prod.fst r).card +
      (sparse.map (fun d => d.left r)).sum = Fintype.card Y)
    (hy : ∀ c, (∑ l, right c l) + (placementPartners used Prod.fst Prod.snd c).card +
      (sparse.map (fun d => d.right c)).sum = Fintype.card X)
    (hxMass : ∀ l, ∑ r, left r l = mass l) (hyMass : ∀ l, ∑ c, right c l = mass l) :
    ∃ (pieces : List (Finset (X × Y))) (D : ReservePairLedger X Y L), List.Forall₂ ReserveSparseRealizes sparse pieces ∧ pieces.Pairwise Disjoint ∧
      (∀ P ∈ pieces, Disjoint P used) ∧
      (∀ r c, D.live r c ↔ (r,c) ∉ used ∪ reserveSparseUnion pieces) ∧
      (∀ r, Fintype.card Y - (univ.filter (D.live r)).card =
        (placementPartners used Prod.snd Prod.fst r).card + (sparse.map (fun d => d.left r)).sum) ∧
      (∀ c, Fintype.card X - (univ.filter (fun r => D.live r c)).card =
        (placementPartners used Prod.fst Prod.snd c).card + (sparse.map (fun d => d.right c)).sum) ∧
      ∃ h : D.labels = labels,
        (∀ l, D.mass l = mass ⟨l.1,h ▸ l.2⟩) ∧
        (∀ r l, D.left r l = left r ⟨l.1,h ▸ l.2⟩) ∧
        (∀ c l, D.right c l = right c ⟨l.1,h ▸ l.2⟩) := by
  obtain ⟨pieces,hR,hD,hFree⟩ := reserve_place_sparse_labels sparse used dx dy hDX hDY hMargins
  let U := reserveSparseUnion pieces
  have hU := reserve_sparse_union_disjoint used pieces (fun P hP => (hFree P hP).symm)
  have hRow (r : X) : (placementPartners (used ∪ U) Prod.snd Prod.fst r).card =
      (placementPartners used Prod.snd Prod.fst r).card + (sparse.map (fun d => d.left r)).sum := by
    rw [reserve_partner_card_add used U _ _ r hU (fun x y h₁ h₂ => Prod.ext h₂ h₁)]
    congr 1
    exact reserve_sparse_fold_count Prod.snd Prod.fst r (fun x y h₁ h₂ => Prod.ext h₂ h₁)
      (fun d => d.left r) sparse pieces hD (hR.imp (fun _ _ h => h.2.1 r))
  have hCol (c : Y) : (placementPartners (used ∪ U) Prod.fst Prod.snd c).card =
      (placementPartners used Prod.fst Prod.snd c).card + (sparse.map (fun d => d.right c)).sum := by
    rw [reserve_partner_card_add used U _ _ c hU (fun x y h₁ h₂ => Prod.ext h₁ h₂)]
    congr 1
    exact reserve_sparse_fold_count Prod.fst Prod.snd c (fun x y h₁ h₂ => Prod.ext h₁ h₂)
      (fun d => d.right c) sparse pieces hD (hR.imp (fun _ _ h => h.2.2 c))
  have hX r := reserve_sparse_live_row (used ∪ U) r
  have hY c := reserve_sparse_live_col (used ∪ U) c
  have hsX r : ∑ l, left r l = (univ.filter (fun c => (r,c) ∉ used ∪ U)).card := by
    have hh := hX r
    rw [hRow] at hh
    have hi := hx r
    rw [Nat.add_assoc] at hi
    exact Nat.add_right_cancel (hi.trans hh.symm)
  have hsY c : ∑ l, right c l = (univ.filter (fun r => (r,c) ∉ used ∪ U)).card := by
    have hh := hY c
    rw [hCol] at hh
    have hi := hy c
    rw [Nat.add_assoc] at hi
    exact Nat.add_right_cancel (hi.trans hh.symm)
  let D : ReservePairLedger X Y L := ⟨labels,hLabels,fun r c => (r,c) ∉ used ∪ U,
    mass,left,right,hsX,hsY,hxMass,hyMass⟩
  refine ⟨pieces,D,hR,hD,hFree,fun _ _ => Iff.rfl,?_,?_,rfl,fun _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl⟩
  · intro r
    change Fintype.card Y - (univ.filter (fun c => (r,c) ∉ used ∪ U)).card = _
    have hh := hX r
    rw [hRow] at hh
    rw [← hh,Nat.add_sub_cancel_left]
  · intro c
    change Fintype.card X - (univ.filter (fun r => (r,c) ∉ used ∪ U)).card = _
    have hh := hY c
    rw [hCol] at hh
    rw [← hh,Nat.add_sub_cancel_left]

#print axioms reserve_pair_ledger_after_sparse

end

end DLP.PaperC
