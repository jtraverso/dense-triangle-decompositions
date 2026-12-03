import ThreeBlockPlacementStarPhase
import ThreeBlockPlacementRectangularSplit

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I J : Type} [Fintype V] [Fintype J] [LinearOrder C] {cell : V → C}

/-- The unique current cell comes first in a one-current record. -/
def PlacementDemand.isCurrentStar (P : PlacementDemand cell) (current : Finset C) : Prop :=
  P.x ∈ current ∧ P.y ∉ current ∧ P.z ∉ current

set_option maxHeartbeats 1500000 in
/-- Read the one-current types from the remaining alphabet and place
them in count order using the current–later partitions. -/
theorem placement_pack_current_stars (G : Host V I) (F : Set (Multiset I))
    (active current : Finset C) (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (used : Finset (Sym2 V)) (q : ℕ) {m H W ε R : ℝ}
    (hq : 1 ≤ q) (hJ : Fintype.card J ≤ q) (hm : 0 < m) (hH : 0 ≤ H) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hSmall : 2*(q : ℝ)*ε ≤ 1/8) (hCut : 4*(4*(q : ℝ)+3)*(H+W+1) ≤ R)
    (hFirst : ∀ x ∈ current, ∀ y ∈ active, y ∉ current → x < y)
    (hSize : ∀ x ∈ active, m ≤ (Fintype.card (ReserveFibre cell x) : ℝ))
    (hAllow : ∀ i, (demand i).Allows G F)
    (hActive : ∀ i x, (demand i).Contains x → x ∈ active)
    (hBulk : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)
    (hWidth : ∀ i u, (demand i).Contains (cell u) →
      |((demand i).degree u : ℝ)-(demand i).count/Fintype.card (ReserveFibre cell (cell u))| ≤ W)
    (hHigh : ∀ i, (demand i).isCurrentStar current →
      R ≤ ((demand i).count : ℝ)/Fintype.card (ReserveFibre cell (demand i).x))
    (hSepScale : ∀ x ∈ current, ∀ y ∈ active, y ∉ current →
      (Fintype.card (ReserveFibre cell x) : ℝ) ≤ ε*Fintype.card (ReserveFibre cell y))
    (hOld : ∀ u x, cell u ∈ active → x ∈ active → cell u ∉ current → x ∉ current →
      (placementDirectedDegree cell used u x : ℝ) ≤ H+q*(ε*R+W))
    (parts : ∀ p : (current ×ˢ (active \ current)),
      PlacementPairPartition demand (placementReserveKind bulk) (edges G \ used) p.1.1 p.1.2) :
    ∃ (ids : List J) (D : Finset (Finset V)), ids.Nodup ∧
      (∀ i, i ∈ ids ↔ (demand i).isCurrentStar current) ∧
      IsDecomposition G F (D.biUnion triEdges) D ∧ Disjoint (D.biUnion triEdges) used ∧
      placementWithin cell current (D.biUnion triEdges) = ∅ ∧
      (∀ u x, placementDirectedDegree cell (D.biUnion triEdges) u x = placementLoadSum (ids.map demand) u x) := by
  let S := (univ : Finset J).filter (fun i => (demand i).isCurrentStar current)
  let count (i : J) := (demand i).count
  let ids := reserveSortedLabels S count
  have hMem (i : J) : i ∈ ids ↔ (demand i).isCurrentStar current := by
    simp only [ids,reserve_sorted_labels_mem,S,mem_filter,mem_univ,true_and]
  have hNodup : ids.Nodup :=
    ((List.mergeSort_perm S.toList _).nodup_iff).mpr (nodup_toList S)
  have hLen : ids.length ≤ q := by
    dsimp only [ids]
    rw [reserve_sorted_labels_length]
    exact (card_le_univ _).trans hJ
  have hPair (x y : C) (hx : x ∈ current) (hy : y ∈ active) (hy' : y ∉ current) :
      (x,y) ∈ current ×ˢ (active \ current) := mem_product.mpr ⟨hx,mem_sdiff.mpr ⟨hy,hy'⟩⟩
  have ordered (p : C × C) (hp : p ∈ current ×ˢ (active \ current)) : p.1 < p.2 :=
    hFirst _ (mem_product.mp hp).1 _ (mem_sdiff.mp (mem_product.mp hp).2).1 (mem_sdiff.mp (mem_product.mp hp).2).2
  have hRoot (i : J) (u : V) (hu : cell u = (demand i).x) :
      ((demand i).count : ℝ)/Fintype.card (ReserveFibre cell (demand i).x)-W ≤ ((demand i).first u : ℝ) := by
    have hY : (demand i).second u = 0 := Nat.eq_zero_of_not_pos
      (fun h => (demand i).xy (hu.symm.trans ((demand i).secondSupport u h)))
    have hZ : (demand i).third u = 0 := Nat.eq_zero_of_not_pos
      (fun h => (demand i).xz (hu.symm.trans ((demand i).thirdSupport u h)))
    have hl := (abs_le.mp (hWidth i u (Or.inl hu.symm))).1
    simp only [PlacementDemand.degree,hY,hZ,Nat.add_zero,hu] at hl
    linarith only [hl]
  obtain ⟨D,hD,hFree,hWithin,hDegree⟩ := placement_pack_stars_from_partitions G F active current
    demand bulk used ordered parts ids hNodup q hq hm hH hW hε hSmall hCut hSize
    (reserve_sorted_labels_order S count) hLen (by
      intro i hi
      obtain ⟨hx,hy,hz⟩ := (hMem i).mp hi
      exact ⟨hAllow i,fun hb => hy (hBulk i hb _ (Or.inr (Or.inl rfl))),hx,hy,hz,
        hPair _ _ hx (hActive i _ (Or.inr (Or.inl rfl))) hy,
        hPair _ _ hx (hActive i _ (Or.inr (Or.inr rfl))) hz⟩)
    (fun i _ => hActive i)
    (fun i _ u hu => by have h := (abs_le.mp (hWidth i u hu)).2; linarith only [h])
    (fun i _ => hRoot i)
    (fun i hi => hHigh i ((hMem i).mp hi))
    (fun i hi => by
      obtain ⟨hx,hy,hz⟩ := (hMem i).mp hi
      exact ⟨hSepScale _ hx _ (hActive i _ (Or.inr (Or.inl rfl))) hy,
        hSepScale _ hx _ (hActive i _ (Or.inr (Or.inr rfl))) hz⟩) hOld
  exact ⟨ids,D,hNodup,hMem,hD,hFree,hWithin,hDegree⟩

#print axioms placement_pack_current_stars

end

end DLP.PaperC
