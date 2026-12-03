import ThreeBlockPlacementRectangularAtCut
import ThreeBlockPlacementRectangularSupport

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

private theorem reserve_index_sparse_pieces {A X Y : Type*}
    {labels : List A} {pieces : List (Finset (X × Y))}
    (record : A → Finset (X × Y) → Prop)
    (hRecords : List.Forall₂ record labels pieces)
    (hLabels : labels.Nodup) (hSep : pieces.Pairwise Disjoint) :
    ∃ part : A → Finset (X × Y), labels.map part = pieces ∧
      (∀ l ∈ labels, record l (part l)) ∧
      ∀ l ∈ labels, ∀ l' ∈ labels, l ≠ l' → Disjoint (part l) (part l') := by
  induction hRecords with
  | nil =>
    exact ⟨fun _ => ∅,rfl,by simp,by simp⟩
  | @cons l P ls ps hP hTail ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp hLabels
    obtain ⟨hd,hps⟩ := List.pairwise_cons.mp hSep
    obtain ⟨part,hMap,hRecord,hPairs⟩ := ih hu hps
    let f (k : A) := if k = l then P else part k
    have hf : f l = P := by simp [f]
    have hOld (k : A) (hk : k ∈ ls) : f k = part k := by
      have hne : k ≠ l := fun h => hn (h ▸ hk)
      exact ite_eq_right hne
    have hMem (k : A) (hk : k ∈ ls) : part k ∈ ps :=
      hMap ▸ List.mem_map_of_mem hk
    refine ⟨f,?_,?_,?_⟩
    · rw [List.map_cons,hf,← hMap]
      congr 1
      exact List.map_congr_left hOld
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hf.symm ▸ hP
      · rw [hOld k hk]
        exact hRecord k hk
    · intro k hk k' hk' hne
      rcases List.mem_cons.mp hk with he | hk
      · subst k
        rcases List.mem_cons.mp hk' with he | hk'
        · exact (hne he.symm).elim
        · rw [hf,hOld _ hk']
          exact hd _ (hMem _ hk')
      · rcases List.mem_cons.mp hk' with he | hk'
        · subst k'
          rw [hOld _ hk,hf]
          exact (hd _ (hMem _ hk)).symm
        · rw [hOld _ hk,hOld _ hk']
          exact hPairs _ hk _ hk' hne

variable {X Y L : Type*} [Fintype X] [Fintype Y]

/-- Merge the placed sparse pieces and the sampled labels. Each
abundant part is exactly its original color class in the sample. -/
theorem reserve_merge_rectangular_labels_read {K : Type*} (D : ReservePairLedger X Y L)
    (old : Finset (X × Y)) (γ : ℝ) (pieces : List (Finset (X × Y)))
    (A : X → Y → Option K) (read : K → D.labels) (hRead : Function.Injective read)
    (hSparse : List.Forall₂ (fun l P => P.card = D.mass l ∧
      (∀ r, (placementPartners P Prod.snd Prod.fst r).card = D.left r l) ∧
      (∀ c, (placementPartners P Prod.fst Prod.snd c).card = D.right c l))
      (reserveSortedLabels (univ.filter (fun l => D.base l < γ)) D.mass) pieces)
    (hSep : pieces.Pairwise Disjoint) (hOld : ∀ P ∈ pieces, Disjoint P old)
    (hDense : ∀ l, γ ≤ D.base l ↔ ∃ k, read k = l)
    (hLive : ∀ r c, (A r c).isSome ↔ (r,c) ∉ old ∪ reserveSparseUnion pieces)
    (hLeft : ∀ r k, reserveRowCount A r k = D.left r (read k))
    (hRight : ∀ c k, reserveColumnCount A c k = D.right c (read k)) :
    ∃ part : D.labels → Finset (X × Y),
      Pairwise (fun l l' => Disjoint (part l) (part l')) ∧
      (∀ e, e ∉ old ↔ ∃ l, e ∈ part l) ∧
      (∀ l, (part l).card = D.mass l ∧
        (∀ r, (placementPartners (part l) Prod.snd Prod.fst r).card = D.left r l) ∧
        (∀ c, (placementPartners (part l) Prod.fst Prod.snd c).card = D.right c l)) ∧
      ∀ k, part (read k) = reserveColorPairs A k := by
  let S := (univ : Finset D.labels).filter (fun l => D.base l < γ)
  let labels := reserveSortedLabels S D.mass
  have hMem (l : D.labels) : l ∈ labels ↔ D.base l < γ := by
    rw [reserve_sorted_labels_mem]
    simp [S]
  have hNodup : labels.Nodup :=
    ((List.mergeSort_perm S.toList _).nodup_iff).mpr (nodup_toList _)
  obtain ⟨small,hMap,hRecords,hSmall⟩ := reserve_index_sparse_pieces _ hSparse hNodup hSep
  obtain ⟨hLarge,hSupport,hCounts⟩ := reserve_color_pairs_from_counts A
    (fun r c => (r,c) ∉ old ∪ reserveSparseUnion pieces)
    (fun r l => D.left r (read l)) (fun c l => D.right c (read l))
    (fun l => D.mass (read l)) hLive hLeft hRight (fun l => D.leftMass (read l))
  let pick (l : D.labels) (h : γ ≤ D.base l) := Classical.choose ((hDense l).mp h)
  have hPick (l : D.labels) (h : γ ≤ D.base l) : read (pick l h) = l :=
    Classical.choose_spec ((hDense l).mp h)
  let part (l : D.labels) :=
    if h : γ ≤ D.base l then reserveColorPairs A (pick l h) else small l
  have hs (l : D.labels) (h : ¬ γ ≤ D.base l) : part l = small l := dite_eq_right h
  have hd (l : D.labels) (h : γ ≤ D.base l) : part l = reserveColorPairs A (pick l h) :=
    dite_eq_left h
  have hColor (k : K) : part (read k) = reserveColorPairs A k := by
    have hD := (hDense (read k)).mpr ⟨k,rfl⟩
    rw [hd (read k) hD, hRead (hPick (read k) hD)]
  have hp (l : D.labels) (hl : ¬ γ ≤ D.base l) : small l ∈ pieces :=
    hMap ▸ List.mem_map_of_mem ((hMem l).mpr (lt_of_not_ge hl))
  have hCross (l : D.labels) (hl : ¬ γ ≤ D.base l) (k : K) :
      Disjoint (small l) (reserveColorPairs A k) := by
    apply disjoint_left.mpr
    rintro ⟨r,c⟩ he he'
    have hn := (hSupport r c).mpr ⟨k,he'⟩
    exact hn (mem_union_right _ ((reserve_mem_sparseUnion pieces (r,c)).mpr ⟨_,hp l hl,he⟩))
  refine ⟨part,?_,?_,?_,hColor⟩
  · intro l l' hne
    by_cases h : γ ≤ D.base l <;> by_cases h' : γ ≤ D.base l'
    · rw [hd l h,hd l' h']
      exact hLarge (fun he => hne ((hPick l h).symm.trans ((congrArg read he).trans (hPick l' h'))))
    · rw [hd l h,hs l' h']
      exact (hCross l' h' _).symm
    · rw [hs l h,hd l' h']
      exact hCross l h _
    · rw [hs l h,hs l' h']
      exact hSmall l ((hMem l).mpr (lt_of_not_ge h)) l' ((hMem l').mpr (lt_of_not_ge h')) hne
  · rintro ⟨r,c⟩
    constructor
    · intro h
      by_cases hIn : (r,c) ∈ reserveSparseUnion pieces
      · obtain ⟨P,hP,he⟩ := (reserve_mem_sparseUnion pieces _).mp hIn
        rw [← hMap] at hP
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hP
        exact ⟨l,(hs l (not_le.mpr ((hMem l).mp hl))) ▸ he⟩
      · obtain ⟨k,hk⟩ := (hSupport r c).mp (fun he => (mem_union.mp he).elim h hIn)
        exact ⟨read k,(hColor k) ▸ hk⟩
    · rintro ⟨l,hl⟩ h
      by_cases hD : γ ≤ D.base l
      · rw [hd l hD] at hl
        exact (hSupport r c).mpr ⟨_,hl⟩ (mem_union_left _ h)
      · rw [hs l hD] at hl
        exact disjoint_left.mp (hOld _ (hp l hD)) hl h
  · intro l
    by_cases hD : γ ≤ D.base l
    · rw [hd l hD]
      simpa only [hPick l hD] using hCounts (pick l hD)
    · rw [hs l hD]
      exact hRecords l ((hMem l).mpr (lt_of_not_ge hD))

/-- Merge the sparse and abundant realizations into one partition of
the available pairs, indexed by the original labels of the ledger. -/
theorem reserve_merge_rectangular_labels (D : ReservePairLedger X Y L)
    (old : Finset (X × Y)) (γ : ℝ) (pieces : List (Finset (X × Y)))
    (E : ReservePairLedger X Y D.labels) (A : X → Y → Option E.labels)
    (hSparse : List.Forall₂ (fun l P => P.card = D.mass l ∧
      (∀ r, (placementPartners P Prod.snd Prod.fst r).card = D.left r l) ∧
      (∀ c, (placementPartners P Prod.fst Prod.snd c).card = D.right c l))
      (reserveSortedLabels (univ.filter (fun l => D.base l < γ)) D.mass) pieces)
    (hSep : pieces.Pairwise Disjoint) (hOld : ∀ P ∈ pieces, Disjoint P old)
    (hDense : ∀ l, l ∈ E.labels ↔ γ ≤ D.base l)
    (hLive : ∀ r c, (A r c).isSome ↔ (r,c) ∉ old ∪ reserveSparseUnion pieces)
    (hLeft : ∀ r (l : E.labels), reserveRowCount A r l = D.left r l.1)
    (hRight : ∀ c (l : E.labels), reserveColumnCount A c l = D.right c l.1) :
    ∃ part : D.labels → Finset (X × Y),
      Pairwise (fun l l' => Disjoint (part l) (part l')) ∧
      (∀ e, e ∉ old ↔ ∃ l, e ∈ part l) ∧
      ∀ l, (part l).card = D.mass l ∧
        (∀ r, (placementPartners (part l) Prod.snd Prod.fst r).card = D.left r l) ∧
        (∀ c, (placementPartners (part l) Prod.fst Prod.snd c).card = D.right c l) := by
  have hDense' (l : D.labels) : γ ≤ D.base l ↔ ∃ k : E.labels, k.1 = l := by
    constructor
    · intro h
      exact ⟨⟨l,(hDense l).mpr h⟩,rfl⟩
    · rintro ⟨k,rfl⟩
      exact (hDense k.1).mp k.2
  obtain ⟨part,hDisj,hCover,hRecords,_⟩ :=
    reserve_merge_rectangular_labels_read D old γ pieces A Subtype.val Subtype.val_injective
      hSparse hSep hOld hDense' hLive hLeft hRight
  exact ⟨part,hDisj,hCover,hRecords⟩

#print axioms reserve_merge_rectangular_labels
#print axioms reserve_merge_rectangular_labels_read

end

end DLP.PaperC
