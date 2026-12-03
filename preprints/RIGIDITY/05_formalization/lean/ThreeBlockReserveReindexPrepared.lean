import ThreeBlockReserveReindexPair
import ThreeBlockReserveReadPreparedPair

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {R S R' S' L : Type} [Fintype R] [Fintype S] [Fintype R'] [Fintype S']
    (er : R' ≃ R) (ec : S' ≃ S)

def reserveReindexPairs (E : Finset (R × S)) : Finset (R' × S') :=
  E.map (er.prodCongr ec).symm.toEmbedding

theorem reserve_mem_reindex_pairs (E : Finset (R × S)) (r : R') (c : S') :
    (r,c) ∈ reserveReindexPairs er ec E ↔ (er r,ec c) ∈ E := by
  simp [reserveReindexPairs, Equiv.symm_apply_eq]

private theorem reserve_card_of_equiv_mem {X Y : Type*} (f : X ≃ Y)
    (U : Finset X) (V : Finset Y) (h : ∀ x, x ∈ U ↔ f x ∈ V) :
    U.card = V.card := by
  have he : U.map f.toEmbedding = V := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact (h x).mp hx
    · intro hy
      exact mem_map.mpr ⟨f.symm y,(h _).mpr (by simpa using hy),f.apply_symm_apply y⟩
  rw [← he,card_map]

theorem reserve_reindex_left_partners (E : Finset (R × S)) (r : R') :
    (placementPartners (reserveReindexPairs er ec E) Prod.snd Prod.fst r).card =
      (placementPartners E Prod.snd Prod.fst (er r)).card := by
  apply reserve_card_of_equiv_mem ec
  intro c
  have mem_row {Y Z : Type} (S : Finset (Y × Z)) (y : Y) (z : Z) :
      z ∈ placementPartners S Prod.snd Prod.fst y ↔ (y,z) ∈ S := by
    simp only [placementPartners,mem_image,mem_filter,Prod.exists]
    constructor
    · rintro ⟨a,b,⟨hm,rfl⟩,rfl⟩
      exact hm
    · intro hm
      exact ⟨y,z,⟨hm,rfl⟩,rfl⟩
  rw [mem_row,mem_row,reserve_mem_reindex_pairs]

theorem reserve_reindex_right_partners (E : Finset (R × S)) (c : S') :
    (placementPartners (reserveReindexPairs er ec E) Prod.fst Prod.snd c).card =
      (placementPartners E Prod.fst Prod.snd (ec c)).card := by
  apply reserve_card_of_equiv_mem er
  intro r
  have mem_column {Y Z : Type} (S : Finset (Y × Z)) (y : Y) (z : Z) :
      y ∈ placementPartners S Prod.fst Prod.snd z ↔ (y,z) ∈ S := by
    simp only [placementPartners,mem_image,mem_filter,Prod.exists]
    constructor
    · rintro ⟨a,b,⟨hm,rfl⟩,rfl⟩
      exact hm
    · intro hm
      exact ⟨y,z,⟨hm,rfl⟩,rfl⟩
  rw [mem_column,mem_column,reserve_mem_reindex_pairs]

/-- Read a partition sampled on a compact chart back on the original
vertices, keeping the original color masses and degree rows. -/
theorem reserve_reindex_partition_readback
    (D : ReservePairLedger R S L) (old : Finset (R × S))
    (part : D.labels → Finset (R' × S'))
    (hDisj : Pairwise fun l l' => Disjoint (part l) (part l'))
    (hCover : ∀ e, e ∉ reserveReindexPairs er ec old ↔ ∃ l, e ∈ part l)
    (hParts : ∀ l, (part l).card = D.mass l ∧
      (∀ r, (placementPartners (part l) Prod.snd Prod.fst r).card = D.left (er r) l) ∧
      (∀ c, (placementPartners (part l) Prod.fst Prod.snd c).card = D.right (ec c) l)) :
    let back := fun l => reserveReindexPairs er.symm ec.symm (part l)
    (Pairwise fun l l' => Disjoint (back l) (back l')) ∧
      (∀ e, e ∉ old ↔ ∃ l, e ∈ back l) ∧
      (∀ l, (back l).card = D.mass l ∧
        (∀ r, (placementPartners (back l) Prod.snd Prod.fst r).card = D.left r l) ∧
        (∀ c, (placementPartners (back l) Prod.fst Prod.snd c).card = D.right c l)) := by
  intro back
  constructor
  · intro l l' hne
    apply disjoint_left.mpr
    rintro ⟨r,c⟩ hr hc
    exact disjoint_left.mp (hDisj hne)
      ((reserve_mem_reindex_pairs er.symm ec.symm _ _ _).mp hr)
      ((reserve_mem_reindex_pairs er.symm ec.symm _ _ _).mp hc)
  constructor
  · rintro ⟨r,c⟩
    have he := hCover (er.symm r,ec.symm c)
    simp only [reserve_mem_reindex_pairs,Equiv.apply_symm_apply] at he
    simpa only [back,reserve_mem_reindex_pairs] using he
  · intro l
    obtain ⟨hc,hL,hR⟩ := hParts l
    refine ⟨(card_map _).trans hc,?_,?_⟩
    · intro r
      dsimp only [back]
      rw [reserve_reindex_left_partners er.symm ec.symm,hL,Equiv.apply_symm_apply]
    · intro c
      dsimp only [back]
      rw [reserve_reindex_right_partners er.symm ec.symm,hR,Equiv.apply_symm_apply]

namespace ReserveSparseDemand

def reindex (d : ReserveSparseDemand R S) : ReserveSparseDemand R' S' where
  left r := d.left (er r)
  right c := d.right (ec c)
  total := d.total
  dx := d.dx
  dy := d.dy
  leftTotal := (er.sum_comp d.left).trans d.leftTotal
  rightTotal := (ec.sum_comp d.right).trans d.rightTotal
  leftBound r := d.leftBound (er r)
  rightBound c := d.rightBound (ec c)

end ReserveSparseDemand

theorem reserve_reindex_sparse_margins (D : List (ReserveSparseDemand R S)) (hx hy : ℕ)
    (h : ReserveSparseMargins hx hy D) :
    ReserveSparseMargins hx hy (D.map (ReserveSparseDemand.reindex er ec)) := by
  induction D generalizing hx hy with
  | nil => trivial
  | cons d ds ih =>
    exact ⟨h.1,ih _ _ h.2⟩

namespace ReserveSparsePairInput

def reindex (T : ReserveSparsePairInput R S L) : ReserveSparsePairInput R' S' L where
  labels := T.labels
  nonempty := T.nonempty
  old := reserveReindexPairs er ec T.old
  sparse := T.sparse.map (ReserveSparseDemand.reindex er ec)
  dx := T.dx
  dy := T.dy
  mass := T.mass
  left r := T.left (er r)
  right c := T.right (ec c)
  leftOld r := by rw [reserve_reindex_left_partners]; exact T.leftOld (er r)
  rightOld c := by rw [reserve_reindex_right_partners]; exact T.rightOld (ec c)
  margins := reserve_reindex_sparse_margins er ec T.sparse T.dx T.dy T.margins
  leftCapacity r := by
    simpa only [reserve_reindex_left_partners,List.map_map,Function.comp_def,
      ReserveSparseDemand.reindex,Fintype.card_congr ec] using T.leftCapacity (er r)
  rightCapacity c := by
    simpa only [reserve_reindex_right_partners,List.map_map,Function.comp_def,
      ReserveSparseDemand.reindex,Fintype.card_congr er] using T.rightCapacity (ec c)
  leftMass l := (er.sum_comp (fun r => T.left r l)).trans (T.leftMass l)
  rightMass l := (ec.sum_comp (fun c => T.right c l)).trans (T.rightMass l)

theorem reindex_base (T : ReserveSparsePairInput R S L) (l : T.labels) :
    (T.reindex er ec).base l = T.base l := by
  simp only [base,reindex,Fintype.card_congr er,Fintype.card_congr ec]

theorem reindex_bounds (T : ReserveSparsePairInput R S L) {n : ℕ} {η γ ε : ℝ}
    (h : T.Bounds n η γ ε) : (T.reindex er ec).Bounds n η γ ε := by
  have hBase (l : (T.reindex er ec).labels) : (T.reindex er ec).base l = T.base l :=
    reindex_base er ec T l
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Fintype.card_congr er] using h.leftSize
  · simpa only [Fintype.card_congr ec] using h.rightSize
  · simpa only [Fintype.card_congr er] using h.leftLe
  · simpa only [Fintype.card_congr ec] using h.rightLe
  · intro l
    rw [hBase l]
    exact h.abundant l
  · intro r
    simpa only [reindex,List.map_map,Function.comp_def,ReserveSparseDemand.reindex,
      reserve_reindex_left_partners,Fintype.card_congr ec] using h.leftHoles (er r)
  · intro c
    simpa only [reindex,List.map_map,Function.comp_def,ReserveSparseDemand.reindex,
      reserve_reindex_right_partners,Fintype.card_congr er] using h.rightHoles (ec c)
  · intro r l
    rw [hBase l,Fintype.card_congr ec]
    exact h.leftWidth (er r) l
  · intro c l
    rw [hBase l,Fintype.card_congr er]
    exact h.rightWidth (ec c) l

end ReserveSparsePairInput

/-- Prepare the same labels on another vertex chart. In particular the
list of sparse labels and every cut parameter are unchanged. -/
def ReservePreparedPair.reindex {D : ReservePairLedger R S L}
    {old : Finset (R × S)} {γ : ℝ} (P : ReservePreparedPair D old γ) :
    ReservePreparedPair (D.reindex er ec) (reserveReindexPairs er ec old) γ where
  input := P.input.reindex er ec
  read := P.read
  old_eq := congrArg (reserveReindexPairs er ec) P.old_eq
  read_value := P.read_value
  abundant l := by
    rw [ReservePairLedger.reindex_base D er ec l]
    exact P.abundant l
  sparse_records := by
    change List.Forall₂ (fun l (d : ReserveSparseDemand R' S') => d.total = D.mass l ∧
      (∀ r, d.left r = D.left (er r) l) ∧ (∀ c, d.right c = D.right (ec c) l))
      (reserveSortedLabels (univ.filter (fun l => (D.reindex er ec).base l < γ)) D.mass)
      (P.input.sparse.map (ReserveSparseDemand.reindex er ec))
    simp only [ReservePairLedger.reindex_base]
    apply List.forall₂_map_right_iff.mpr
    exact P.sparse_records.imp (fun _ _ h =>
      ⟨h.1,fun r => h.2.1 (er r),fun c => h.2.2 (ec c)⟩)
  mass := P.mass
  left r := P.left (er r)
  right c := P.right (ec c)

#print axioms ReserveSparsePairInput.reindex_bounds
#print axioms ReservePreparedPair.reindex
#print axioms reserve_reindex_partition_readback

end

end DLP.PaperC
