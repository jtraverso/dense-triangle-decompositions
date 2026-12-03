import ThreeBlockPlacementPairMargins
import ThreeBlockPlacementFibreEdges

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C J L : Type*} [Fintype V] [Fintype J] {cell : V → C}

/-- The original pair ledger realized on the physical vertices.
Labels outside the original alphabet have empty parts. -/
structure PlacementPairPartition (demand : J → PlacementDemand cell) (kind : J → L)
    (available : Finset (Sym2 V)) (x y : C) where
  part : L → Finset (ReserveFibre cell x × ReserveFibre cell y)
  disjoint : Pairwise (fun l l' => Disjoint (part l) (part l'))
  cover : ∀ e, s(e.1.1,e.2.1) ∈ available ↔ ∃ l, e ∈ part l
  count : ∀ l, (part l).card = ∑ i ∈ placementPairClass demand kind x y l, (demand i).count
  left : ∀ u l, (placementPartners (part l) Prod.snd Prod.fst u).card =
    ∑ i ∈ placementPairClass demand kind x y l, (demand i).degree u.1
  right : ∀ v l, (placementPartners (part l) Prod.fst Prod.snd v).card =
    ∑ i ∈ placementPairClass demand kind x y l, (demand i).degree v.1

theorem placement_pair_class_empty_of_absent (demand : J → PlacementDemand cell)
    (kind : J → L) (x y : C) (l : L)
    (h : l ∉ (placementPairTypes demand x y).image kind) :
    placementPairClass demand kind x y l = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact h (mem_image.mpr ⟨i,hi,he⟩)

/-- Extend the sampled parts from the ledger alphabet to the
common label alphabet while preserving every sampled part. -/
theorem placement_partition_from_labels (demand : J → PlacementDemand cell) (kind : J → L)
    (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hLoad : ∀ u c, placementDirectedDegree cell available u c = ∑ i, (demand i).directedLoad u c) :
    let D := placement_pair_ledger demand kind available x y hne hTypes hLoad
    ∀ part : D.labels → Finset (ReserveFibre cell x × ReserveFibre cell y),
      Pairwise (fun l l' => Disjoint (part l) (part l')) →
      (∀ e, D.live e.1 e.2 ↔ ∃ l, e ∈ part l) →
      (∀ l, (part l).card = D.mass l ∧
        (∀ u, (placementPartners (part l) Prod.snd Prod.fst u).card = D.left u l) ∧
        (∀ v, (placementPartners (part l) Prod.fst Prod.snd v).card = D.right v l)) →
      ∃ P : PlacementPairPartition demand kind available x y, ∀ l : D.labels, P.part l.1 = part l := by
  intro D part hSep hCover hRecords
  let f (l : L) := if h : l ∈ D.labels then part ⟨l,h⟩ else ∅
  have hIn (l : L) (h : l ∈ D.labels) : f l = part ⟨l,h⟩ := dite_eq_left h
  have hOut (l : L) (h : l ∉ D.labels) : f l = ∅ := dite_eq_right h
  let P : PlacementPairPartition demand kind available x y :=
    { part := f
      disjoint := by
        intro l l' hne
        by_cases h : l ∈ D.labels <;> by_cases h' : l' ∈ D.labels
        · rw [hIn l h,hIn l' h']
          exact hSep (fun he => hne (congrArg Subtype.val he))
        · rw [hOut l' h']
          exact disjoint_empty_right _
        · rw [hOut l h]
          exact disjoint_empty_left _
        · rw [hOut l h]
          exact disjoint_empty_left _
      cover := by
        intro e
        constructor
        · intro he
          obtain ⟨l,hl⟩ := (hCover e).mp he
          exact ⟨l.1,(hIn l.1 l.2).symm ▸ hl⟩
        · rintro ⟨l,hl⟩
          by_cases h : l ∈ D.labels
          · rw [hIn l h] at hl
            exact (hCover e).mpr ⟨⟨l,h⟩,hl⟩
          · rw [hOut l h] at hl
            exact (notMem_empty _ hl).elim
      count := by
        intro l
        by_cases h : l ∈ D.labels
        · rw [hIn l h]
          exact (hRecords ⟨l,h⟩).1
        · rw [hOut l h,placement_pair_class_empty_of_absent demand kind x y l h]
          simp
      left := by
        intro u l
        by_cases h : l ∈ D.labels
        · rw [hIn l h]
          exact (hRecords ⟨l,h⟩).2.1 u
        · rw [hOut l h,placement_pair_class_empty_of_absent demand kind x y l h]
          simp [placementPartners]
      right := by
        intro v l
        by_cases h : l ∈ D.labels
        · rw [hIn l h]
          exact (hRecords ⟨l,h⟩).2.2 v
        · rw [hOut l h,placement_pair_class_empty_of_absent demand kind x y l h]
          simp [placementPartners] }
  exact ⟨P,fun l => hIn l.1 l.2⟩

/-- A pair with no remaining type also has no available edge. This
case needs no sample. -/
def placement_empty_pair_partition (demand : J → PlacementDemand cell) (kind : J → L)
    (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : placementPairTypes demand x y = ∅)
    (hLoad : ∀ u c, placementDirectedDegree cell available u c = ∑ i, (demand i).directedLoad u c) :
    PlacementPairPartition demand kind available x y where
  part _ := ∅
  disjoint := fun _ _ _ => disjoint_empty_left _
  cover e := by
    have h := (placement_available_fibre_degrees available x y).1 e.1
    rw [hLoad,← placement_pair_degree_sum demand x y hne e.1,hTypes,sum_empty] at h
    have he : s(e.1.1,e.2.1) ∉ available := by
      intro he
      have hn : 0 < (univ.filter (fun v : ReserveFibre cell y => s(e.1.1,v.1) ∈ available)).card :=
        card_pos.mpr ⟨e.2,mem_filter.mpr ⟨mem_univ _,he⟩⟩
      rw [h] at hn
      exact (Nat.lt_irrefl _ hn)
    simp [he]
  count l := by simp [placementPairClass,hTypes]
  left u l := by simp [placementPairClass,hTypes,placementPartners]
  right v l := by simp [placementPairClass,hTypes,placementPartners]

#print axioms placement_partition_from_labels
#print axioms placement_empty_pair_partition

end

end DLP.PaperC
