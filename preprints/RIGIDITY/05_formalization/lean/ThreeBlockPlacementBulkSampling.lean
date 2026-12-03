import ThreeBlockPlacementGroupPartitions
import ThreeBlockPlacementBulkGeometry

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {C J : Type} [Fintype C] [LinearOrder C] [Fintype J]

theorem placement_reserve_bulk_original_label {V : Type} [Fintype V]
    {cell : V → C} (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hLoad : ∀ u z, placementDirectedDegree cell available u z = ∑ i, (demand i).directedLoad u z)
    (hSupport : SupportsPair (placementBulkFaces demand bulk) x y) :
    let D := placement_sampling_pair_ledger demand bulk available x y hne hTypes hLoad
    ∃ l : D.labels, l.1 = none ∧ D.base l = placementBulkDensity demand bulk x y := by
  intro D
  obtain ⟨_,i,hi,hb⟩ := (placement_bulk_supports_pair demand bulk x y).mp hSupport
  have hm : none ∈ D.labels := by
    change none ∈ @Finset.image J (Option J) (Classical.decEq _) (placementReserveKind bulk)
      (placementPairTypes demand x y)
    rw [placement_reserve_image_classical]
    exact (placement_reserve_bulk_label demand bulk x y).mpr ⟨i,hi,hb⟩
  let l : D.labels := ⟨none,hm⟩
  have hMass : D.mass l = placementBulkPairMass demand bulk x y := by
    change (∑ i ∈ placementPairClass demand (placementReserveKind bulk) x y none, (demand i).count) = _
    rw [placement_reserve_bulk_class] <;> rfl
  refine ⟨l,rfl,?_⟩
  unfold ReservePairLedger.base placementBulkDensity
  rw [hMass,reserve_cell_card x,reserve_cell_card y]

/-- The reserve label is present exactly on a supported pair, and its
density is the one computed from the internal bulk records. -/
theorem placement_reserve_bulk_base {V : Type} [Fintype V]
    {cell : V → C} (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hLoad : ∀ u z, placementDirectedDegree cell available u z = ∑ i, (demand i).directedLoad u z) :
    let D := placement_sampling_pair_ledger demand bulk available x y hne hTypes hLoad
    ∀ l : D.labels, l.1 = none →
      SupportsPair (placementBulkFaces demand bulk) x y ∧
        D.base l = placementBulkDensity demand bulk x y := by
  intro D l hl
  have hm : none ∈ D.labels := hl ▸ l.2
  change none ∈ @Finset.image J (Option J) (Classical.decEq _) (placementReserveKind bulk)
    (placementPairTypes demand x y) at hm
  rw [placement_reserve_image_classical] at hm
  have hp := (placement_bulk_supports_pair demand bulk x y).mpr
    ⟨hne,(placement_reserve_bulk_label demand bulk x y).mp hm⟩
  obtain ⟨k,hk,hBase⟩ := placement_reserve_bulk_original_label demand bulk available x y hne hTypes hLoad hp
  have he : l = k := Subtype.ext (hl.trans hk.symm)
  exact ⟨hp,he.symm ▸ hBase⟩

/-- Sampling prepares one graph of distinguished reserve labels.
Each supported pair retains its reserve color whenever that
color's density lies above the common sampling cut. -/
theorem placement_sample_bulk_group {I : Type} {η γ ζ : ℝ}
    (hη : 0 < η) (hγ : 0 < γ ∧ γ ≤ 1) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ {V : Type} [Fintype V] {cell : V → C}
        (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
        (demand : J → PlacementDemand cell) (bulk : J → Prop)
        {pairs : Finset (C × C)} (ordered : ∀ p ∈ pairs, p.1 < p.2)
        (hTypes : ∀ p : pairs, (placementPairTypes demand p.1.1 p.1.2).Nonempty),
        (∀ i, (demand i).Allows H F) →
        (∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z)) →
        ∀ (hLoad : ∀ u x, placementDirectedDegree cell (edges H \ used) u x =
          ∑ i, (demand i).directedLoad u x),
        (∀ x y, SupportsPair (placementBulkFaces demand bulk) x y →
          γ ≤ placementBulkDensity demand bulk x y) →
        Fintype.card V ≤ n →
        (∀ z, η*n ≤ (Fintype.card (ReserveFibre cell z) : ℝ)) →
        (∀ p : pairs, ∃ P : ReservePreparedPair (placement_sampling_pair_ledger demand bulk
          (edges H \ used) p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hLoad)
          (placementFibreHoles used p.1.1 p.1.2) γ, P.input.Bounds n η γ ε) →
        ∃ (G : ReserveGroupLedger cell pairs (Option J)) (A : G.Assignments)
          (parts : ∀ p : pairs, PlacementPairPartition demand (placementReserveKind bulk)
            (edges H \ used) p.1.1 p.1.2),
          (∀ p : pairs, SupportsPair (placementBulkFaces demand bulk) p.1.1 p.1.2 →
            ∃ k : (G.pair p).labels, k.1 = none ∧ (parts p).part none = reserveColorPairs (A p) k ∧
              (G.pair p).base k = placementBulkDensity demand bulk p.1.1 p.1.2 ∧ γ ≤ (G.pair p).base k) ∧
          ∀ z (S : Finset V) (kind : V → Option J), S.card ≤ 8 → G.CellQuery z S kind →
            |((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) -
              ((reserveCellVertices cell z).card : ℝ) * ∏ r ∈ S, G.baseOn (cell r) z (kind r)| ≤
                ζ*(reserveCellVertices cell z).card := by
  obtain ⟨ε,hε,N,hN⟩ := placement_sample_group_partitions (C := C) (J := J) (I := I) hη hγ hζ
  refine ⟨ε,hε,N,?_⟩
  intro n hn V _ cell H F used demand bulk pairs ordered hTypes hAllows hNonempty hLoad
    hDensity hV hSize hReady
  obtain ⟨G,A,parts,hPart,hTypical⟩ := hN n hn H F used demand bulk ordered hTypes hAllows hNonempty
    hLoad hV hSize hReady
  refine ⟨G,A,parts,?_,hTypical⟩
  intro p hp
  obtain ⟨l,hl,hBase⟩ := placement_reserve_bulk_original_label demand bulk (edges H \ used)
    p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hLoad hp
  have hDense := (hDensity _ _ hp).trans_eq hBase.symm
  let k : (G.pair p).labels := ⟨l.1,((hPart p).1 l).mpr hDense⟩
  have hk : k.1 = none := hl
  obtain ⟨l',hValue,hBase',hColor⟩ := (hPart p).2 k
  have he : l' = l := Subtype.ext hValue
  subst l'
  refine ⟨k,hk,?_,hBase'.trans hBase,hDense.trans_eq hBase'.symm⟩
  rw [← hk]
  exact hColor

#print axioms placement_sample_bulk_group
#print axioms placement_reserve_bulk_base

end

end DLP.PaperC
