import ThreeBlockPlacementScaleSample
import ThreeBlockPlacementBulkSampling

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {V C J I : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C}

set_option maxHeartbeats 1500000 in
/-- Jointly sample the current scale and read its exact labeled
partitions on the ambient host. Every supported bulk pair has a
distinguished sampled label with the original reserve density. -/
theorem placement_sample_compact_bulk
    (current : Finset C) {η γ ζ : ℝ}
    (hη : 0 < η) (hγ : 0 < γ ∧ γ ≤ 1) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ {V I : Type} [Fintype V] {cell : V → C}
        (pairs : Finset (C × C)) (ordered : ∀ p ∈ pairs, p.1 < p.2),
      let W := PlacementScaleVertex cell current
      let ps := placementScalePairs current pairs
      let n := Fintype.card W
      N ≤ n →
      (∀ x : PlacementScaleCell current, η*n ≤ (Fintype.card (ReserveFibre cell x.1) : ℝ)) →
      ∀ (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
        (demand : J → PlacementDemand cell) (bulk : J → Prop)
        (hTypes : ∀ p : pairs, (placementPairTypes demand p.1.1 p.1.2).Nonempty)
        (hLoad : ∀ u x, placementDirectedDegree cell (edges H \ used) u x =
          ∑ i, (demand i).directedLoad u x),
        (∀ i, (demand i).Allows H F) →
        (∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z)) →
        (∀ x y, SupportsPair (placementBulkFaces demand bulk) x y →
          γ ≤ placementBulkDensity demand bulk x y) →
        (∀ p : pairs, ∃ P : ReservePreparedPair (placement_sampling_pair_ledger demand bulk
          (edges H \ used) p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hLoad)
          (placementFibreHoles used p.1.1 p.1.2) γ, P.input.Bounds n η γ ε) →
        ∃ (G : ReserveGroupLedger (Sigma.fst : W → PlacementScaleCell current) ps (Option J))
          (A : G.Assignments)
          (parts : ∀ p : ps, PlacementPairPartition demand (placementReserveKind bulk)
            (edges H \ used) p.1.1.1 p.1.2.1),
          (∀ p : ps, SupportsPair (placementBulkFaces demand bulk) p.1.1.1 p.1.2.1 →
            ∃ k : (G.pair p).labels, k.1 = none ∧
              (parts p).part none = reserveReindexPairs
                (placementScaleFibreEquiv (cell := cell) current p.1.1).symm
                (placementScaleFibreEquiv (cell := cell) current p.1.2).symm (reserveColorPairs (A p) k) ∧
              (G.pair p).base k = placementBulkDensity demand bulk p.1.1.1 p.1.2.1 ∧
              γ ≤ (G.pair p).base k) ∧
          ∀ z (S : Finset W) (kind : W → Option J), S.card ≤ 8 → G.CellQuery z S kind →
            |((reserveQueryMatches (Sigma.fst : W → PlacementScaleCell current)
                (G.assembled A) z S kind).card : ℝ) -
              ((reserveCellVertices (Sigma.fst : W → PlacementScaleCell current) z).card : ℝ) *
                ∏ r ∈ S, G.baseOn r.1 z (kind r)| ≤
                ζ*(reserveCellVertices (Sigma.fst : W → PlacementScaleCell current) z).card := by
  obtain ⟨ε,hε,N,hSample⟩ :=
    placement_sample_compact_pairs current (none : Option J) hη hγ hζ
  refine ⟨ε,hε,N,?_⟩
  intro V I _ cell pairs ordered W ps n hn hSize H F used demand bulk hTypes hLoad hAllows hNonempty hDense hReady
  let D (p : pairs) := placement_sampling_pair_ledger demand bulk
    (edges H \ used) p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hLoad
  let old (p : pairs) := placementFibreHoles (cell := cell) used p.1.1 p.1.2
  obtain ⟨G,A,raw,hRaw,hTypical⟩ := hSample pairs ordered hn hSize D old hReady
  have hLive (p : pairs) (r : ReserveFibre cell p.1.1) (c : ReserveFibre cell p.1.2) :
      (D p).live r c ↔ (r,c) ∉ old p :=
    placement_pair_ledger_live_iff_not_used H F demand (placementReserveKind bulk) used
      p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hAllows hNonempty hLoad r c
  have hParts (p : ps) := placement_partition_from_labels demand (placementReserveKind bulk)
    (edges H \ used) p.1.1.1 p.1.2.1 (ordered _ (placementScalePairOrigin p).2).ne
    (hTypes (placementScalePairOrigin p)) hLoad (raw p) (hRaw p).1
    (fun e => (hLive (placementScalePairOrigin p) e.1 e.2).trans ((hRaw p).2.1 e)) (hRaw p).2.2.1
  choose parts hPart using hParts
  refine ⟨G,A,parts,?_,hTypical⟩
  intro p hp
  obtain ⟨l,hl,hBase⟩ := placement_reserve_bulk_original_label demand bulk (edges H \ used)
    p.1.1.1 p.1.2.1 (ordered _ (placementScalePairOrigin p).2).ne
    (hTypes (placementScalePairOrigin p)) hLoad hp
  have hγ' := (hDense _ _ hp).trans_eq hBase.symm
  let k : (G.pair p).labels := ⟨l.1,((hRaw p).2.2.2.1 l).mpr hγ'⟩
  obtain ⟨l',hVal,hBase',hColor⟩ := (hRaw p).2.2.2.2 k
  have he : l' = l := Subtype.ext hVal
  subst l'
  refine ⟨k,hl,?_,hBase'.trans hBase,hγ'.trans_eq hBase'.symm⟩
  rw [← hl,hPart p l,hColor]

#print axioms placement_sample_compact_bulk

end

end DLP.PaperC
