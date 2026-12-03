import ThreeBlockPlacementCompactBulkSample
import ThreeBlockPlacementCompactCompletion
import ThreeBlockPlacementCompactCover

namespace DLP.PaperC

open Finset TypedTriangle TypedTriangle.Pasch.AmbientBank
open scoped Classical DLP.PaperC

noncomputable section

variable {V C I J : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J] {cell : V → C}

set_option maxHeartbeats 1500000 in
/-- Prepared records on the scale's available pairs supply a single
sample for both the fixed rows and the internal completion. The
completed reserve uses only its distinguished physical classes. -/
theorem placement_complete_prepared_reserve
    (current : Finset C)
    (Fₛ : Set (Multiset (PlacementScaleCell current))) {η γ γReserve θ : ℝ}
    (hη : 0 < η ∧ η ≤ 1) (hγ : 0 < γ) (hReserve : γ ≤ γReserve ∧ γReserve ≤ 1) (hθ : 0 < θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ {V I : Type} [Fintype V] {cell : V → C}
        (pairs : Finset (C × C)) (ordered : ∀ p ∈ pairs, p.1 < p.2),
      let W := PlacementScaleVertex cell current
      let ps := placementScalePairs current pairs
      let n := Fintype.card W
      0 < n → N ≤ n →
      (∀ x : PlacementScaleCell current, η*n ≤ (Fintype.card (ReserveFibre cell x.1) : ℝ)) →
      ∀ (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
        (demand : J → PlacementDemand cell) (bulk : J → Prop)
        (hInside : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)
        (hTypes : ∀ p : pairs, (placementPairTypes demand p.1.1 p.1.2).Nonempty)
        (hLoad : ∀ u x, placementDirectedDegree cell (edges H \ used) u x =
          ∑ i, (demand i).directedLoad u x),
        placementBulkFaces (placementScaleBulkDemand demand bulk current hInside) (fun _ => True) = Fₛ →
        (∀ i, (demand i).Allows H F) →
        (∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z)) →
        (∀ i, bulk i → θ*(n : ℝ)^2 ≤ (demand i).count) →
        (∀ x y, SupportsPair (placementBulkFaces demand bulk) x y →
          γReserve ≤ placementBulkDensity demand bulk x y) →
        (∀ x y, x ∈ current → y ∈ current → x < y →
          SupportsPair (placementBulkFaces demand bulk) x y → (x,y) ∈ pairs) →
        (∀ p : pairs, ∃ P : ReservePreparedPair (placement_sampling_pair_ledger demand bulk
          (edges H \ used) p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hLoad)
          (placementFibreHoles used p.1.1 p.1.2) γ, P.input.Bounds n η γ ε) →
        ∃ (parts : ∀ p : ps, PlacementPairPartition demand (placementReserveKind bulk)
            (edges H \ used) p.1.1.1 p.1.2.1)
          (reserve : Finset (Sym2 V)) (D : Finset (Finset V)),
          IsDecomposition H F reserve D ∧ reserve ⊆ placementWithin cell current (edges H \ used) ∧
          (∀ u y, placementDirectedDegree cell reserve u y =
            ∑ i ∈ univ.filter bulk, (demand i).directedLoad u y) ∧
          (∀ spent : Finset (Sym2 V),
            (∀ p : ps, Disjoint spent (placementFibreEdges ((parts p).part none)
              (ordered _ (placementScalePairOrigin p).2).ne)) → Disjoint spent reserve) := by
  obtain ⟨ζ,hζ,N₁,hComplete⟩ := placement_complete_compact_bulk (J := J)
    current Fₛ hη ⟨hγ.trans_le hReserve.1,hReserve.2⟩ hθ
  obtain ⟨ε,hε,N₂,hSample⟩ := placement_sample_compact_bulk (J := J)
    current hη.1 ⟨hγ,hReserve.1.trans hReserve.2⟩ hζ
  refine ⟨ε,hε,max N₁ N₂,?_⟩
  intro V I _ cell pairs ordered W ps n hn hN hSize H F used demand bulk hInside hTypes hLoad hFaces hAllows hNonempty
    hLower hDense hPairs hReady
  obtain ⟨G,A,parts,hRead,hTypical⟩ :=
    hSample pairs ordered ((le_max_right _ _).trans hN) hSize H F used demand bulk hTypes hLoad
      hAllows hNonempty (fun x y h => hReserve.1.trans (hDense x y h)) hReady
  obtain ⟨⟨D,hD⟩,hDegree⟩ := hComplete pairs hn ((le_max_left _ _).trans hN) hSize H F G A demand bulk
    hInside (edges H \ used) parts hFaces (fun i _ => hAllows i) hLower hPairs
    (fun p hp => (hRead p hp).imp (fun _ h =>
      ⟨h.1,h.2.1,h.2.2.1,(hDense _ _ hp).trans_eq h.2.2.1.symm⟩)) hTypical
  have hSupport (x y : PlacementScaleCell current) :
      SupportsPair Fₛ x y ↔ SupportsPair (placementBulkFaces demand bulk) x.1 y.1 := by
    rw [← hFaces]
    exact placement_scale_bulk_supports_pair demand bulk current hInside x y
  have hPair (x y : PlacementScaleCell current) (hlt : x < y) (hs : SupportsPair Fₛ x y) :
      (x,y) ∈ ps :=
    mem_filter.mpr ⟨mem_univ _,hPairs _ _ x.2 y.2 hlt ((hSupport x y).mp hs)⟩
  have hColor (p : ps) (hp : SupportsPair Fₛ p.1.1 p.1.2) :
      ∃ k : (G.pair p).labels, k.1 = none ∧
        (parts p).part none = reserveReindexPairs
          (placementScaleFibreEquiv (cell := cell) current p.1.1).symm
          (placementScaleFibreEquiv (cell := cell) current p.1.2).symm (reserveColorPairs (A p) k) :=
    (hRead p ((hSupport _ _).mp hp)).imp (fun _ h => ⟨h.1,h.2.1⟩)
  have hProtect (S : Finset (Sym2 V)) :=
    placement_compact_reserve_protected current (G := G) (A := A) demand bulk (edges H \ used)
      S parts hPair hColor
  refine ⟨parts,_,D,hD,?_,hDegree,?_⟩
  · exact (hProtect ∅ (by simp)).1
  · intro S hS
    exact (hProtect S hS).2

#print axioms placement_complete_prepared_reserve

end

end DLP.PaperC
