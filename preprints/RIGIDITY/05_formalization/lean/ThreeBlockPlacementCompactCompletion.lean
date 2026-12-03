import ThreeBlockPlacementCompactReserve
import ThreeBlockPlacementBulkCompletion
import ThreeBlockPlacementLiftDegree

namespace DLP.PaperC

open Finset TypedTriangle TypedTriangle.Pasch.AmbientBank
open scoped Classical DLP.PaperC

noncomputable section

variable {V C J I : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C}

set_option maxHeartbeats 1500000 in
/-- Complete the sampled reserve on the actual vertices of its
scale, then lift those very triangles to the ambient host. -/
theorem placement_complete_compact_bulk
    (current : Finset C) (Fₛ : Set (Multiset (PlacementScaleCell current)))
    {η γ θ : ℝ} (hη : 0 < η ∧ η ≤ 1) (hγ : 0 < γ ∧ γ ≤ 1) (hθ : 0 < θ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ,
      ∀ {V I : Type} [Fintype V] {cell : V → C} (pairs : Finset (C × C)),
      let W := PlacementScaleVertex cell current
      let cell' : W → PlacementScaleCell current := Sigma.fst
      let ps := placementScalePairs current pairs
      let n := Fintype.card W
      0 < n → N ≤ n →
      (∀ x : PlacementScaleCell current, η*n ≤ (Fintype.card (ReserveFibre cell x.1) : ℝ)) →
      ∀ (H : Host V I) (F : Set (Multiset I))
        (G : ReserveGroupLedger cell' ps (Option J)) (A : G.Assignments)
        (demand : J → PlacementDemand cell) (bulk : J → Prop)
        (hInside : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)
        (available : Finset (Sym2 V))
        (parts : ∀ p : ps, PlacementPairPartition demand (placementReserveKind bulk)
          available p.1.1.1 p.1.2.1),
        placementBulkFaces (placementScaleBulkDemand demand bulk current hInside) (fun _ => True) = Fₛ →
        (∀ i, bulk i → (demand i).Allows H F) →
        (∀ i, bulk i → θ*(n : ℝ)^2 ≤ (demand i).count) →
        (∀ x y, x ∈ current → y ∈ current → x < y →
          SupportsPair (placementBulkFaces demand bulk) x y → (x,y) ∈ pairs) →
        (∀ p : ps, SupportsPair (placementBulkFaces demand bulk) p.1.1.1 p.1.2.1 →
          ∃ k : (G.pair p).labels, k.1 = none ∧
            (parts p).part none = reserveReindexPairs
              (placementScaleFibreEquiv (cell := cell) current p.1.1).symm
              (placementScaleFibreEquiv (cell := cell) current p.1.2).symm
                (reserveColorPairs (A p) k) ∧
            (G.pair p).base k = placementBulkDensity demand bulk p.1.1.1 p.1.2.1 ∧
            γ ≤ (G.pair p).base k) →
        (∀ z (S : Finset W) (kind : W → Option J), S.card ≤ 8 → G.CellQuery z S kind →
          |((reserveQueryMatches cell' (G.assembled A) z S kind).card : ℝ) -
            ((reserveCellVertices cell' z).card : ℝ)*∏ r ∈ S, G.baseOn r.1 z (kind r)| ≤
              ζ*(reserveCellVertices cell' z).card) →
        let reserve := liftEdges (placementScaleEmbed cell current)
          (edges (G.reservedHost A (placementBulkPickLabel Fₛ none)))
        (∃ D, IsDecomposition H F reserve D) ∧
          ∀ u y, placementDirectedDegree cell reserve u y =
            ∑ i ∈ univ.filter bulk, (demand i).directedLoad u y := by
  obtain ⟨ζ,hζ,N,hComplete⟩ := placement_complete_sampled_bulk Fₛ (none : Option J) hη hγ hθ
  refine ⟨ζ,hζ,N,?_⟩
  intro V I _ cell pairs W cell' ps n hn hN hSize H F G A demand bulk hInside available parts hFaces hAllow hLower
    hPairs hRead hTypical
  let X (x : PlacementScaleCell current) := ReserveFibre cell x.1
  haveI (x : PlacementScaleCell current) : Nonempty (X x) := by
    have hp : (0 : ℝ) < Fintype.card (X x) :=
      (mul_pos hη.1 (Nat.cast_pos.mpr hn)).trans_le (hSize x)
    exact Fintype.card_pos_iff.mp (Nat.cast_pos.mp hp)
  let localDemand := placementScaleBulkDemand demand bulk current hInside
  let pick := placementBulkPickLabel Fₛ (none : Option J)
  let Hₛ := G.reservedHost A pick
  have hColor (p : ps) (hp : SupportsPair (placementBulkFaces demand bulk) p.1.1.1 p.1.2.1) :
      ∃ k : (G.pair p).labels, k.1 = none ∧
        (parts p).part none = reserveReindexPairs
          (placementScaleFibreEquiv (cell := cell) current p.1.1).symm
          (placementScaleFibreEquiv (cell := cell) current p.1.2).symm
            (reserveColorPairs (A p) k) :=
    (hRead p hp).imp (fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨hDeg,hCap⟩ :=
    placement_compact_reserve_records current pairs G A demand bulk hInside available parts hPairs hColor
  have hSupport (x y : PlacementScaleCell current) :
      SupportsPair Fₛ x y ↔ SupportsPair (placementBulkFaces demand bulk) x.1 y.1 := by
    rw [← hFaces]
    exact placement_scale_bulk_supports_pair demand bulk current hInside x y
  have hPair (x y : PlacementScaleCell current) (hlt : x < y) (hs : SupportsPair Fₛ x y) :
      (x,y) ∈ ps :=
    mem_filter.mpr ⟨mem_univ _,hPairs _ _ x.2 y.2 hlt ((hSupport x y).mp hs)⟩
  have hRead' : ∀ p : ps, SupportsPair Fₛ p.1.1 p.1.2 →
      ∃ k : (G.pair p).labels, k.1 = none ∧
        (G.pair p).base k = placementBulkDensity localDemand (fun _ => True) p.1.1 p.1.2 ∧
          γ ≤ (G.pair p).base k := by
    intro p hp
    obtain ⟨k,hk,_,hBase,hγ'⟩ := hRead p ((hSupport _ _).mp hp)
    refine ⟨k,hk,?_,hγ'⟩
    exact hBase.trans (placement_scale_bulk_density demand bulk current hInside _ _).symm
  obtain ⟨D,hD⟩ := hComplete X G A localDemand (fun _ => True) hn hN hSize hFaces
    (fun i _ => hLower i.1 i.2)
    (by simpa only [localDemand,← hFaces,filter_true] using hDeg)
    (by simpa only [localDemand,← hFaces] using hCap) hPair hRead' hTypical
  refine ⟨?_,?_⟩
  · refine ⟨D.image (fun T => T.map (placementScaleEmbed cell current)),?_⟩
    apply placement_lift_decomposition Hₛ H Fₛ F (placementScaleEmbed cell current) hD
    intro T hT
    have ha := hD.1 T hT
    have hType : T.val.map cell' ∈ placementBulkFaces localDemand (fun _ => True) := by
      rw [hFaces]
      exact ha.2.2
    obtain ⟨i,_,hi⟩ := hType
    apply (demand i.1).allows_of_signature H F (hAllow i.1 i.2)
    · simpa only [card_map] using ha.1
    · rw [Finset.map_val,Multiset.map_map]
      have he : cell ∘ placementScaleEmbed cell current = Subtype.val ∘ cell' :=
        funext (placement_scale_embed_cell current)
      rw [he,← Multiset.map_map,← hi,placement_scale_bulk_signature]
  · exact placement_lift_scale_bulk_degrees current (edges Hₛ) demand bulk hInside
      (by simpa only [localDemand,Hₛ,pick,← hFaces] using hDeg)

#print axioms placement_complete_compact_bulk

end

end DLP.PaperC
