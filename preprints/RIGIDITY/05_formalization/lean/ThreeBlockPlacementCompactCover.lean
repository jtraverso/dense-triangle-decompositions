import ThreeBlockPlacementCompactReserve
import ThreeBlockPlacementLiftDecomposition
import ThreeBlockPlacementFixedInput

namespace DLP.PaperC

open Finset TypedTriangle TypedTriangle.Pasch.AmbientBank
open scoped Classical DLP.PaperC

noncomputable section

variable {V C J : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C}

set_option maxHeartbeats 1500000 in
/-- The compact reserved graph lifts to exactly the union of its
distinguished physical pair classes. -/
theorem placement_compact_reserve_lift_cover
    (current : Finset C) (pairs : Finset (C × C)) (F : Set (Multiset (PlacementScaleCell current)))
    (G : ReserveGroupLedger (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current)
      (placementScalePairs current pairs) (Option J)) (A : G.Assignments)
    (parts : ∀ p : placementScalePairs current pairs,
      Finset (ReserveFibre cell p.1.1.1 × ReserveFibre cell p.1.2.1))
    (hPairs : ∀ a b : PlacementScaleCell current, a < b → SupportsPair F a b →
      (a,b) ∈ placementScalePairs current pairs)
    (hColor : ∀ p : placementScalePairs current pairs, SupportsPair F p.1.1 p.1.2 →
      ∃ k : (G.pair p).labels, k.1 = none ∧
        parts p = reserveReindexPairs
          (placementScaleFibreEquiv (cell := cell) current p.1.1).symm
          (placementScaleFibreEquiv (cell := cell) current p.1.2).symm (reserveColorPairs (A p) k)) :
    let reserve := edges (G.reservedHost A (placementBulkPickLabel F none))
    ∀ e, e ∈ liftEdges (placementScaleEmbed cell current) reserve ↔
      ∃ p : placementScalePairs current pairs, SupportsPair F p.1.1 p.1.2 ∧
        e ∈ placementFibreEdges (parts p)
          (fun h => (G.ordered p.1 p.2).ne (Subtype.ext h)) := by
  intro reserve
  let W := PlacementScaleVertex cell current
  let e₀ := placementScaleEmbed cell current
  let cell' : W → PlacementScaleCell current := Sigma.fst
  let ps := placementScalePairs current pairs
  let er (p : ps) := placementScaleFibreEquiv (cell := cell) current p.1.1
  let ec (p : ps) := placementScaleFibreEquiv (cell := cell) current p.1.2
  let hne (p : ps) : p.1.1.1 ≠ p.1.2.1 :=
    fun h => (G.ordered p.1 p.2).ne (Subtype.ext h)
  have hRead (p : ps) (hs : SupportsPair F p.1.1 p.1.2)
      (r : ReserveFibre cell' p.1.1) (c : ReserveFibre cell' p.1.2) :
      s(r.1,c.1) ∈ reserve ↔ (er p r,ec p c) ∈ parts p := by
    obtain ⟨k,hk,hPart⟩ := hColor p hs
    have he := placement_compact_reserve_pair_edges current pairs F G A p (parts p) k hk hs hPart
    calc
      _ ↔ (r,c) ∈ placementFibreHoles (cell := cell') reserve p.1.1 p.1.2 := by
        simp only [placementFibreHoles,mem_filter,mem_univ,true_and]
      _ ↔ _ := by
        rw [he]
        exact reserve_mem_reindex_pairs (er p) (ec p) (parts p) r c
  have hOrdered (u v : W) (huv : cell' u < cell' v)
      (hs : SupportsPair F (cell' u) (cell' v)) (he : s(u,v) ∈ reserve) :
      ∃ p : ps, SupportsPair F p.1.1 p.1.2 ∧ s(e₀ u,e₀ v) ∈ placementFibreEdges (parts p) (hne p) := by
    let p : ps := ⟨(cell' u,cell' v),hPairs _ _ huv hs⟩
    let r : ReserveFibre cell' p.1.1 := ⟨u,rfl⟩
    let c : ReserveFibre cell' p.1.2 := ⟨v,rfl⟩
    have hIn := (hRead p hs r c).mp he
    refine ⟨p,hs,mem_map.mpr ⟨(er p r,ec p c),hIn,?_⟩⟩
    change s((er p r).1,(ec p c).1) = s(e₀ u,e₀ v)
    rw [placement_scale_fibre_embed,placement_scale_fibre_embed]
  intro e
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    induction a using Sym2.ind with
    | _ u v =>
      change ∃ p : ps, SupportsPair F p.1.1 p.1.2 ∧
        s(e₀ u,e₀ v) ∈ placementFibreEdges (parts p) (hne p)
      have hAdj : (G.reservedHost A (placementBulkPickLabel F none)).G.Adj u v := by
        simpa [reserve,edges] using ha
      obtain ⟨l,hl,hAssigned⟩ := hAdj
      have hs := ((placement_bulk_pick_label_some F none (cell' u) (cell' v) l).mp hl).1
      have hn : cell' u ≠ cell' v := by
        intro h
        have hnot : ((cell' u,cell' v) : PlacementScaleCell current × PlacementScaleCell current) ∉ ps := by
          intro he
          exact (G.ordered _ he).ne h
        have hnot' : ((cell' v,cell' u) : PlacementScaleCell current × PlacementScaleCell current) ∉ ps := by
          intro he
          exact (G.ordered _ he).ne h.symm
        change (u.1,v.1) ∉ placementScalePairs current pairs at hnot
        change (v.1,u.1) ∉ placementScalePairs current pairs at hnot'
        simp [ReserveGroupLedger.assembled,hnot,hnot'] at hAssigned
      rcases lt_or_gt_of_ne hn with hlt | hlt
      · exact hOrdered u v hlt hs ha
      · rw [Sym2.eq_swap] at ha ⊢
        exact hOrdered v u hlt hs.symm ha
  · rintro ⟨p,hp,he⟩
    obtain ⟨q,hq,rfl⟩ := mem_map.mp he
    let r := (er p).symm q.1
    let c := (ec p).symm q.2
    have hc : s(r.1,c.1) ∈ reserve := (hRead p hp r c).mpr (by simpa [r,c] using hq)
    refine mem_map.mpr ⟨s(r.1,c.1),hc,?_⟩
    change s(e₀ r.1,e₀ c.1) = s(q.1.1,q.2.1)
    rw [← placement_scale_fibre_embed current p.1.1 r,
      ← placement_scale_fibre_embed current p.1.2 c]
    simp [er,ec,r,c]

/-- Ambient pair partitions both locate the lifted reserve in the
original residual and protect it from the fixed-row packing. -/
theorem placement_compact_reserve_protected
    (current : Finset C) {pairs : Finset (C × C)} {F : Set (Multiset (PlacementScaleCell current))}
    {G : ReserveGroupLedger (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current)
      (placementScalePairs current pairs) (Option J)} {A : G.Assignments}
    (demand : J → PlacementDemand cell) (bulk : J → Prop) (available spent : Finset (Sym2 V))
    (parts : ∀ p : placementScalePairs current pairs, PlacementPairPartition demand
      (placementReserveKind bulk) available p.1.1.1 p.1.2.1)
    (hPairs : ∀ a b : PlacementScaleCell current, a < b → SupportsPair F a b →
      (a,b) ∈ placementScalePairs current pairs)
    (hColor : ∀ p : placementScalePairs current pairs, SupportsPair F p.1.1 p.1.2 →
      ∃ k : (G.pair p).labels, k.1 = none ∧
        (parts p).part none = reserveReindexPairs
          (placementScaleFibreEquiv (cell := cell) current p.1.1).symm
          (placementScaleFibreEquiv (cell := cell) current p.1.2).symm (reserveColorPairs (A p) k))
    (hFree : ∀ p : placementScalePairs current pairs, Disjoint spent
      (placementFibreEdges ((parts p).part none) (fun h => (G.ordered p.1 p.2).ne (Subtype.ext h)))) :
    let reserve := liftEdges (placementScaleEmbed cell current) (edges (G.reservedHost A (placementBulkPickLabel F none)))
    reserve ⊆ placementWithin cell current available ∧ Disjoint spent reserve := by
  intro reserve
  have hCover := placement_compact_reserve_lift_cover current pairs F G A
    (fun p => (parts p).part none) hPairs hColor
  constructor
  · intro e he
    obtain ⟨p,_,hp⟩ := (hCover e).mp he
    simp only [placementWithin,mem_filter]
    refine ⟨(parts p).part_edges_available _ none hp,?_⟩
    obtain ⟨r,_,rfl⟩ := mem_map.mp hp
    intro u hu
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact r.1.2.symm ▸ p.1.1.2
    · exact r.2.2.symm ▸ p.1.2.2
  · apply disjoint_left.mpr
    intro e he hr
    obtain ⟨p,_,hp⟩ := (hCover e).mp hr
    exact disjoint_left.mp (hFree p) he hp

#print axioms placement_compact_reserve_lift_cover
#print axioms placement_compact_reserve_protected

end

end DLP.PaperC
