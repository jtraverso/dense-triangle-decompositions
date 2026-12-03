import ThreeBlockPlacementScaleBulk
import ThreeBlockPlacementScaleSample
import ThreeBlockPlacementReservedGraph

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {V C J : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C}

theorem placement_compact_reserve_pair_edges
    (current : Finset C) (pairs : Finset (C × C)) (F : Set (Multiset (PlacementScaleCell current)))
    (G : ReserveGroupLedger (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current)
      (placementScalePairs current pairs) (Option J)) (A : G.Assignments) (p : placementScalePairs current pairs)
    (part : Finset (ReserveFibre cell p.1.1.1 × ReserveFibre cell p.1.2.1))
    (k : (G.pair p).labels) (hk : k.1 = none) (hp : SupportsPair F p.1.1 p.1.2)
    (hEdges : part = reserveReindexPairs
      (placementScaleFibreEquiv (cell := cell) current p.1.1).symm
      (placementScaleFibreEquiv (cell := cell) current p.1.2).symm (reserveColorPairs (A p) k)) :
    placementFibreHoles (cell := (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current))
      (edges (G.reservedHost A (placementBulkPickLabel F none))) p.1.1 p.1.2 =
      reserveReindexPairs (placementScaleFibreEquiv (cell := cell) current p.1.1)
        (placementScaleFibreEquiv (cell := cell) current p.1.2) part := by
  let cell' : PlacementScaleVertex cell current → PlacementScaleCell current := Sigma.fst
  let H := G.reservedHost A (placementBulkPickLabel F none)
  ext e
  rcases e with ⟨r,c⟩
  have hr : cell' r.1 = p.1.1 := r.2
  have hc : cell' c.1 = p.1.2 := c.2
  have hPick : placementBulkPickLabel F none s(cell' r.1,cell' c.1) = some k.1 := by
    rw [hr,hc,hk]
    exact (placement_bulk_pick_label_some F none _ _ none).mpr ⟨hp,rfl⟩
  have hAdj : H.G.Adj r.1 c.1 ↔ A p r c = some k := by
    rw [G.reserved_adj A (placementBulkPickLabel F none) hPick,G.assembled_fibre A p r c]
    cases hA : A p r c with
    | none => simp
    | some l => simp only [Option.map_some,Option.some.injEq,Subtype.ext_iff]
  rw [hEdges]
  simp only [placementFibreHoles,mem_filter,mem_univ,true_and,reserve_mem_reindex_pairs,
    Equiv.symm_apply_apply,mem_reserveColorPairs]
  simpa [H,edges] using hAdj

set_option maxHeartbeats 1500000 in
/-- The reserve on the compact chart carries the exact bulk ledger.
The ambient partitions are used only on the selected color, so
their crossing labels need no bulk records on the compact chart. -/
theorem placement_compact_reserve_records
    (current : Finset C) (pairs : Finset (C × C))
    (G : ReserveGroupLedger (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current)
      (placementScalePairs current pairs) (Option J)) (A : G.Assignments)
    (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (hInside : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)
    (available : Finset (Sym2 V))
    (parts : ∀ p : placementScalePairs current pairs, PlacementPairPartition demand
      (placementReserveKind bulk) available p.1.1.1 p.1.2.1)
    (hPairs : ∀ x y, x ∈ current → y ∈ current → x < y →
      SupportsPair (placementBulkFaces demand bulk) x y → (x,y) ∈ pairs)
    (hColor : ∀ p : placementScalePairs current pairs,
        SupportsPair (placementBulkFaces demand bulk) p.1.1.1 p.1.2.1 →
      ∃ k : (G.pair p).labels, k.1 = none ∧
        (parts p).part none = reserveReindexPairs
          (placementScaleFibreEquiv (cell := cell) current p.1.1).symm
          (placementScaleFibreEquiv (cell := cell) current p.1.2).symm (reserveColorPairs (A p) k)) :
    let W := PlacementScaleVertex cell current
    let localDemand := placementScaleBulkDemand demand bulk current hInside
    let F := placementBulkFaces localDemand (fun _ => True)
    let reserve := edges (G.reservedHost A (placementBulkPickLabel F none))
    (∀ u y, placementDirectedDegree (Sigma.fst : W → PlacementScaleCell current) reserve u y =
      ∑ i, (localDemand i).directedLoad u y) ∧
    (∀ x y, SupportsPair F x y → placementBulkPairMass localDemand (fun _ => True) x y ≤
        (reserveCellVertices (Sigma.fst : W → PlacementScaleCell current) x).card *
          (reserveCellVertices (Sigma.fst : W → PlacementScaleCell current) y).card) := by
  intro W localDemand F reserve
  let cell' : W → PlacementScaleCell current := Sigma.fst
  let H := G.reservedHost A (placementBulkPickLabel F none)
  have hPair (x y : PlacementScaleCell current) (hlt : x < y) (hs : SupportsPair F x y) :
      (x,y) ∈ placementScalePairs current pairs := by
    exact mem_filter.mpr ⟨mem_univ _,hPairs _ _ x.2 y.2 hlt
      ((placement_scale_bulk_supports_pair demand bulk current hInside x y).mp hs)⟩
  have hRecord (p : placementScalePairs current pairs) (hp : SupportsPair F p.1.1 p.1.2) :
      placementFibreHoles (cell := cell') reserve p.1.1 p.1.2 =
        reserveReindexPairs (placementScaleFibreEquiv (cell := cell) current p.1.1)
          (placementScaleFibreEquiv (cell := cell) current p.1.2) ((parts p).part none) := by
    obtain ⟨k,hk,hEdges⟩ := hColor p
      ((placement_scale_bulk_supports_pair demand bulk current hInside _ _).mp hp)
    exact placement_compact_reserve_pair_edges current pairs F G A p ((parts p).part none) k hk hp hEdges
  have hCount (x y : PlacementScaleCell current)
      (f : {i // bulk i} → ℕ) (g : J → ℕ) (h : ∀ i : {i // bulk i}, f i = g i.1) :
      ∑ i ∈ placementPairTypes localDemand x y, f i =
        ∑ i ∈ (placementPairTypes demand x.1 y.1).filter bulk, g i := by
    rw [← placement_scale_bulk_pair_types demand bulk current hInside x y,sum_map]
    exact sum_congr rfl (fun i _ => h i)
  constructor
  · let hDir := placement_bulk_directed_of_pairs (cell := cell') reserve localDemand (fun _ => True)
    have hSupported : ∀ u v, s(u,v) ∈ reserve → SupportsPair F (cell' u) (cell' v) := by
      intro u v he
      have hAdj : H.G.Adj u v := by simpa [H,reserve,edges] using he
      obtain ⟨k,hk,_⟩ := hAdj
      exact ((placement_bulk_pick_label_some F none _ _ k).mp hk).1
    have hDegree := hDir hSupported (by
      intro a b hab hs
      let p : placementScalePairs current pairs := ⟨(a,b),hPair a b hab hs⟩
      let ea := placementScaleFibreEquiv (cell := cell) current a
      let eb := placementScaleFibreEquiv (cell := cell) current b
      obtain ⟨hLeft,hRight⟩ := placement_fibre_holes_degrees (cell := cell') (x := a) (y := b) reserve
      rw [hRecord p hs] at hLeft hRight
      constructor
      · intro r
        rw [← hLeft r,reserve_reindex_left_partners,(parts p).left,placement_reserve_bulk_class]
        symm
        simpa only [filter_true] using hCount a b (fun i => (localDemand i).degree r.1)
          (fun i => (demand i).degree (ea r).1) (fun i =>
            congrArg (demand i.1).degree (placement_scale_fibre_embed current a r).symm)
      · intro c
        rw [← hRight c,reserve_reindex_right_partners,(parts p).right,placement_reserve_bulk_class]
        symm
        simpa only [filter_true] using hCount a b (fun i => (localDemand i).degree c.1)
          (fun i => (demand i).degree (eb c).1) (fun i =>
            congrArg (demand i.1).degree (placement_scale_fibre_embed current b c).symm))
    intro u y
    simpa only [filter_true] using hDegree u y
  · intro x y hs
    rw [placement_scale_bulk_mass]
    rw [reserve_cell_card x,reserve_cell_card y,
      Fintype.card_congr (placementScaleFibreEquiv (cell := cell) current x),
      Fintype.card_congr (placementScaleFibreEquiv (cell := cell) current y),
      ← reserve_cell_card x.1,← reserve_cell_card y.1]
    have hn := ((placement_bulk_supports_pair localDemand (fun _ => True) x y).mp hs).1
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact placement_bulk_pair_mass_le demand bulk available _ _ (parts ⟨(x,y),hPair x y hlt hs⟩)
    · rw [← placement_bulk_pair_mass_symm demand bulk x.1 y.1,mul_comm]
      exact placement_bulk_pair_mass_le demand bulk available _ _ (parts ⟨(y,x),hPair y x hlt hs.symm⟩)

#print axioms placement_compact_reserve_pair_edges
#print axioms placement_compact_reserve_records

end

end DLP.PaperC
