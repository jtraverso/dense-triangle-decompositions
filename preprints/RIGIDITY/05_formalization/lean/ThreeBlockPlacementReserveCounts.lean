import ThreeBlockPlacementPairPartition
import ThreeBlockReserveDistinguishedHost
import ThreeBlockPlacementRectangularSupport

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

theorem placement_sampled_reserve_pair_edges {V C J : Type}
    [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C} {pairs : Finset (C × C)}
    (G : ReserveGroupLedger cell pairs (Option J)) (A : G.Assignments)
    (pick : Sym2 C → Option (Option J)) (p : pairs)
    (demand : J → PlacementDemand cell) (bulk : J → Prop) (available : Finset (Sym2 V))
    (P : PlacementPairPartition demand (placementReserveKind bulk) available p.1.1 p.1.2)
    (k : (G.pair p).labels) (hPick : pick s(p.1.1,p.1.2) = some k.1)
    (hColor : P.part none = reserveColorPairs (A p) k) :
    placementFibreHoles (cell := cell) (edges (G.reservedHost A pick)) p.1.1 p.1.2 =
      P.part none := by
  ext e
  have hr := e.1.2
  have hc := e.2.2
  have hAdj : (G.reservedHost A pick).G.Adj e.1.1 e.2.1 ↔ A p e.1 e.2 = some k := by
    rw [G.reserved_adj A pick (by rw [hr,hc]; exact hPick),G.assembled_fibre A p e.1 e.2]
    cases hA : A p e.1 e.2 with
    | none => simp
    | some l => simp only [Option.map_some,Option.some.injEq,Subtype.ext_iff]
  simp only [placementFibreHoles,mem_filter,mem_univ,true_and,hColor,mem_reserveColorPairs]
  simpa [edges] using hAdj

/-- The reserved host has the exact bulk counts and degrees read
from its sampled color class on each selected cell pair. -/
theorem placement_sampled_reserve_pair_records {V C J : Type}
    [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C} {pairs : Finset (C × C)}
    (G : ReserveGroupLedger cell pairs (Option J)) (A : G.Assignments)
    (pick : Sym2 C → Option (Option J)) (p : pairs)
    (demand : J → PlacementDemand cell) (bulk : J → Prop) (available : Finset (Sym2 V))
    (P : PlacementPairPartition demand (placementReserveKind bulk) available p.1.1 p.1.2)
    (k : (G.pair p).labels) (hPick : pick s(p.1.1,p.1.2) = some k.1)
    (hColor : P.part none = reserveColorPairs (A p) k) :
    let H := G.reservedHost A pick
    let internal := (placementPairTypes demand p.1.1 p.1.2).filter bulk
    (placementFibreHoles (cell := cell) (edges H) p.1.1 p.1.2).card =
      ∑ i ∈ internal, (demand i).count ∧
      (∀ r : ReserveFibre cell p.1.1, placementDirectedDegree cell (edges H) r.1 p.1.2 =
        ∑ i ∈ internal, (demand i).degree r.1) ∧
      ∀ c : ReserveFibre cell p.1.2, placementDirectedDegree cell (edges H) c.1 p.1.1 =
        ∑ i ∈ internal, (demand i).degree c.1 := by
  intro H internal
  have hEdges := placement_sampled_reserve_pair_edges G A pick p demand bulk available P k hPick hColor
  obtain ⟨hLeft,hRight⟩ :=
    placement_fibre_holes_degrees (cell := cell) (x := p.1.1) (y := p.1.2) (edges H)
  rw [hEdges] at hLeft hRight
  refine ⟨?_,?_,?_⟩
  · rw [hEdges,P.count,placement_reserve_bulk_class]
  · intro r
    rw [← hLeft r,P.left,placement_reserve_bulk_class]
  · intro c
    rw [← hRight c,P.right,placement_reserve_bulk_class]

#print axioms placement_sampled_reserve_pair_edges
#print axioms placement_sampled_reserve_pair_records

end

end DLP.PaperC
