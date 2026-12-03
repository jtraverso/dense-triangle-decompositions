import ThreeBlockPlacementReservedGraph
import ThreeBlockReserveCompletionCounts

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C J : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C} {pairs : Finset (C × C)}

def placementBulkPairMass (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (x y : C) : ℕ :=
  ∑ i ∈ (placementPairTypes demand x y).filter bulk, (demand i).count

def placementBulkDensity (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (x y : C) : ℝ :=
  (placementBulkPairMass demand bulk x y : ℝ) /
    ((reserveCellVertices cell x).card * (reserveCellVertices cell y).card)

theorem placement_bulk_pair_mass_symm (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (x y : C) : placementBulkPairMass demand bulk y x = placementBulkPairMass demand bulk x y := by
  have he : placementPairTypes demand y x = placementPairTypes demand x y := by
    ext i
    simp only [placement_mem_pair_types,and_comm]
  simp only [placementBulkPairMass,he]

theorem placement_bulk_density_symm (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (x y : C) : placementBulkDensity demand bulk y x = placementBulkDensity demand bulk x y := by
  simp only [placementBulkDensity,placement_bulk_pair_mass_symm demand bulk x y,
    mul_comm ((reserveCellVertices cell y).card : ℝ)]

theorem placement_bulk_pair_mass_le (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (available : Finset (Sym2 V)) (x y : C)
    (P : PlacementPairPartition demand (placementReserveKind bulk) available x y) :
    placementBulkPairMass demand bulk x y ≤
      (reserveCellVertices cell x).card * (reserveCellVertices cell y).card := by
  have hm := P.count none
  rw [placement_reserve_bulk_class] at hm
  unfold placementBulkPairMass
  rw [← hm, reserve_cell_card x, reserve_cell_card y, ← Fintype.card_prod]
  exact card_le_univ _

theorem placement_bulk_mass_total (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (x y : C) (hSupport : SupportsPair (placementBulkFaces demand bulk) x y)
    (hx : 0 < (reserveCellVertices cell x).card) (hy : 0 < (reserveCellVertices cell y).card) :
    ∑ z ∈ univ.filter (fun z => ({x,y,z} : Multiset C) ∈ placementBulkFaces demand bulk),
      (placementBulkQuotient demand bulk x y z : ℝ) =
    (reserveCellVertices cell x).card * (reserveCellVertices cell y).card *
      placementBulkDensity demand bulk x y := by
  have hSum :
      (∑ z ∈ univ.filter (fun z => ({x,y,z} : Multiset C) ∈ placementBulkFaces demand bulk),
        (placementBulkQuotient demand bulk x y z : ℝ)) =
      ∑ z, (placementBulkQuotient demand bulk x y z : ℝ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases h : ({x,y,z} : Multiset C) ∈ placementBulkFaces demand bulk
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,placement_bulk_quotient_zero demand bulk x y z h,Int.cast_zero]
  rw [hSum,← Int.cast_sum,placement_bulk_quotient_pair_sum demand bulk x y
    ((placement_bulk_supports_pair demand bulk x y).mp hSupport).1]
  simp only [Int.cast_sum,Int.cast_natCast,placementBulkDensity,placementBulkPairMass,Nat.cast_sum]
  field_simp

/-- The selected reserve color gives the required query on either end
of a cell pair, with the density specified by the bulk counts. -/
theorem placement_bulk_single_query {L : Type}
    (G : ReserveGroupLedger cell pairs L) (label : L)
    (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (hPairs : ∀ a b, a < b → SupportsPair (placementBulkFaces demand bulk) a b → (a,b) ∈ pairs)
    (hRead : ∀ p : pairs, SupportsPair (placementBulkFaces demand bulk) p.1.1 p.1.2 →
      ∃ k : (G.pair p).labels, k.1 = label ∧
        (G.pair p).base k = placementBulkDensity demand bulk p.1.1 p.1.2)
    (r : V) (z : C) (hs : SupportsPair (placementBulkFaces demand bulk) (cell r) z) :
    ∃ l, placementBulkPickLabel (placementBulkFaces demand bulk) label s(cell r,z) = some l ∧
      G.CellQuery z {r} (fun _ => l) ∧
      G.baseOn (cell r) z l = placementBulkDensity demand bulk (cell r) z := by
  have hne := ((placement_bulk_supports_pair demand bulk _ _).mp hs).1
  have hpick := (placement_bulk_pick_label_some (placementBulkFaces demand bulk) label
    (cell r) z label).mpr ⟨hs,rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · let p : pairs := ⟨(cell r,z),hPairs _ _ hlt hs⟩
    obtain ⟨k,hk,hBase⟩ := hRead p hs
    have hkey : (min (cell r) z,max (cell r) z) = p.1 := by
      exact Prod.ext (min_eq_left hlt.le) (max_eq_right hlt.le)
    refine ⟨label,hpick,?_,?_⟩
    · intro u hu
      obtain rfl := mem_singleton.mp hu
      exact ⟨p,Or.inl ⟨rfl,rfl⟩,hk ▸ k.2⟩
    · rw [← hk,G.baseOn_pair _ _ p hkey k,hBase]
  · let p : pairs := ⟨(z,cell r),hPairs _ _ hlt hs.symm⟩
    obtain ⟨k,hk,hBase⟩ := hRead p hs.symm
    have hkey : (min (cell r) z,max (cell r) z) = p.1 := by
      exact Prod.ext (min_eq_right hlt.le) (max_eq_left hlt.le)
    refine ⟨label,hpick,?_,?_⟩
    · intro u hu
      obtain rfl := mem_singleton.mp hu
      exact ⟨p,Or.inr ⟨rfl,rfl⟩,hk ▸ k.2⟩
    · rw [← hk,G.baseOn_pair _ _ p hkey k,hBase]
      exact placement_bulk_density_symm demand bulk (cell r) z

#print axioms placement_bulk_mass_total
#print axioms placement_bulk_single_query

end

end DLP.PaperC
