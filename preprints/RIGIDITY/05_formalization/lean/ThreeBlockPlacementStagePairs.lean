import ThreeBlockPlacementBulkRecords

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V C J : Type} [Fintype V] [LinearOrder C] [Fintype J] {cell : V → C}

/-- Sample only current pairs with unplaced records. In particular,
each sampled pair has a nonempty label alphabet. -/
def placementCurrentPairs (current : Finset C) (demand : J → PlacementDemand cell) :
    Finset (C × C) :=
  (current ×ˢ current).filter (fun p => p.1 < p.2 ∧ (placementPairTypes demand p.1 p.2).Nonempty)

theorem placement_mem_current_pairs (current : Finset C) (demand : J → PlacementDemand cell) (x y : C) :
    (x,y) ∈ placementCurrentPairs current demand ↔
      (x ∈ current ∧ y ∈ current) ∧ x < y ∧ (placementPairTypes demand x y).Nonempty := by
  simp only [placementCurrentPairs,mem_filter,mem_product]

theorem placement_bulk_pair_mem_current_pairs (current : Finset C) (demand : J → PlacementDemand cell)
    (bulk : J → Prop) (x y : C) (hx : x ∈ current) (hy : y ∈ current) (hlt : x < y)
    (hBulk : SupportsPair (placementBulkFaces demand bulk) x y) :
    (x,y) ∈ placementCurrentPairs current demand := by
  obtain ⟨_,i,hi,_⟩ := (placement_bulk_supports_pair demand bulk x y).mp hBulk
  exact (placement_mem_current_pairs current demand x y).mpr ⟨⟨hx,hy⟩,hlt,i,hi⟩

theorem placement_fixed_pair_mem_current_pairs (current : Finset C) (demand : J → PlacementDemand cell)
    (i : J) (hy : (demand i).y ∈ current) (hz : (demand i).z ∈ current)
    (hlt : (demand i).y < (demand i).z) :
    ((demand i).y,(demand i).z) ∈ placementCurrentPairs current demand := by
  refine (placement_mem_current_pairs current demand _ _).mpr ⟨⟨hy,hz⟩,hlt,i,?_⟩
  exact (placement_mem_pair_types _ _ _ _).mpr ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩

#print axioms placement_mem_current_pairs
#print axioms placement_bulk_pair_mem_current_pairs
#print axioms placement_fixed_pair_mem_current_pairs

end

end DLP.PaperC
