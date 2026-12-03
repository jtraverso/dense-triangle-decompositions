import ThreeBlockPlacementScaleChart
import ThreeBlockPlacementBulkGeometry

namespace DLP.PaperC

open Finset
open scoped Classical DLP.PaperC

noncomputable section

variable {V C J : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C}

def placementScaleBulkDemand (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (current : Finset C)
    (hInside : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)
    (i : {i // bulk i}) :
    PlacementDemand (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current) :=
  (demand i.1).onScale current (hInside i.1 i.2 _ (Or.inl rfl))
    (hInside i.1 i.2 _ (Or.inr (Or.inl rfl))) (hInside i.1 i.2 _ (Or.inr (Or.inr rfl)))

section

variable (demand : J → PlacementDemand cell) (bulk : J → Prop) (current : Finset C)
    (hInside : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)

theorem placement_scale_bulk_signature (i : {i // bulk i}) :
    (placementScaleBulkDemand demand bulk current hInside i).signature.map Subtype.val =
      (demand i.1).signature := by
  simp [placementScaleBulkDemand,PlacementDemand.onScale,PlacementDemand.signature]

theorem placement_scale_bulk_contains (i : {i // bulk i}) (x : PlacementScaleCell current) :
    (placementScaleBulkDemand demand bulk current hInside i).Contains x ↔ (demand i.1).Contains x.1 := by
  simp only [placementScaleBulkDemand,PlacementDemand.onScale,PlacementDemand.Contains,Subtype.ext_iff]

theorem placement_scale_bulk_pair_types (x y : PlacementScaleCell current) :
    (placementPairTypes (placementScaleBulkDemand demand bulk current hInside) x y).map
      (Function.Embedding.subtype bulk) = (placementPairTypes demand x.1 y.1).filter bulk := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    obtain ⟨hx,hy⟩ := (placement_mem_pair_types _ _ _ _).mp hj
    exact mem_filter.mpr ⟨(placement_mem_pair_types demand _ _ _).mpr
      ⟨(placement_scale_bulk_contains _ _ _ _ j x).mp hx,
        (placement_scale_bulk_contains _ _ _ _ j y).mp hy⟩,j.2⟩
  · intro hi
    obtain ⟨h,hb⟩ := mem_filter.mp hi
    obtain ⟨hx,hy⟩ := (placement_mem_pair_types demand _ _ _).mp h
    let j : {i // bulk i} := ⟨i,hb⟩
    exact mem_map.mpr ⟨j,(placement_mem_pair_types _ _ _ _).mpr
      ⟨(placement_scale_bulk_contains _ _ _ _ j x).mpr hx,
        (placement_scale_bulk_contains _ _ _ _ j y).mpr hy⟩,rfl⟩

theorem placement_scale_bulk_mass (x y : PlacementScaleCell current) :
    placementBulkPairMass (placementScaleBulkDemand demand bulk current hInside) (fun _ => True) x y =
      placementBulkPairMass demand bulk x.1 y.1 := by
  unfold placementBulkPairMass
  rw [filter_true,← placement_scale_bulk_pair_types demand bulk current hInside x y,sum_map] <;> rfl

theorem placement_scale_bulk_density (x y : PlacementScaleCell current) :
    placementBulkDensity (placementScaleBulkDemand demand bulk current hInside) (fun _ => True) x y =
      placementBulkDensity demand bulk x.1 y.1 := by
  have hCard (z : PlacementScaleCell current) :
      (reserveCellVertices (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current) z).card =
        (reserveCellVertices cell z.1).card := by
    rw [reserve_cell_card z,reserve_cell_card z.1]
    exact @Fintype.card_congr _ _ _ _ (placementScaleFibreEquiv (cell := cell) current z)
  unfold placementBulkDensity
  rw [placement_scale_bulk_mass,hCard x,hCard y]

theorem placement_scale_bulk_supports_pair (x y : PlacementScaleCell current) :
    SupportsPair (placementBulkFaces (placementScaleBulkDemand demand bulk current hInside)
      (fun _ => True)) x y ↔ SupportsPair (placementBulkFaces demand bulk) x.1 y.1 := by
  rw [placement_bulk_supports_pair,placement_bulk_supports_pair]
  constructor
  · rintro ⟨hn,i,hi,_⟩
    have hm : i.1 ∈ (placementPairTypes demand x.1 y.1).filter bulk := by
      rw [← placement_scale_bulk_pair_types demand bulk current hInside x y]
      exact mem_map.mpr ⟨i,hi,rfl⟩
    exact ⟨fun he => hn (Subtype.ext he),i.1,(mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  · rintro ⟨hn,i,hi,hb⟩
    have hm : i ∈ (placementPairTypes (placementScaleBulkDemand demand bulk current hInside) x y).map
        (Function.Embedding.subtype bulk) := by
      rw [placement_scale_bulk_pair_types demand bulk current hInside x y]
      exact mem_filter.mpr ⟨hi,hb⟩
    obtain ⟨j,hj,_⟩ := mem_map.mp hm
    exact ⟨fun he => hn (congrArg Subtype.val he),j,hj,True.intro⟩

end

#print axioms placement_scale_bulk_signature
#print axioms placement_scale_bulk_mass
#print axioms placement_scale_bulk_density
#print axioms placement_scale_bulk_supports_pair

end

end DLP.PaperC
