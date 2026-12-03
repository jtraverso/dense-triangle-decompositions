import ThreeBlockPlacementDemand

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

def placement_cycle_demand (P : PlacementDemand cell) : PlacementDemand cell where
  x := P.y
  y := P.z
  z := P.x
  xy := P.yz
  xz := P.xy.symm
  yz := P.xz.symm
  count := P.count
  first := P.second
  second := P.third
  third := P.first
  firstTotal := P.secondTotal
  secondTotal := P.thirdTotal
  thirdTotal := P.firstTotal
  firstSupport := P.secondSupport
  secondSupport := P.thirdSupport
  thirdSupport := P.firstSupport

theorem placement_cycle_demand_load (P : PlacementDemand cell) (u : V) (x : C) :
    (placement_cycle_demand P).directedLoad u x = P.directedLoad u x := by
  have hContains : (placement_cycle_demand P).Contains x ↔ P.Contains x := by
    simp only [PlacementDemand.Contains,placement_cycle_demand]
    tauto
  have hDegree : (placement_cycle_demand P).degree u = P.degree u := by
    simp only [PlacementDemand.degree,placement_cycle_demand]
    omega
  simp only [PlacementDemand.directedLoad,hContains,hDegree]

theorem placement_cycle_demand_allows {G : Host V I} {F : Set (Multiset I)}
    {P : PlacementDemand cell} (h : P.Allows G F) : (placement_cycle_demand P).Allows G F := by
  intro u v w hu hv hw
  have he : ({w,u,v} : Finset V) = {u,v,w} := by
    ext a
    simp only [mem_insert,mem_singleton]
    tauto
  exact he ▸ h w u v hw hu hv

end

end DLP.PaperC
