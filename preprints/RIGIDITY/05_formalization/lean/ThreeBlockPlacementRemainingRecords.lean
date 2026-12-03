import ThreeBlockPlacementConservation
import ThreeBlockPlacementPairRecords

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I J : Type} [Fintype V] [Fintype J] {cell : V → C}

theorem placement_load_sum_of_ids (demand : J → PlacementDemand cell)
    (ids : List J) (hIds : ids.Nodup) (u : V) (y : C) :
    placementLoadSum (ids.map demand) u y = ∑ i ∈ ids.toFinset, (demand i).directedLoad u y := by
  induction ids with
  | nil => simp [placementLoadSum]
  | cons a ids ih =>
    obtain ⟨ha,hN⟩ := List.nodup_cons.mp hIds
    rw [List.map_cons,placementLoadSum,List.map_cons,List.sum_cons,List.toFinset_cons,sum_insert]
    · exact congrArg ((demand a).directedLoad u y + ·) (ih hN)
    · simpa only [List.mem_toFinset] using ha

/-- Reindex the records after removing the types installed by a phase.
In particular, the new pair ledgers contain only the remaining labels. -/
theorem placement_residual_after_ids (G : Host V I) (F : Set (Multiset I))
    (used : Finset (Sym2 V)) (demand : J → PlacementDemand cell) (ids : List J)
    (hIds : ids.Nodup) (D : Finset (Finset V))
    (hD : IsDecomposition G F (D.biUnion triEdges) D)
    (hFree : Disjoint (D.biUnion triEdges) used)
    (hInitial : ∀ u y, placementDirectedDegree cell (edges G \ used) u y =
      ∑ i, (demand i).directedLoad u y)
    (hLoads : ∀ u y, placementDirectedDegree cell (D.biUnion triEdges) u y =
      placementLoadSum (ids.map demand) u y) :
    ∀ u y, placementDirectedDegree cell (edges G \ (used ∪ D.biUnion triEdges)) u y =
      ∑ i : {i // i ∉ ids}, (demand i.1).directedLoad u y := by
  let A := edges G \ used
  let S := D.biUnion triEdges
  let later (u : V) (y : C) := ∑ i : {i // i ∉ ids}, (demand i.1).directedLoad u y
  have hSub : S ⊆ A := by
    intro e he
    obtain ⟨T,hT,hE⟩ := mem_biUnion.mp he
    exact mem_sdiff.mpr ⟨triEdges_subset_edges (hD.1 T hT) hE,fun h => disjoint_left.mp hFree he h⟩
  have hSplit (u : V) (y : C) :
      placementDirectedDegree cell A u y = placementDirectedDegree cell S u y + later u y := by
    have he := sum_filter_add_sum_filter_not (univ : Finset J) (fun i => i ∈ ids)
      (fun i => (demand i).directedLoad u y)
    have hFiltered : (univ.filter (fun i => i ∈ ids) : Finset J) = ids.toFinset := by
      ext i
      simp
    rw [hFiltered] at he
    calc
      _ = ∑ i, (demand i).directedLoad u y := hInitial u y
      _ = _ := he.symm
      _ = _ := congrArg₂ Nat.add
        ((hLoads u y).trans (placement_load_sum_of_ids demand ids hIds u y)).symm
        (sum_subtype _ (fun i => by simp) (fun i => (demand i).directedLoad u y))
  intro u y
  have hRes : edges G \ (used ∪ D.biUnion triEdges) = A \ S := by
    ext e
    simp only [A,S,mem_sdiff,mem_union,not_or, and_assoc]
  rw [hRes]
  exact (placement_residual_conservation (cell := cell) A S later hSub hSplit).1 u y

/-- A type using only later cells contributes zero at either endpoint
in the current group. This gives the zero rows at the scale handoff. -/
theorem placement_later_load_vanishes (current : Finset C)
    (demand : J → PlacementDemand cell)
    (hLater : ∀ i x, (demand i).Contains x → x ∉ current) (u : V) (x : C)
    (hCurrent : cell u ∈ current ∨ x ∈ current) :
    (∑ i, (demand i).directedLoad u x) = 0 := by
  apply sum_eq_zero
  intro i _
  rcases hCurrent with hu | hx
  · have h := (demand i).degree_eq_zero_outside u (fun h => hLater i _ h hu)
    simp [PlacementDemand.directedLoad,h]
  · exact ite_eq_right (fun h => hLater i _ h.1 hx)

#print axioms placement_load_sum_of_ids
#print axioms placement_residual_after_ids
#print axioms placement_later_load_vanishes

end

end DLP.PaperC
