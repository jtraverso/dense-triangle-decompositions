import ThreeBlockPlacementFixedOrdered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

/-- A one-current type cannot consume an edge of an internal reserve. -/
theorem placement_one_current_within_empty {G : Host V I} {F : Set (Multiset I)}
    (current : Finset C) (P : PlacementDemand cell) (D : Finset (Finset V))
    (hD : P.Realizes G F D) (hy : P.y ∉ current) (hz : P.z ∉ current) :
    placementWithin cell current (D.biUnion triEdges) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e
  refine Sym2.inductionOn e ?_
  intro a b he
  obtain ⟨heD,hInside⟩ := mem_filter.mp he
  obtain ⟨T,hT,hEdge⟩ := mem_biUnion.mp heD
  obtain ⟨ha,hb,hne⟩ := mem_triEdges.mp hEdge
  obtain ⟨u,v,w,rfl,_,hv,hw⟩ := hD.typed T hT
  have hUnique (s : V) (hs : s ∈ ({u,v,w} : Finset V)) (hC : cell s ∈ current) : s = u := by
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · rfl
    · exact False.elim (hy (hv ▸ hC))
    · exact False.elim (hz (hw ▸ hC))
  exact hne ((hUnique a ha (hInside a (Sym2.mem_mk_left _ _))).trans
    (hUnique b hb (hInside b (Sym2.mem_mk_right _ _))).symm)
 
/-- To protect an internal reserve it suffices to protect it against
the current-current edges of a crossing phase. -/
theorem placement_reserve_disjoint_from_phase (current : Finset C)
    (reserve spent : Finset (Sym2 V))
    (hInside : ∀ e ∈ reserve, ∀ u ∈ e, cell u ∈ current)
    (hDisj : Disjoint reserve (placementWithin cell current spent)) :
    Disjoint reserve spent := by
  apply disjoint_left.mpr
  intro e he hSpent
  exact disjoint_left.mp hDisj he (mem_filter.mpr ⟨hSpent,hInside e he⟩)

#print axioms placement_one_current_within_empty
#print axioms placement_reserve_disjoint_from_phase

end

end DLP.PaperC
