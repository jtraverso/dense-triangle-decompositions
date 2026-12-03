import ThreeBlockPlacementFixedPhysical

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

def placementWithin (cell : V → C) (current : Finset C) (B : Finset (Sym2 V)) : Finset (Sym2 V) :=
  B.filter (fun e => ∀ v ∈ e, cell v ∈ current)

/-- The only current-current edges consumed by a high two-current
type are its assigned edges, read as unordered physical edges. -/
theorem placement_fixed_within {H : Host V I} {F : Set (Multiset I)}
    (current : Finset C) (P : PlacementDemand cell) (rows : Finset (V × V))
    {D : Finset (Finset V)} (hD : P.Realizes H F D)
    (hx : P.x ∉ current) (hy : P.y ∈ current) (hz : P.z ∈ current)
    (hRows : placementCellPairs cell (D.biUnion triEdges) P.y P.z = rows) :
    placementWithin cell current (D.biUnion triEdges) = rows.image (fun r => s(r.1,r.2)) := by
  ext e
  refine Sym2.inductionOn e ?_
  intro u v
  constructor
  · intro h
    obtain ⟨he,hIn⟩ := mem_filter.mp h
    have hu := hIn u (Sym2.mem_mk_left u v)
    have hv := hIn v (Sym2.mem_mk_right u v)
    obtain ⟨T,hT,hEdge⟩ := mem_biUnion.mp he
    obtain ⟨hU,hV,hNe⟩ := mem_triEdges.mp hEdge
    obtain ⟨a,b,c,rfl,ha,hb,hc⟩ := hD.typed T hT
    have hab' (u v : V) (h : s(u,v) ∈ D.biUnion triEdges) (hu : cell u = P.y) (hv : cell v = P.z) :
        (u,v) ∈ rows := by
      rw [← hRows]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hu,hv⟩
    have hid (w : V) (hw : w ∈ ({a,b,c} : Finset V)) (hwC : cell w ∈ current) : w = b ∨ w = c := by
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact False.elim (hx (ha ▸ hwC))
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hid u hU hu with rfl | rfl <;> rcases hid v hV hv with rfl | rfl
    · exact False.elim (hNe rfl)
    · exact mem_image.mpr ⟨(u,v),hab' u v he hb hc,rfl⟩
    · exact mem_image.mpr ⟨(v,u),hab' v u (by rwa [Sym2.eq_swap]) hb hc,Sym2.eq_swap⟩
    · exact False.elim (hNe rfl)
  · intro h
    obtain ⟨⟨a,b⟩,hR,he⟩ := mem_image.mp h
    have hR' := hR
    rw [← hRows] at hR'
    obtain ⟨hUsed,ha,hb⟩ := mem_filter.mp hR'
    refine mem_filter.mpr ⟨he ▸ (mem_filter.mp hUsed).2,?_⟩
    intro v' hv
    rw [← he] at hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ha.symm ▸ hy
    · exact hb.symm ▸ hz

abbrev PlacementAssignedJob (cell : V → C) := PlacementDemand cell × Finset (V × V)

def placementAssignedEdges (j : PlacementAssignedJob cell) : Finset (Sym2 V) :=
  j.2.image (fun r => s(r.1,r.2))

/-- The numerical plan for the high two-current types. Only the
first column has to satisfy the swap threshold. -/
inductive PlacementAssignedPlan (current : Finset C) (G : Host V I) (F : Set (Multiset I)) :
    (V → C → ℕ) → List (PlacementAssignedJob cell) → Prop where
  | nil (state) : PlacementAssignedPlan current G F state []
  | cons {state} {j : PlacementAssignedJob cell} {tail}
      (allowed : j.1.Allows G F) (rows : PlacementFixedRows j.1 ∅ j.2)
      (firstOutside : j.1.x ∉ current) (secondInside : j.1.y ∈ current) (thirdInside : j.1.z ∈ current)
      (cap : PlacementCaps j.1) (bounded : cap.Bounds state)
      (first : cap.swapCost j.1.x j.1.y j.1.z < j.1.count)
      (rest : PlacementAssignedPlan current G F (fun u v => state u v + j.1.directedLoad u v) tail) :
      PlacementAssignedPlan current G F state (j :: tail)

theorem PlacementAssignedPlan.inside {current : Finset C} {G : Host V I} {F : Set (Multiset I)}
    {state : V → C → ℕ} {jobs : List (PlacementAssignedJob cell)}
    (plan : PlacementAssignedPlan current G F state jobs) :
    ∀ j ∈ jobs, ∀ e ∈ placementAssignedEdges j, ∀ u ∈ e, cell u ∈ current := by
  induction plan with
  | nil => simp
  | @cons state j tail hAllowed hRows hx hy hz cap hBound hSize rest ih =>
    intro t ht e he u hu
    rcases List.mem_cons.mp ht with rfl | ht
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp he
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · rwa [hRows.firstCell r hr]
      · rwa [hRows.secondCell r hr]
    · exact ih t ht e he u hu

/-- Fixed assignments remain available at their turn. A placement
can consume no unassigned current-current edge, so the suffix of
the original assignment is preserved by the induction. -/
theorem placement_pack_assigned_order (current : Finset C) (G : Host V I) (F : Set (Multiset I))
    {state : V → C → ℕ} {jobs : List (PlacementAssignedJob cell)}
    (plan : PlacementAssignedPlan current G F state jobs)
    (used : Finset (Sym2 V)) (hState : ∀ u v, placementDirectedDegree cell used u v ≤ state u v)
    (hPairs : jobs.Pairwise (fun a b => Disjoint (placementAssignedEdges a) (placementAssignedEdges b)))
    (hFree : ∀ j ∈ jobs, Disjoint (placementAssignedEdges j) used) :
    ∃ pieces : List (Finset (Finset V)),
      List.Forall₂ (fun j D => j.1.Realizes G F D ∧
        placementWithin cell current (D.biUnion triEdges) = placementAssignedEdges j) jobs pieces ∧
      pieces.Pairwise (fun D E => Disjoint (D.biUnion triEdges) (E.biUnion triEdges)) ∧
      (∀ D ∈ pieces, Disjoint (D.biUnion triEdges) used) ∧
      ∀ u v, placementDirectedDegree cell (used ∪ placementEdgeUnion pieces) u v ≤
        state u v + placementLoadSum (jobs.map Prod.fst) u v := by
  induction plan generalizing used with
  | nil =>
      exact ⟨[],.nil,.nil,by simp,by simpa [placementEdgeUnion,placementLoadSum] using hState⟩
  | @cons state j tail hAllowed hRows hx hy hz cap hBound hSize rest ih =>
      have hFreeRows : PlacementFixedRows j.1 used j.2 := by
        refine ⟨hRows.firstCell,hRows.secondCell,?_,hRows.count,hRows.left,hRows.right⟩
        intro r hr
        exact disjoint_left.mp (hFree j List.mem_cons_self) (mem_image_of_mem _ hr)
      obtain ⟨D,hD,hNew,hPair⟩ := placement_realize_fixed_pair G F j.1 hAllowed used j.2 hFreeRows cap
        state hState hBound hSize
      have hWithin : placementWithin cell current (D.biUnion triEdges) = placementAssignedEdges j :=
        placement_fixed_within current j.1 j.2 hD hx hy hz hPair
      have hNext (u : V) (v : C) :
          placementDirectedDegree cell (used ∪ D.biUnion triEdges) u v ≤ state u v+j.1.directedLoad u v := by
        refine (placement_directed_degree_union_le cell used _ u v).trans ?_
        rw [j.1.directed_load_of_realizes hD]
        exact Nat.add_le_add_right (hState u v) _
      obtain ⟨hCut,hTail⟩ := List.pairwise_cons.mp hPairs
      have hLater : ∀ t ∈ tail, Disjoint (placementAssignedEdges t) (used ∪ D.biUnion triEdges) := by
        intro t ht
        apply disjoint_left.mpr
        intro e he he'
        rcases mem_union.mp he' with hOld | hNew'
        · exact disjoint_left.mp (hFree t (List.mem_cons_of_mem _ ht)) he hOld
        · have hAll : ∀ x ∈ e, cell x ∈ current := rest.inside t ht e he
          have ht' : e ∈ placementAssignedEdges j := hWithin ▸ mem_filter.mpr ⟨hNew',hAll⟩
          exact disjoint_left.mp (hCut t ht) ht' he
      obtain ⟨pieces,hMade,hSep,hAvoid,hAll⟩ := ih (used ∪ D.biUnion triEdges) hNext hTail hLater
      refine ⟨D::pieces,.cons ⟨hD,hWithin⟩ hMade,List.pairwise_cons.mpr ⟨?_,hSep⟩,?_,?_⟩
      · intro T hT
        exact ((hAvoid T hT).mono_right (subset_union_right (s₁ := used))).symm
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT
        · exact hNew
        · exact (hAvoid T hT).mono_right (subset_union_left (s₂ := D.biUnion triEdges))
      · intro u v
        simpa only [placementEdgeUnion,List.foldr_cons,← union_assoc,placementLoadSum,
          List.map_cons,List.sum_cons,Nat.add_assoc] using hAll u v

#print axioms placement_fixed_within
#print axioms placement_pack_assigned_order

end

end DLP.PaperC
