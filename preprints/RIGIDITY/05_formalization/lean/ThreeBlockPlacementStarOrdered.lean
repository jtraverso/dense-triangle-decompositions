import ThreeBlockPlacementStarType
import ThreeBlockPlacementOrdered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

def PlacementStarLists.edges {P : PlacementDemand cell} (L : PlacementStarLists P) : Finset (Sym2 V) :=
  L.roots.biUnion (fun u => (L.left u ∪ L.right u).image (fun v => s(u,v)))

/-- A star placement uses its listed root edges and chooses only the
edge on the later pair. -/
theorem PlacementStarLists.root_edge_of_triangle {P : PlacementDemand cell}
    (L : PlacementStarLists P) (current : Finset C) (hy : P.y ∉ current) (hz : P.z ∉ current)
    {T : Finset V} (hT : L.TriangleOn L.roots T) {e : Sym2 V}
    (he : e ∈ triEdges T) {u : V} (hu : u ∈ e) (hcu : cell u ∈ current) : e ∈ L.edges := by
  obtain ⟨r,hr,v,hv,w,hw,rfl⟩ := hT
  have hrv := L.leftCell r hr v hv
  have hrw := L.rightCell r hr w hw
  suffices ∀ e' : Sym2 V, e' ∈ triEdges ({r,v,w} : Finset V) → u ∈ e' → e' ∈ L.edges from
    this e he hu
  intro e'
  refine Sym2.inductionOn e' ?_
  intro a b hEdge hU
  obtain ⟨ha,hb,hab⟩ := mem_triEdges.mp hEdge
  have hRoot (z : V) (hz' : z ∈ ({r,v,w} : Finset V)) (hc : cell z ∈ current) : z = r := by
    simp only [mem_insert,mem_singleton] at hz'
    rcases hz' with rfl | rfl | rfl
    · rfl
    · exact False.elim (hy (hrv ▸ hc))
    · exact False.elim (hz (hrw ▸ hc))
  have hArm (z : V) (hz : z ∈ ({r,v,w} : Finset V)) (hne : z ≠ r) :
      s(r,z) ∈ L.edges := by
    apply mem_biUnion.mpr
    refine ⟨r,hr,mem_image.mpr ⟨z,?_,rfl⟩⟩
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with h | rfl | rfl
    · exact False.elim (hne h)
    · exact mem_union_left _ hv
    · exact mem_union_right _ hw
  rcases Sym2.mem_iff.mp hU with h | h
  · have hEq : a = r := hRoot a ha ((congrArg cell h) ▸ hcu)
    simpa only [hEq] using hArm b hb (by simpa only [hEq] using hab.symm)
  · have hEq : b = r := hRoot b hb ((congrArg cell h) ▸ hcu)
    rw [Sym2.eq_swap]
    simpa only [hEq] using hArm a ha (by simpa only [hEq] using hab)

structure PlacementStarJob (cell : V → C) where
  demand : PlacementDemand cell
  lists : PlacementStarLists demand

inductive PlacementStarPlan (current : Finset C) (G : Host V I) (F : Set (Multiset I)) :
    (V → C → ℕ) → List (PlacementStarJob cell) → Prop where
  | nil (state) : PlacementStarPlan current G F state []
  | cons {state} {j : PlacementStarJob cell} {tail}
      (allowed : j.demand.Allows G F)
      (rootInside : j.demand.x ∈ current) (leftOutside : j.demand.y ∉ current)
      (rightOutside : j.demand.z ∉ current) (d : ℕ)
      (size : ∀ u ∈ j.lists.roots, 2*d ≤ j.demand.first u)
      (left : ∀ v, cell v = j.demand.y → state v j.demand.z+j.demand.second v ≤ d)
      (right : ∀ w, cell w = j.demand.z → state w j.demand.y+j.demand.third w ≤ d)
      (rest : PlacementStarPlan current G F (fun u v => state u v+j.demand.directedLoad u v) tail) :
        PlacementStarPlan current G F state (j :: tail)

theorem PlacementStarPlan.root_of_fixed {current : Finset C} {G : Host V I} {F : Set (Multiset I)}
    {state : V → C → ℕ} {jobs : List (PlacementStarJob cell)}
    (plan : PlacementStarPlan current G F state jobs) :
    ∀ t ∈ jobs, ∀ e ∈ t.lists.edges, ∃ r ∈ e, cell r ∈ current := by
  induction plan with
  | nil => simp
  | @cons state j tail hAllow hx hy hz d hSize hY hZ rest ih =>
    intro t ht e he
    rcases List.mem_cons.mp ht with rfl | ht
    · obtain ⟨r,hr,hArm⟩ := mem_biUnion.mp he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hArm
      exact ⟨r,Sym2.mem_mk_left _ _,(t.lists.rootCell r hr).symm ▸ hx⟩
    · exact ih t ht e he

/-- Realize all high one-current types in the given order. A root
edge assigned to a later job remains available because only the
listed root edges of a job are used when that job is placed. -/
theorem placement_pack_star_order (current : Finset C) (G : Host V I) (F : Set (Multiset I))
    {state : V → C → ℕ} {jobs : List (PlacementStarJob cell)}
    (plan : PlacementStarPlan current G F state jobs)
    (used : Finset (Sym2 V)) (hState : ∀ u v, placementDirectedDegree cell used u v ≤ state u v)
    (hPairs : jobs.Pairwise (fun a b => Disjoint a.lists.edges b.lists.edges))
    (hFree : ∀ j ∈ jobs, Disjoint j.lists.edges used) :
    ∃ pieces : List (Finset (Finset V)),
      List.Forall₂ (fun j D => j.demand.Realizes G F D ∧ ∀ T ∈ D, j.lists.TriangleOn j.lists.roots T)
        jobs pieces ∧
      pieces.Pairwise (fun D E => Disjoint (D.biUnion triEdges) (E.biUnion triEdges)) ∧
      (∀ D ∈ pieces, Disjoint (D.biUnion triEdges) used) ∧
      ∀ u v, placementDirectedDegree cell (used ∪ placementEdgeUnion pieces) u v ≤
        state u v + placementLoadSum (jobs.map PlacementStarJob.demand) u v := by
  induction plan generalizing used with
  | nil => exact ⟨[],.nil,.nil,by simp,by simpa [placementEdgeUnion,placementLoadSum] using hState⟩
  | @cons state j tail hAllow hx hy hz d hSize hY hZ rest ih =>
    have hArm (r : V) (hr : r ∈ j.lists.roots) (v : V) (hv : v ∈ j.lists.left r ∪ j.lists.right r) :
        s(r,v) ∉ used :=
      disjoint_left.mp (hFree j List.mem_cons_self)
        (mem_biUnion.mpr ⟨r,hr,mem_image_of_mem _ hv⟩)
    obtain ⟨D,hD,hAvoid,hTyped⟩ := placement_realize_star_type G F j.demand hAllow used j.lists d
      (fun r hr v hv => hArm r hr v (mem_union_left _ hv))
      (fun r hr w hw => hArm r hr w (mem_union_right _ hw)) hSize
      (fun v hv => (Nat.add_le_add_right (hState v j.demand.z) _).trans (hY v hv))
      (fun w hw => (Nat.add_le_add_right (hState w j.demand.y) _).trans (hZ w hw))
    have hNext (u : V) (v : C) :
        placementDirectedDegree cell (used ∪ D.biUnion triEdges) u v ≤ state u v+j.demand.directedLoad u v := by
      refine (placement_directed_degree_union_le cell used _ u v).trans ?_
      rw [j.demand.directed_load_of_realizes hD]
      exact Nat.add_le_add_right (hState u v) _
    obtain ⟨hCut,hTail⟩ := List.pairwise_cons.mp hPairs
    have hLater : ∀ t ∈ tail, Disjoint t.lists.edges (used ∪ D.biUnion triEdges) := by
      intro t ht
      apply disjoint_left.mpr
      intro e he hOld
      rcases mem_union.mp hOld with hOld | hNew
      · exact disjoint_left.mp (hFree t (List.mem_cons_of_mem _ ht)) he hOld
      · obtain ⟨r,hr,hCell⟩ := rest.root_of_fixed t ht e he
        obtain ⟨T,hT,hEdge⟩ := mem_biUnion.mp hNew
        exact disjoint_left.mp (hCut t ht)
          (j.lists.root_edge_of_triangle current hy hz (hTyped T hT) hEdge hr hCell) he
    obtain ⟨pieces,hMade,hSep,hFree',hAll⟩ := ih (used ∪ D.biUnion triEdges) hNext hTail hLater
    refine ⟨D::pieces,.cons ⟨hD,hTyped⟩ hMade,List.pairwise_cons.mpr ⟨?_,hSep⟩,?_,?_⟩
    · intro T hT
      exact ((hFree' T hT).mono_right (subset_union_right (s₁ := used))).symm
    · intro T hT
      rcases List.mem_cons.mp hT with rfl | hT
      · exact hAvoid
      · exact (hFree' T hT).mono_right (subset_union_left (s₂ := D.biUnion triEdges))
    · intro u v
      simpa only [placementEdgeUnion,List.foldr_cons,← union_assoc,placementLoadSum,
        List.map_cons,List.sum_cons,Nat.add_assoc] using hAll u v

#print axioms placement_pack_star_order

end

end DLP.PaperC
