import ThreeBlockPlacementDemand

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

/-- Bounds used by a table switch on one type. The old degree is
directed, and includes every edge currently excluded from placement. -/
structure PlacementCaps {V C : Type*} [Fintype V] {cell : V → C} (P : PlacementDemand cell) where
  degree : C → ℕ
  holes : C → C → ℕ
  first : ∀ u, P.first u ≤ degree P.x
  second : ∀ u, P.second u ≤ degree P.y
  third : ∀ u, P.third u ≤ degree P.z

namespace PlacementCaps

variable {V C I : Type*} [Fintype V] {cell : V → C} {P : PlacementDemand cell}
variable (cap : PlacementCaps P)

def swapCost (a b c : C) : ℕ :=
  cap.degree a +
    cap.degree a*(cap.holes b a+cap.degree b) + cap.degree b*(cap.holes a b+cap.degree a) +
    cap.degree a*(cap.holes c a+cap.degree c) + cap.degree c*(cap.holes a c+cap.degree a)

def Bounds (state : V → C → ℕ) : Prop :=
  ∀ u v, P.Contains (cell u) → P.Contains v → cell u ≠ v → state u v ≤ cap.holes (cell u) v

theorem outgoing_bound
    (used : Finset (Sym2 V)) (state : V → C → ℕ)
    (hState : ∀ u v, placementDirectedDegree cell used u v ≤ state u v)
    (hCap : cap.Bounds state) {x y : C} (hx : P.Contains x) (hy : P.Contains y) (hxy : x ≠ y)
    (u : V) :
    (placementPartners (placementCellPairs cell used x y) Prod.snd Prod.fst u).card ≤ cap.holes x y := by
  by_cases h : cell u = x
  · rw [← h,placement_cell_partners_degree]
    exact (hState u y).trans (hCap u y (h.symm ▸ hx) hy (h.symm ▸ hxy))
  · have he : placementPartners (placementCellPairs cell used x y) Prod.snd Prod.fst u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      unfold placementPartners at hv
      obtain ⟨a,ha,_⟩ := mem_image.mp hv
      obtain ⟨hp,hu⟩ := mem_filter.mp ha
      obtain ⟨_,hx',_⟩ := mem_filter.mp hp
      exact h ((congrArg cell hu).symm.trans hx')
    simp [he]

theorem incoming_bound
    (used : Finset (Sym2 V)) (state : V → C → ℕ)
    (hState : ∀ u v, placementDirectedDegree cell used u v ≤ state u v)
    (hCap : cap.Bounds state) {x y : C} (hx : P.Contains x) (hy : P.Contains y) (hxy : x ≠ y)
    (u : V) :
    (placementPartners (placementCellPairs cell used x y) Prod.fst Prod.snd u).card ≤ cap.holes y x := by
  by_cases h : cell u = y
  · rw [← h,placement_cell_partners_degree_reverse]
    exact (hState u x).trans (hCap u x (h.symm ▸ hy) hx (h.symm ▸ hxy.symm))
  · have he : placementPartners (placementCellPairs cell used x y) Prod.fst Prod.snd u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      unfold placementPartners at hv
      obtain ⟨a,ha,_⟩ := mem_image.mp hv
      obtain ⟨hp,hu⟩ := mem_filter.mp ha
      obtain ⟨_,_,hy'⟩ := mem_filter.mp hp
      exact h ((congrArg cell hu).symm.trans hy')
    simp [he]

/-- Apply the full table switch with the exact directed prefix budget. -/
theorem place (H : Host V I) (F : Set (Multiset I)) (hAllowed : P.Allows H F)
    (used : Finset (Sym2 V)) (state : V → C → ℕ)
    (hState : ∀ u v, placementDirectedDegree cell used u v ≤ state u v)
    (hCap : cap.Bounds state)
    (hA : cap.swapCost P.x P.y P.z < P.count)
    (hB : cap.swapCost P.y P.x P.z < P.count) :
    ∃ D, P.Realizes H F D ∧ Disjoint (D.biUnion triEdges) used := by
  have hx : P.Contains P.x := Or.inl rfl
  have hy : P.Contains P.y := Or.inr (Or.inl rfl)
  have hz : P.Contains P.z := Or.inr (Or.inr rfl)
  obtain ⟨D,hD,hFree,hCard,hdA,hdB,hdC,hShape⟩ := placement_realize_type_typed
    H F cell P.x P.y P.z P.xy P.xz P.yz hAllowed used P.count P.first P.second P.third
    P.firstTotal P.secondTotal P.thirdTotal P.firstSupport P.secondSupport P.thirdSupport
    (cap.degree P.x) (cap.degree P.y) (cap.degree P.z)
    (cap.holes P.x P.y) (cap.holes P.y P.x) (cap.holes P.x P.z) (cap.holes P.z P.x)
    (cap.holes P.y P.z) (cap.holes P.z P.y)
    cap.first cap.second cap.third
    (cap.incoming_bound used state hState hCap hx hy P.xy)
    (cap.outgoing_bound used state hState hCap hx hy P.xy)
    (cap.incoming_bound used state hState hCap hx hz P.xz)
    (cap.outgoing_bound used state hState hCap hx hz P.xz)
    (cap.incoming_bound used state hState hCap hy hz P.yz)
    (cap.outgoing_bound used state hState hCap hy hz P.yz) hA hB
  exact ⟨D,⟨hD,hCard,hdA,hdB,hdC,hShape⟩,hFree⟩

end PlacementCaps

noncomputable def placementEdgeUnion {V : Type*} (pieces : List (Finset (Finset V))) : Finset (Sym2 V) :=
  pieces.foldr (fun D B => D.biUnion triEdges ∪ B) ∅

noncomputable def placementLoadSum {V C : Type*} [Fintype V] {cell : V → C}
    (types : List (PlacementDemand cell)) (u : V) (v : C) : ℕ :=
  (types.map (fun T => T.directedLoad u v)).sum

/-- The numerical conditions for the ordered table phase depend only
on the records of its prefix. -/
inductive PlacementPlan {V C I : Type*} [Fintype V] {cell : V → C}
    (H : Host V I) (F : Set (Multiset I)) :
    (V → C → ℕ) → List (PlacementDemand cell) → Prop where
  | nil (state) : PlacementPlan H F state []
  | cons {state} {P : PlacementDemand cell} {tail}
      (allowed : P.Allows H F) (cap : PlacementCaps P)
      (bounded : cap.Bounds state)
      (first : cap.swapCost P.x P.y P.z < P.count)
      (second : cap.swapCost P.y P.x P.z < P.count)
      (rest : PlacementPlan H F (fun u v => state u v + P.directedLoad u v) tail) :
      PlacementPlan H F state (P :: tail)

/-- The new pieces avoid the old packing and one another, realize the
records in order, and obey the directed-degree budget of the whole
prefix. Every placement uses exactly the current occupied edges. -/
theorem placement_pack_ordered {V C I : Type*} [Fintype V] {cell : V → C}
    (H : Host V I) (F : Set (Multiset I))
    {state : V → C → ℕ} {types : List (PlacementDemand cell)}
    (plan : PlacementPlan H F state types)
    (used : Finset (Sym2 V))
    (hState : ∀ u v, placementDirectedDegree cell used u v ≤ state u v) :
    ∃ pieces : List (Finset (Finset V)),
      List.Forall₂ (fun P D => P.Realizes H F D) types pieces ∧
      pieces.Pairwise (fun D E => Disjoint (D.biUnion triEdges) (E.biUnion triEdges)) ∧
      (∀ D ∈ pieces, Disjoint (D.biUnion triEdges) used) ∧
      (∀ u v, placementDirectedDegree cell (used ∪ placementEdgeUnion pieces) u v ≤
        state u v + placementLoadSum types u v) := by
  induction plan generalizing used with
  | nil state =>
      exact ⟨[],.nil,.nil,by simp,by simpa [placementEdgeUnion,placementLoadSum] using hState⟩
  | @cons state P tail hAllow cap hCap hA hB rest ih =>
      obtain ⟨D,hD,hFree⟩ := cap.place H F hAllow used state hState hCap hA hB
      have hNext (u : V) (v : C) :
          placementDirectedDegree cell (used ∪ D.biUnion triEdges) u v ≤ state u v + P.directedLoad u v := by
        refine (placement_directed_degree_union_le cell used _ u v).trans ?_
        rw [P.directed_load_of_realizes hD]
        exact Nat.add_le_add_right (hState u v) _
      obtain ⟨pieces,hList,hPair,hAvoid,hBound⟩ := ih (used ∪ D.biUnion triEdges) hNext
      refine ⟨D::pieces,.cons hD hList,List.pairwise_cons.mpr ⟨?_,hPair⟩,?_,?_⟩
      · intro T hT
        exact ((hAvoid T hT).mono_right (subset_union_right (s₁ := used))).symm
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT
        · exact hFree
        · exact (hAvoid T hT).mono_right (subset_union_left (s₂ := D.biUnion triEdges))
      · intro u v
        simpa only [placementEdgeUnion,List.foldr_cons,← union_assoc,placementLoadSum,
          List.map_cons,List.sum_cons,Nat.add_assoc] using hBound u v

#print axioms PlacementCaps.place
#print axioms placement_pack_ordered

end DLP.PaperC
