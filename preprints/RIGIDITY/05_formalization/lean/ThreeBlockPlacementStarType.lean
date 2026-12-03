import ThreeBlockPlacementStarPhysical

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

/-- After labeling the two pairs through the current cell, the
records for a high one-current type are two lists per root. -/
structure PlacementStarLists (P : PlacementDemand cell) where
  roots : Finset V
  left : V → Finset V
  right : V → Finset V
  rootCell : ∀ u ∈ roots, cell u = P.x
  leftCell : ∀ u ∈ roots, ∀ v ∈ left u, cell v = P.y
  rightCell : ∀ u ∈ roots, ∀ w ∈ right u, cell w = P.z
  leftSize : ∀ u ∈ roots, (left u).card = P.first u
  rightSize : ∀ u ∈ roots, (right u).card = P.first u
  outside : ∀ u ∉ roots, P.first u = 0
  leftDegree : ∀ v, (∑ u ∈ roots, if v ∈ left u then 1 else 0) = P.second v
  rightDegree : ∀ v, (∑ u ∈ roots, if v ∈ right u then 1 else 0) = P.third v

namespace PlacementStarLists

variable {P : PlacementDemand cell} (L : PlacementStarLists P)

def TriangleOn (S : Finset V) (T : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ L.left u, ∃ w ∈ L.right u, T = {u,v,w}

theorem type_of_triangleOn {S T : Finset V} (hS : S ⊆ L.roots) (hT : L.TriangleOn S T) :
    P.HasType T := by
  obtain ⟨u,hu,v,hv,w,hw,he⟩ := hT
  exact ⟨u,v,w,he,L.rootCell u (hS hu),L.leftCell u (hS hu) v hv,L.rightCell u (hS hu) w hw⟩

theorem root_of_triangleOn {S T : Finset V} (hS : S ⊆ L.roots)
    (hT : L.TriangleOn S T) {u : V} (hu : u ∈ T) (hx : cell u = P.x) : u ∈ S := by
  obtain ⟨r,hr,v,hv,w,hw,rfl⟩ := hT
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact hr
  · exact False.elim (P.xy (hx.symm.trans (L.leftCell r (hS hr) _ hv)))
  · exact False.elim (P.xz (hx.symm.trans (L.rightCell r (hS hr) _ hw)))

end PlacementStarLists

/-- A type with one current cell is realized by Hall at each root.
The degree cap is checked against the records of the whole type,
so every partial placement is covered by that same cap. -/
theorem placement_realize_star_type (G : Host V I) (F : Set (Multiset I))
    (P : PlacementDemand cell) (hAllowed : P.Allows G F) (used : Finset (Sym2 V))
    (L : PlacementStarLists P) (d : ℕ)
    (hRootLeft : ∀ u ∈ L.roots, ∀ v ∈ L.left u, s(u,v) ∉ used)
    (hRootRight : ∀ u ∈ L.roots, ∀ w ∈ L.right u, s(u,w) ∉ used)
    (hSize : ∀ u ∈ L.roots, 2*d ≤ P.first u)
    (hLeft : ∀ v, cell v = P.y → placementDirectedDegree cell used v P.z + P.second v ≤ d)
    (hRight : ∀ w, cell w = P.z → placementDirectedDegree cell used w P.y + P.third w ≤ d) :
    ∃ D, P.Realizes G F D ∧ Disjoint (D.biUnion triEdges) used ∧
      (∀ T ∈ D, L.TriangleOn L.roots T) := by
  have main (S : Finset V) (hS : S ⊆ L.roots) :
      ∃ D : Finset (Finset V),
        IsDecomposition G F (D.biUnion triEdges) D ∧ Disjoint (D.biUnion triEdges) used ∧
        (∀ T ∈ D, L.TriangleOn S T) ∧ D.card = ∑ u ∈ S, P.first u ∧
        (∀ v, cell v = P.x → (D.filter (fun T => v ∈ T)).card = if v ∈ S then P.first v else 0) ∧
        (∀ v, cell v = P.y → (D.filter (fun T => v ∈ T)).card = ∑ u ∈ S, if v ∈ L.left u then 1 else 0) ∧
        (∀ v, cell v = P.z → (D.filter (fun T => v ∈ T)).card = ∑ u ∈ S, if v ∈ L.right u then 1 else 0) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨∅,by simp [IsDecomposition]⟩
    | @insert u S hu ih =>
        have huR := hS (mem_insert_self _ _)
        have hsR : S ⊆ L.roots := fun r hr => hS (mem_insert_of_mem hr)
        have huCell := L.rootCell u huR
        obtain ⟨old,ho,hAvoid,hTyped,hN,hRoot,hY,hZ⟩ := ih hsR
        let B := used ∪ old.biUnion triEdges
        have hFree (v : V) (hv : s(u,v) ∉ used) : s(u,v) ∉ B := by
          intro he
          rcases mem_union.mp he with he | he
          · exact hv he
          · obtain ⟨T,hT,hEdge⟩ := mem_biUnion.mp he
            exact hu (L.root_of_triangleOn hsR (hTyped T hT) (mem_triEdges.mp hEdge).1 huCell)
        have hCount (v : V) (c : C) (hne : cell v ≠ c) (ht : P.Contains c) :
            placementDirectedDegree cell (old.biUnion triEdges) v c = (old.filter (fun T => v ∈ T)).card := by
          rw [placement_directed_degree_of_packing G F cell old ho v c hne
            (fun T hT => P.hasType_injOn (L.type_of_triangleOn hsR (hTyped T hT)))]
          congr 1
          ext T
          by_cases hT : T ∈ old
          · simp [hT,(P.hasType_meets (L.type_of_triangleOn hsR (hTyped T hT)) c).mpr ht]
          · simp [hT]
        have hBadY (v : V) (hv : v ∈ L.left u) : placementDirectedDegree cell B v P.z ≤ d := by
          have hvCell := L.leftCell u huR v hv
          refine (placement_directed_degree_union_le cell used _ v _).trans ?_
          rw [hCount v P.z (hvCell ▸ P.yz) (Or.inr (Or.inr rfl)),hY v hvCell]
          exact (Nat.add_le_add_left ((sum_le_sum_of_subset hsR).trans_eq (L.leftDegree v)) _).trans (hLeft v hvCell)
        have hBadZ (w : V) (hw : w ∈ L.right u) : placementDirectedDegree cell B w P.y ≤ d := by
          have hwCell := L.rightCell u huR w hw
          refine (placement_directed_degree_union_le cell used _ w _).trans ?_
          rw [hCount w P.y (hwCell ▸ P.yz.symm) (Or.inr (Or.inl rfl)),hZ w hwCell]
          exact (Nat.add_le_add_left ((sum_le_sum_of_subset hsR).trans_eq (L.rightDegree w)) _).trans (hRight w hwCell)
        obtain ⟨new,hn,hNew⟩ := placement_realize_one_star G F P hAllowed B u huCell
          (L.left u) (L.right u) (L.leftCell u huR) (L.rightCell u huR)
          (fun v hv => hFree v (hRootLeft u huR v hv)) (fun w hw => hFree w (hRootRight u huR w hw))
          ((L.leftSize u huR).trans (L.rightSize u huR).symm) d
          (by rw [L.leftSize u huR]; exact hSize u huR) hBadY hBadZ
        have hSep : Disjoint (new.biUnion triEdges) (old.biUnion triEdges) :=
          hNew.mono_right (subset_union_right (s₁ := used))
        have hOldAvoid : Disjoint (new.biUnion triEdges) used :=
          hNew.mono_right (subset_union_left (s₂ := old.biUnion triEdges))
        have hFaces : Disjoint new old := by
          apply disjoint_left.mpr
          intro T hT hOld
          obtain ⟨v,hv,w,hw,rfl⟩ := hn.typed T hT
          exact hu (L.root_of_triangleOn hsR (hTyped _ hOld) (by simp) huCell)
        have hJoin (v : V) :
            ((new ∪ old).filter (fun T => v ∈ T)).card =
              (new.filter (fun T => v ∈ T)).card + (old.filter (fun T => v ∈ T)).card := by
          rw [filter_union,card_union_of_disjoint (hFaces.mono (filter_subset _ _) (filter_subset _ _))]
        refine ⟨new ∪ old,?_,?_,?_,?_,?_,?_,?_⟩
        · rw [union_biUnion]
          exact hn.decomposes.union ho hSep
        · rw [union_biUnion]
          exact disjoint_union_left.mpr ⟨hOldAvoid,hAvoid⟩
        · intro T hT
          rcases mem_union.mp hT with ht | ht
          · obtain ⟨v,hv,w,hw,he⟩ := hn.typed T ht
            exact ⟨u,mem_insert_self _ _,v,hv,w,hw,he⟩
          · obtain ⟨r,hr,v,hv,w,hw,he⟩ := hTyped T ht
            exact ⟨r,mem_insert_of_mem hr,v,hv,w,hw,he⟩
        · rw [card_union_of_disjoint hFaces,hn.count,L.leftSize u huR,hN,sum_insert hu]
        · intro v hv
          rw [hJoin v,hRoot v hv]
          by_cases he : v = u
          · subst v
            have hAll : new.filter (fun T => u ∈ T) = new := by
              apply filter_true_of_mem
              intro T hT
              obtain ⟨v,_,w,_,rfl⟩ := hn.typed T hT
              simp
            rw [hAll,hn.count,L.leftSize u huR]
            simp [hu]
          · have hNone : new.filter (fun T => v ∈ T) = ∅ := by
              apply eq_empty_iff_forall_notMem.mpr
              intro T hT
              obtain ⟨hm,hvT⟩ := mem_filter.mp hT
              have hOn : L.TriangleOn ({u} : Finset V) T := by
                obtain ⟨a,ha,b,hb,ht⟩ := hn.typed T hm
                exact ⟨u,by simp,a,ha,b,hb,ht⟩
              have hv' := L.root_of_triangleOn (singleton_subset_iff.mpr huR) hOn hvT hv
              exact he (mem_singleton.mp hv')
            simp [hNone,he]
        · intro v hv
          rw [hJoin v,hn.leftCount v hv,hY v hv,sum_insert hu]
        · intro v hv
          rw [hJoin v,hn.rightCount v hv,hZ v hv,sum_insert hu]
  obtain ⟨D,hD,hFree,hTyped,hN,hX,hY,hZ⟩ := main L.roots (Subset.rfl)
  have hTotal : ∑ u ∈ L.roots, P.first u = P.count := by
    rw [← P.firstTotal]
    exact sum_subset (subset_univ _) (fun u _ hu => L.outside u hu)
  refine ⟨D,⟨hD,hN.trans hTotal,?_,?_,?_,fun T hT => L.type_of_triangleOn Subset.rfl (hTyped T hT)⟩,
    hFree,hTyped⟩
  · intro v hv
    rw [hX v hv]
    by_cases h : v ∈ L.roots <;> simp [h,L.outside]
  · intro v hv
    exact (hY v hv).trans (L.leftDegree v)
  · intro v hv
    exact (hZ v hv).trans (L.rightDegree v)

#print axioms placement_realize_star_type

end

end DLP.PaperC
