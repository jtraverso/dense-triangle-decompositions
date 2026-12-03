import ThreeBlockPlacementOrdered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

/-- Exact, cell-by-cell conservation for disjoint sets of used edges. -/
theorem placement_directed_degree_union {A B : Finset (Sym2 V)}
    (hAB : Disjoint A B) (u : V) (y : C) :
    placementDirectedDegree cell (A ∪ B) u y =
      placementDirectedDegree cell A u y + placementDirectedDegree cell B u y := by
  unfold placementDirectedDegree
  have he : (univ.filter (fun v => cell v = y ∧ s(u,v) ∈ A ∪ B)) =
      (univ.filter (fun v => cell v = y ∧ s(u,v) ∈ A)) ∪
      (univ.filter (fun v => cell v = y ∧ s(u,v) ∈ B)) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_union,and_or_left]
  rw [he]
  apply card_union_of_disjoint
  apply disjoint_left.mpr
  intro v hv hw
  exact disjoint_left.mp hAB (mem_filter.mp hv).2.2 (mem_filter.mp hw).2.2

/-- An ordered phase assembles into one packing with the sum of the
directed records of its jobs. -/
theorem placement_assemble_phase (G : Host V I) (F : Set (Multiset I))
    {types : List (PlacementDemand cell)} {pieces : List (Finset (Finset V))}
    (hPieces : List.Forall₂ (fun P D => P.Realizes G F D) types pieces)
    (hDisj : pieces.Pairwise (fun D E => Disjoint (D.biUnion triEdges) (E.biUnion triEdges))) :
    IsDecomposition G F (placementEdgeUnion pieces)
      (pieces.foldr (fun D S => D ∪ S) ∅) ∧
      ∀ u v, placementDirectedDegree cell (placementEdgeUnion pieces) u v =
        placementLoadSum types u v := by
  induction hPieces with
  | nil => simp [placementEdgeUnion,placementLoadSum,IsDecomposition,placementDirectedDegree]
  | @cons P D types pieces hD hTail ih =>
    obtain ⟨hHead,hPair⟩ := List.pairwise_cons.mp hDisj
    obtain ⟨hTailD,hTailDeg⟩ := ih hPair
    have hSep : Disjoint (D.biUnion triEdges) (placementEdgeUnion pieces) := by
      clear hDisj hPair hTailD hTailDeg hTail hD ih
      induction pieces with
      | nil => simp [placementEdgeUnion]
      | cons X pieces ih =>
        have hX := hHead X List.mem_cons_self
        have hXs := ih (fun Y hY => hHead Y (List.mem_cons_of_mem X hY))
        exact disjoint_union_right.mpr ⟨hX,hXs⟩
    refine ⟨hD.decomposes.union hTailD hSep,?_⟩
    intro u v
    change placementDirectedDegree cell (D.biUnion triEdges ∪ placementEdgeUnion pieces) u v =
      P.directedLoad u v + placementLoadSum types u v
    rw [placement_directed_degree_union hSep,P.directed_load_of_realizes hD,hTailDeg]

/-- If a phase spends precisely the available degree minus the degree
of the unplaced records, those records are also the exact degrees of
the physical residual. In particular, complete exhaustion at a vertex
means no residual edge meets it. -/
theorem placement_residual_conservation (available spent : Finset (Sym2 V))
    (later : V → C → ℕ) (hSub : spent ⊆ available)
    (hLedger : ∀ u y, placementDirectedDegree cell available u y =
      placementDirectedDegree cell spent u y + later u y) :
    (∀ u y, placementDirectedDegree cell (available \ spent) u y = later u y) ∧
      ∀ u, (∀ y, later u y = 0) → ∀ e ∈ available \ spent, u ∉ e := by
  have hRemaining (u : V) (y : C) :
      placementDirectedDegree cell (available \ spent) u y = later u y := by
    have hSplit : spent ∪ (available \ spent) = available := by
      ext e
      simp only [mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (fun he => hSub he) And.left,fun h => by
        by_cases hs : e ∈ spent
        · exact Or.inl hs
        · exact Or.inr ⟨h,hs⟩⟩
    have hDisj : Disjoint spent (available \ spent) :=
      disjoint_left.mpr (fun _ he hr => (mem_sdiff.mp hr).2 he)
    have hAdd := placement_directed_degree_union (cell := cell) hDisj u y
    rw [hSplit,hLedger u y] at hAdd
    exact (Nat.add_left_cancel hAdd).symm
  refine ⟨hRemaining,?_⟩
  intro u hZero e
  refine Sym2.inductionOn e ?_
  intro a b hEdge hU
  rcases Sym2.mem_iff.mp hU with hu | hu <;> subst u
  · have h := hRemaining a (cell b)
    rw [hZero] at h
    have hp : 0 < placementDirectedDegree cell (available \ spent) a (cell b) :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,rfl,hEdge⟩⟩
    exact hp.ne' h
  · have h := hRemaining b (cell a)
    rw [hZero] at h
    have hp : 0 < placementDirectedDegree cell (available \ spent) b (cell a) :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl,by rwa [Sym2.eq_swap]⟩⟩
    exact hp.ne' h

#print axioms placement_assemble_phase
#print axioms placement_residual_conservation

end

end DLP.PaperC
