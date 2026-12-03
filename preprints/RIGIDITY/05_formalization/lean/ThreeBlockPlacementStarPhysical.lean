import ThreeBlockPlacementDemand
import ThreeBlockStarMatching

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

/-- One star is rooted at a prescribed vertex and uses each neighbor
of each prescribed list exactly once. -/
structure PlacementStarPiece (P : PlacementDemand cell) (H : Host V I) (F : Set (Multiset I))
    (u : V) (left right : Finset V) (D : Finset (Finset V)) : Prop where
  decomposes : IsDecomposition H F (D.biUnion triEdges) D
  count : D.card = left.card
  typed : ∀ T ∈ D, ∃ v ∈ left, ∃ w ∈ right, T = {u,v,w}
  leftCount : ∀ v, cell v = P.y → (D.filter (fun T => v ∈ T)).card = if v ∈ left then 1 else 0
  rightCount : ∀ w, cell w = P.z → (D.filter (fun T => w ∈ T)).card = if w ∈ right then 1 else 0

private theorem placement_list_forbidden_le (A : Finset V) (u : V) (y : C)
    (used : Finset (Sym2 V)) (hCell : ∀ v ∈ A, cell v = y) :
    ((univ : Finset (↥A)).filter (fun v => s(u,v.1) ∈ used)).card ≤
      placementDirectedDegree cell used u y := by
  unfold placementDirectedDegree
  let S := (univ : Finset (↥A)).filter (fun v => s(u,v.1) ∈ used)
  have hSub : S.image Subtype.val ⊆ (univ.filter (fun v => cell v = y ∧ s(u,v) ∈ used)) := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,hCell r.1 r.2,(mem_filter.mp hr).2⟩
  exact (card_image_of_injective S Subtype.val_injective).symm.trans_le (card_le_card hSub)

private theorem placement_star_project_count (A : Finset V) (v : V) :
    ((univ : Finset (↥A)).filter (fun a => a.1 = v)).card = if v ∈ A then 1 else 0 := by
  by_cases hv : v ∈ A
  · have he : (univ : Finset (↥A)).filter (fun a => a.1 = v) = {⟨v,hv⟩} := by
      ext a
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => Subtype.ext h.2,fun h => ⟨mem_univ _,congrArg Subtype.val h⟩⟩
    rw [he,card_singleton,ite_eq_left hv]
  · have he : (univ : Finset (↥A)).filter (fun a => a.1 = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hv ((mem_filter.mp ha).2 ▸ a.2)
    rw [he,card_empty,ite_eq_right hv]

private theorem placement_star_count_equiv (A B : Finset V) (e : ↥A ≃ ↥B) (v : V) :
    ((univ : Finset (↥A)).filter (fun a => (e a).1 = v)).card =
      ((univ : Finset (↥B)).filter (fun b => b.1 = v)).card := by
  refine card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  · intro a _ b _ he
    exact e.injective he
  · intro b hb
    exact ⟨e.symm b,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hb).2⟩,e.apply_symm_apply _⟩

/-- Hall fills the star at its specified root using two available
lists. The cap concerns only edges between the two lists. -/
theorem placement_realize_one_star (H : Host V I) (F : Set (Multiset I))
    (P : PlacementDemand cell) (hAllowed : P.Allows H F) (used : Finset (Sym2 V))
    (u : V) (hu : cell u = P.x) (left right : Finset V)
    (hLeft : ∀ v ∈ left, cell v = P.y) (hRight : ∀ w ∈ right, cell w = P.z)
    (hRootLeft : ∀ v ∈ left, s(u,v) ∉ used) (hRootRight : ∀ w ∈ right, s(u,w) ∉ used)
    (hCard : left.card = right.card) (d : ℕ) (hSize : 2*d ≤ left.card)
    (hDLeft : ∀ v ∈ left, placementDirectedDegree cell used v P.z ≤ d)
    (hDRight : ∀ w ∈ right, placementDirectedDegree cell used w P.y ≤ d) :
    ∃ D, PlacementStarPiece P H F u left right D ∧ Disjoint (D.biUnion triEdges) used := by
  let allowed (v : ↥left) (w : ↥right) := s(v.1,w.1) ∉ used
  have hBadLeft (v : ↥left) : ((univ : Finset (↥right)).filter (fun w => ¬ allowed v w)).card ≤ d := by
    simp only [allowed,not_not]
    exact (placement_list_forbidden_le right v.1 P.z used hRight).trans (hDLeft v.1 v.2)
  have hBadRight (w : ↥right) : ((univ : Finset (↥left)).filter (fun v => ¬ allowed v w)).card ≤ d := by
    have he : (univ : Finset (↥left)).filter (fun v => ¬ allowed v w) =
        (univ.filter (fun v : ↥left => s(w.1,v.1) ∈ used)) := by
      ext v
      simp only [mem_filter,mem_univ,true_and,allowed,not_not]
      rw [Sym2.eq_swap]
    rw [he]
    exact (placement_list_forbidden_le left w.1 P.y used hLeft).trans (hDRight w.1 w.2)
  obtain ⟨e,hMatch⟩ := star_matching_of_forbidden_degree allowed (by simpa using hCard)
    d (by simpa using hSize) hBadLeft hBadRight
  let rows : Finset (↥left) := univ
  let a (_ : ↥left) := u
  let b (v : ↥left) := v.1
  let c (v : ↥left) := (e v).1
  have hAB : PlacementPairClean rows (fun r => (a r,b r)) (placementPhysicalPairs used) := by
    intro r _
    refine ⟨fun he => hRootLeft r.1 r.2 (mem_filter.mp he).2,?_⟩
    intro s _ hne he
    exact hne (Subtype.ext (congrArg Prod.snd he))
  have hAC : PlacementPairClean rows (fun r => (a r,c r)) (placementPhysicalPairs used) := by
    intro r _
    refine ⟨fun he => hRootRight (e r).1 (e r).2 (mem_filter.mp he).2,?_⟩
    intro s _ hne he
    exact hne (e.injective (Subtype.ext (congrArg Prod.snd he)))
  have hBC : PlacementPairClean rows (fun r => (b r,c r)) (placementPhysicalPairs used) := by
    intro r _
    refine ⟨fun he => hMatch r (mem_filter.mp he).2,?_⟩
    intro s _ hne he
    exact hne (Subtype.ext (congrArg Prod.fst he))
  obtain ⟨D,hD,hFree,hCount,_,hL,hR,_,hImage⟩ :=
    placement_physical_rows_exact H F cell rows a b c P.x P.y P.z P.xy P.xz P.yz
      (fun _ _ => hu) (fun v _ => hLeft v.1 v.2) (fun v _ => hRight (e v).1 (e v).2)
      (fun v _ => hAllowed _ _ _ hu (hLeft v.1 v.2) (hRight (e v).1 (e v).2))
      used hAB hAC hBC
  refine ⟨D,⟨hD,hCount.trans (by simp [rows]),?_,?_,?_⟩,hFree⟩
  · intro T hT
    rw [hImage] at hT
    obtain ⟨v,_,rfl⟩ := mem_image.mp hT
    exact ⟨v.1,v.2,(e v).1,(e v).2,rfl⟩
  · intro v hv
    rw [hL v hv]
    exact placement_star_project_count left v
  · intro w hw
    rw [hR w hw]
    exact (placement_star_count_equiv left right e w).trans (placement_star_project_count right w)

#print axioms placement_realize_one_star

end

end DLP.PaperC
