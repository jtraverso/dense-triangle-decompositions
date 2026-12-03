import ThreeBlockPlacementFibrePairs
import ThreeBlockPlacementStarOrdered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] {cell : V → C}

private theorem placement_mem_row_partners (S : Finset (V × V)) (u v : V) :
    v ∈ placementPartners S Prod.snd Prod.fst u ↔ (u,v) ∈ S := by
  simp [placementPartners]

private theorem placement_mem_col_partners (S : Finset (V × V)) (u v : V) :
    u ∈ placementPartners S Prod.fst Prod.snd v ↔ (u,v) ∈ S := by
  simp [placementPartners]

private theorem placement_star_column_sum (S : Finset (V × V)) (d : V → ℕ)
    (hRows : ∀ u, (placementPartners S Prod.snd Prod.fst u).card = d u) (v : V) :
    (∑ u ∈ univ.filter (fun u => 0 < d u),
      if v ∈ placementPartners S Prod.snd Prod.fst u then 1 else 0) =
      (placementPartners S Prod.fst Prod.snd v).card := by
  rw [← card_filter]
  congr 1
  ext u
  rw [placement_mem_col_partners]
  simp only [mem_filter,mem_univ,true_and,placement_mem_row_partners]
  exact ⟨And.right,fun h => ⟨by
    rw [← hRows u]
    exact card_pos.mpr ⟨v,(placement_mem_row_partners S u v).mpr h⟩,h⟩⟩

/-- The exact degrees on two labeled pairs give the equal-length
lists at each root, with the prescribed aggregate multiplicities at
both sets of later vertices. -/
theorem placement_star_lists_of_fibres (P : PlacementDemand cell)
    (left : Finset (ReserveFibre cell P.x × ReserveFibre cell P.y))
    (right : Finset (ReserveFibre cell P.x × ReserveFibre cell P.z))
    (hL₁ : ∀ u, (placementPartners left Prod.snd Prod.fst u).card = P.first u.1)
    (hL₂ : ∀ v, (placementPartners left Prod.fst Prod.snd v).card = P.second v.1)
    (hR₁ : ∀ u, (placementPartners right Prod.snd Prod.fst u).card = P.first u.1)
    (hR₂ : ∀ v, (placementPartners right Prod.fst Prod.snd v).card = P.third v.1) :
    ∃ lists : PlacementStarLists P, lists.edges =
      (placementFibrePairs left).image (fun e => s(e.1,e.2)) ∪
      (placementFibrePairs right).image (fun e => s(e.1,e.2)) := by
  have hFirst (u : V) (hu : cell u ≠ P.x) : P.first u = 0 :=
    Nat.eq_zero_of_not_pos (fun h => hu (P.firstSupport u h))
  have hSecond (v : V) (hv : cell v ≠ P.y) : P.second v = 0 :=
    Nat.eq_zero_of_not_pos (fun h => hv (P.secondSupport v h))
  have hThird (w : V) (hw : cell w ≠ P.z) : P.third w = 0 :=
    Nat.eq_zero_of_not_pos (fun h => hw (P.thirdSupport w h))
  obtain ⟨hLx,hLy⟩ := placement_fibre_pair_degrees left P.first P.second hL₁ hL₂ hFirst hSecond
  obtain ⟨hRx,hRz⟩ := placement_fibre_pair_degrees right P.first P.third hR₁ hR₂ hFirst hThird
  let A := placementFibrePairs left
  let B := placementFibrePairs right
  let L : PlacementStarLists P :=
    { roots := univ.filter (fun u => 0 < P.first u)
      left := placementPartners A Prod.snd Prod.fst
      right := placementPartners B Prod.snd Prod.fst
      rootCell := fun u hu => P.firstSupport u (mem_filter.mp hu).2
      leftCell := fun u _ v hv => (placement_fibre_pairs_cells left (u,v)
        ((placement_mem_row_partners A u v).mp hv)).2
      rightCell := fun u _ v hv => (placement_fibre_pairs_cells right (u,v)
        ((placement_mem_row_partners B u v).mp hv)).2
      leftSize := fun u _ => hLx u
      rightSize := fun u _ => hRx u
      outside := fun u hu => Nat.eq_zero_of_not_pos (fun hp => hu (mem_filter.mpr ⟨mem_univ _,hp⟩))
      leftDegree := fun v => (placement_star_column_sum A P.first hLx v).trans (hLy v)
      rightDegree := fun v => (placement_star_column_sum B P.first hRx v).trans (hRz v) }
  refine ⟨L,?_⟩
  ext e
  simp only [PlacementStarLists.edges,mem_biUnion,mem_image,mem_union]
  constructor
  · rintro ⟨u,_,v,hv,rfl⟩
    rcases hv with hv | hv
    · exact Or.inl ⟨(u,v),(placement_mem_row_partners A u v).mp hv,rfl⟩
    · exact Or.inr ⟨(u,v),(placement_mem_row_partners B u v).mp hv,rfl⟩
  · rintro (⟨⟨u,v⟩,hv,rfl⟩ | ⟨⟨u,v⟩,hv,rfl⟩)
    · have hmem := (placement_mem_row_partners A u v).mpr hv
      have hn : 0 < P.first u := by
        rw [← hLx u]
        exact card_pos.mpr ⟨v,hmem⟩
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,hn⟩,v,Or.inl hmem,rfl⟩
    · have hmem := (placement_mem_row_partners B u v).mpr hv
      have hn : 0 < P.first u := by
        rw [← hRx u]
        exact card_pos.mpr ⟨v,hmem⟩
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,hn⟩,v,Or.inr hmem,rfl⟩

#print axioms placement_star_lists_of_fibres

end

end DLP.PaperC
