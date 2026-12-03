import ThreeBlockPlacementFixedOrdered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] {cell : V → C}

private theorem placement_assigned_edges_card (j : PlacementAssignedJob cell)
    (hRows : PlacementFixedRows j.1 ∅ j.2) :
    (placementAssignedEdges j).card = j.1.count := by
  rw [← hRows.count]
  unfold placementAssignedEdges
  apply card_image_of_injOn
  intro a ha b hb he
  rcases Sym2.eq_iff.mp he with hs | hs
  · exact Prod.ext hs.1 hs.2
  · exact (j.1.yz ((hRows.firstCell a ha).symm.trans
      ((congrArg cell hs.1).trans (hRows.secondCell b hb)))).elim

/-- Among jobs with two current cells, any sublist using a given
current cell has total count at most its order times the order of
the whole current group. Each job pays for its count with a distinct
set of fixed current–current pairs. -/
theorem placement_assigned_count_at_cell (current : Finset C) (x : C)
    (jobs : List (PlacementAssignedJob cell))
    (hRows : ∀ j ∈ jobs, PlacementFixedRows j.1 ∅ j.2)
    (hCurrent : ∀ j ∈ jobs, j.1.y ∈ current ∧ j.1.z ∈ current ∧ (j.1.y = x ∨ j.1.z = x))
    (hSep : jobs.Pairwise (fun a b => Disjoint (placementAssignedEdges a) (placementAssignedEdges b))) :
    (jobs.map (fun j => j.1.count)).sum ≤
      (univ.filter (fun u : V => cell u = x)).card *
        (univ.filter (fun u : V => cell u ∈ current)).card := by
  let A := (univ : Finset V).filter (fun u => cell u = x)
  let M := (univ : Finset V).filter (fun u => cell u ∈ current)
  let rect := (A ×ˢ M).image (fun r => s(r.1,r.2))
  let union (js : List (PlacementAssignedJob cell)) :=
    js.foldr (fun j S => placementAssignedEdges j ∪ S) ∅
  have hMem (e : Sym2 V) (js : List (PlacementAssignedJob cell)) :
      e ∈ union js ↔ ∃ j ∈ js, e ∈ placementAssignedEdges j := by
    induction js with
    | nil => simp [union]
    | cons j js ih =>
      change e ∈ placementAssignedEdges j ∪ union js ↔ _
      simp only [mem_union,ih,List.mem_cons]
      constructor
      · rintro (h | ⟨k,hk,he⟩)
        · exact ⟨j,Or.inl rfl,h⟩
        · exact ⟨k,Or.inr hk,he⟩
      · rintro ⟨k,rfl | hk,he⟩
        · exact Or.inl he
        · exact Or.inr ⟨k,hk,he⟩
  have hCard (js : List (PlacementAssignedJob cell))
      (hJ : ∀ j ∈ js, PlacementFixedRows j.1 ∅ j.2)
      (hD : js.Pairwise (fun a b => Disjoint (placementAssignedEdges a) (placementAssignedEdges b))) :
      (union js).card = (js.map (fun j => j.1.count)).sum := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      obtain ⟨hFirst,hRest⟩ := List.pairwise_cons.mp hD
      have hS : Disjoint (placementAssignedEdges j) (union js) := by
        apply disjoint_left.mpr
        intro e he hu
        obtain ⟨k,hk,hEK⟩ := (hMem e js).mp hu
        exact disjoint_left.mp (hFirst k hk) he hEK
      change (placementAssignedEdges j ∪ union js).card = j.1.count + _
      rw [card_union_of_disjoint hS,placement_assigned_edges_card j (hJ j List.mem_cons_self),
        ih (fun k hk => hJ k (List.mem_cons_of_mem _ hk)) hRest]
      rfl
  have hSub : union jobs ⊆ rect := by
    intro e he
    obtain ⟨j,hj,hjE⟩ := (hMem e jobs).mp he
    obtain ⟨⟨u,v⟩,hUV,rfl⟩ := mem_image.mp hjE
    have hu := (hRows j hj).firstCell _ hUV
    have hv := (hRows j hj).secondCell _ hUV
    obtain ⟨hy,hz,hx⟩ := hCurrent j hj
    rcases hx with hx | hx
    · exact mem_image.mpr ⟨(u,v),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hu.trans hx⟩,mem_filter.mpr ⟨mem_univ _,hv.symm ▸ hz⟩⟩,rfl⟩
    · exact mem_image.mpr ⟨(v,u),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hv.trans hx⟩,mem_filter.mpr ⟨mem_univ _,hu.symm ▸ hy⟩⟩,Sym2.eq_swap⟩
  rw [← hCard jobs hRows hSep]
  exact (card_le_card hSub).trans ((card_image_le).trans_eq (card_product A M))

#print axioms placement_assigned_count_at_cell

end

end DLP.PaperC
