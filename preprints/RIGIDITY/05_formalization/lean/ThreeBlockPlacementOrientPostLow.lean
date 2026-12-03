import ThreeBlockPlacementGroupOrientation
import ThreeBlockPlacementGroupSplit
import ThreeBlockPlacementFixedGroup
import ThreeBlockPlacementStarGroup

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I J : Type} [Fintype V] [LinearOrder C] {cell : V → C}

private theorem placement_sum_list_get {A : Type} (types : List A) (f : A → ℕ) :
    ∑ i : Fin types.length, f (types.get i) = (types.map f).sum := by
  induction types with
  | nil => simp
  | cons P ps ih =>
    simpa only [List.length_cons,Fin.sum_univ_succ,List.get_cons_zero,
      List.get_cons_succ',List.map_cons,List.sum_cons] using (congrArg (f P + ·) ih)

theorem placement_indexed_list_load (types : List (PlacementDemand cell)) (u : V) (x : C) :
    ∑ i : Fin types.length, (types.get i).directedLoad u x = placementLoadSum types u x :=
  placement_sum_list_get types (fun P => P.directedLoad u x)

theorem placement_filtered_indexed_list_load (types : List (PlacementDemand cell))
    (p : PlacementDemand cell → Bool) (u : V) (x : C) :
    ∑ i ∈ (univ : Finset (Fin types.length)).filter (fun i => p (types.get i)), (types.get i).directedLoad u x =
      placementLoadSum (types.filter p) u x := by
  rw [sum_filter]
  calc
    _ = (types.map (fun P => if p P then P.directedLoad u x else 0)).sum := placement_sum_list_get types _
    _ = _ := by
      induction types with
      | nil => simp [placementLoadSum]
      | cons P ps ih =>
        by_cases hp : p P
        · simpa [placementLoadSum,hp] using (congrArg (P.directedLoad u x + ·) ih)
        · simpa [placementLoadSum,hp] using ih

private theorem placement_same_cells_min {P Q : PlacementDemand cell} (size : C → ℝ)
    (h : ∀ x, Q.Contains x ↔ P.Contains x) : Q.minCellSize size = P.minCellSize size := by
  have below (A B : PlacementDemand cell) (hAB : ∀ x, B.Contains x → A.Contains x) :
      A.minCellSize size ≤ B.minCellSize size :=
    le_min (A.min_cell_size_le size _ (hAB _ (Or.inl rfl)))
      (le_min (A.min_cell_size_le size _ (hAB _ (Or.inr (Or.inl rfl))))
        (A.min_cell_size_le size _ (hAB _ (Or.inr (Or.inr rfl)))))
  exact le_antisymm (below Q P (fun x => (h x).mpr)) (below P Q (fun x => (h x).mp))

/-- Orient the post-low crossing records while preserving every
count, vertex degree, cell, and directed load. -/
theorem placement_orient_post_low_records (H : Host V I) (F : Set (Multiset I))
    (current : Finset C) (demand : J → PlacementDemand cell) (size : C → ℝ) (m R θ : ℝ)
    (hAllow : ∀ i, (demand i).Allows H F)
    (hClass : ∀ i, (demand i).afterLowGroup current size m R θ) :
    ∃ oriented : J → PlacementDemand cell, ∀ i,
      (oriented i).Allows H F ∧ (oriented i).count = (demand i).count ∧
      (∀ x, (oriented i).Contains x ↔ (demand i).Contains x) ∧
      (∀ u, (oriented i).degree u = (demand i).degree u) ∧
      (∀ u x, (oriented i).directedLoad u x = (demand i).directedLoad u x) ∧
      (((∀ x, (oriented i).Contains x → x ∈ current) ∧ θ*m^2 ≤ ((oriented i).count : ℝ)) ∨
        (((oriented i).isCurrentFixed current ∧ (oriented i).y < (oriented i).z) ∨
          (oriented i).isCurrentStar current) ∧ R*(oriented i).minCellSize size ≤ ((oriented i).count : ℝ) ∨
        (∀ x ∈ current, ¬ (oriented i).Contains x)) := by
  have h (i : J) : ∃ P : PlacementDemand cell,
      P.Allows H F ∧ P.count = (demand i).count ∧ (∀ x, P.Contains x ↔ (demand i).Contains x) ∧
      (∀ u, P.degree u = (demand i).degree u) ∧
      (∀ u x, P.directedLoad u x = (demand i).directedLoad u x) ∧
      (((∀ x, P.Contains x → x ∈ current) ∧ θ*m^2 ≤ (P.count : ℝ)) ∨
        ((P.isCurrentFixed current ∧ P.y < P.z) ∨ P.isCurrentStar current) ∧ R*P.minCellSize size ≤ (P.count : ℝ) ∨
        (∀ x ∈ current, ¬ P.Contains x)) := by
    rcases hClass i with hBulk | ⟨hMeet,hOutside,hMin⟩ | hLater
    · exact ⟨demand i,hAllow i,rfl,fun _ => Iff.rfl,fun _ => rfl,fun _ _ => rfl,Or.inl hBulk⟩
    · obtain ⟨Q,hQ,hCount,hOrder,hContains,hDegree,hLoad,hRole⟩ :=
        placement_orient_crossing_record current (demand i) (hAllow i) hMeet hOutside
      refine ⟨Q,hQ,hCount,hContains,hDegree,hLoad,Or.inr (Or.inl ⟨?_,?_⟩)⟩
      · exact hRole.elim Or.inr (fun h => Or.inl ⟨h,hOrder⟩)
      · simpa only [hCount,placement_same_cells_min size hContains] using hMin
    · exact ⟨demand i,hAllow i,rfl,fun _ => Iff.rfl,fun _ => rfl,fun _ _ => rfl,Or.inr (Or.inr hLater)⟩
  choose oriented hOriented using h
  exact ⟨oriented,hOriented⟩

#print axioms placement_indexed_list_load
#print axioms placement_filtered_indexed_list_load
#print axioms placement_orient_post_low_records

end

end DLP.PaperC
