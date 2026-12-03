import ThreeBlockPlacementInitialRecords

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] {cell : V → C}

def PlacementDemand.minCellSize (P : PlacementDemand cell) (size : C → ℝ) : ℝ :=
  min (size P.x) (min (size P.y) (size P.z))

theorem PlacementDemand.min_cell_size_le (P : PlacementDemand cell) (size : C → ℝ)
    (x : C) (hx : P.Contains x) : P.minCellSize size ≤ size x := by
  rcases hx with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

def PlacementDemand.afterLowGroup (P : PlacementDemand cell) (current : Finset C)
    (size : C → ℝ) (m R θ : ℝ) : Prop :=
  ((∀ x, P.Contains x → x ∈ current) ∧ θ*m^2 ≤ (P.count : ℝ)) ∨
  ((∃ x ∈ current, P.Contains x) ∧ ¬ (∀ x, P.Contains x → x ∈ current) ∧
    R*P.minCellSize size ≤ (P.count : ℝ)) ∨
  (∀ x ∈ current, ¬ P.Contains x)

def placementLaterRecords (current : Finset C) (types : List (PlacementDemand cell)) :
    List (PlacementDemand cell) :=
  types.filter (fun P => decide (∀ x ∈ current, ¬ P.Contains x))

/-- Split the records at a group into the types placed first and
those still to place. The latter are classified as bulk internal
types, high crossings, or types on later cells. The exact load
split gives the next physical residual equation. -/
theorem placement_group_split_from_records (current : Finset C)
    (types : List (PlacementDemand cell)) (size : C → ℝ)
    {m R τ θ : ℝ} (hR : 0 ≤ R)
    (hGap : ∀ P ∈ types, (∀ x, P.Contains x → x ∈ current) →
      (P.count : ℝ) ≤ τ*m^2 ∨ θ*m^2 ≤ (P.count : ℝ)) :
    ∃ low remaining : List (PlacementDemand cell),
      low.Sublist types ∧ remaining.Sublist types ∧
      (∀ P ∈ low,
        ((∀ x, P.Contains x → x ∈ current) ∧ (P.count : ℝ) ≤ τ*m^2) ∨
        ((∃ x ∈ current, P.Contains x) ∧ ∀ x, P.Contains x → (P.count : ℝ) ≤ R*size x)) ∧
      (∀ P ∈ remaining, P.afterLowGroup current size m R θ) ∧
      (∀ u x, placementLoadSum low u x + placementLoadSum remaining u x = placementLoadSum types u x) ∧
      placementLaterRecords current remaining = placementLaterRecords current types := by
  let inside (P : PlacementDemand cell) := ∀ x, P.Contains x → x ∈ current
  let meets (P : PlacementDemand cell) := ∃ x ∈ current, P.Contains x
  let test (P : PlacementDemand cell) :=
    decide ((inside P ∧ (P.count : ℝ) ≤ τ*m^2) ∨
      (¬ inside P ∧ meets P ∧ (P.count : ℝ) < R*P.minCellSize size))
  refine ⟨types.filter test,types.filter (fun P => !test P),List.filter_sublist,List.filter_sublist,
    ?_,?_,placement_load_sum_split types test,?_⟩
  · intro P hp
    have h : (inside P ∧ (P.count : ℝ) ≤ τ*m^2) ∨
        (¬ inside P ∧ meets P ∧ (P.count : ℝ) < R*P.minCellSize size) :=
      of_decide_eq_true (List.mem_filter.mp hp).2
    rcases h with he | ⟨_,hMeet,hCount⟩
    · exact Or.inl he
    · exact Or.inr ⟨hMeet,fun x hx => hCount.le.trans
        (mul_le_mul_of_nonneg_left (P.min_cell_size_le size x hx) hR)⟩
  · intro P hp
    obtain ⟨hP,hNo⟩ := List.mem_filter.mp hp
    have hNo' : ¬ ((inside P ∧ (P.count : ℝ) ≤ τ*m^2) ∨
        (¬ inside P ∧ meets P ∧ (P.count : ℝ) < R*P.minCellSize size)) := by
      intro h
      have he : test P = true := decide_eq_true h
      simp [he] at hNo
    by_cases hInside : inside P
    · have hCount := (hGap P hP hInside).resolve_left (fun h => hNo' (Or.inl ⟨hInside,h⟩))
      exact Or.inl ⟨hInside,hCount⟩
    · by_cases hMeet : meets P
      · have hCount : R*P.minCellSize size ≤ (P.count : ℝ) :=
          le_of_not_gt (fun h => hNo' (Or.inr ⟨hInside,hMeet,h⟩))
        exact Or.inr (Or.inl ⟨hMeet,hInside,hCount⟩)
      · exact Or.inr (Or.inr (fun x hx hp => hMeet ⟨x,hx,hp⟩))
  · simp only [placementLaterRecords,List.filter_filter]
    apply List.filter_congr
    intro P _
    by_cases hLater : ∀ x ∈ current, ¬ P.Contains x
    · have hInside : ¬ inside P := fun h => hLater P.x (h _ (Or.inl rfl)) (Or.inl rfl)
      have hMeet : ¬ meets P := fun ⟨x,hx,hp⟩ => hLater x hx hp
      simp [test,hInside,hMeet,hLater]
    · simp [hLater]

#print axioms placement_group_split_from_records

end

end DLP.PaperC
