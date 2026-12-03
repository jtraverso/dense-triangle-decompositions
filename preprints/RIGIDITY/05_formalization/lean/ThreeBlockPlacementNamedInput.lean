import ThreeBlockPlacementNamedPhase
import ThreeBlockPlacementDemandCycle

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

private def placement_orient_named (current : Finset C) (P : PlacementDemand cell) :
    PlacementDemand cell :=
  if P.x ∈ current then P
  else if P.y ∈ current then placement_cycle_demand P
  else placement_cycle_demand (placement_cycle_demand P)

private theorem placement_orient_named_load (current : Finset C) (P : PlacementDemand cell)
    (u : V) (x : C) : (placement_orient_named current P).directedLoad u x = P.directedLoad u x := by
  unfold placement_orient_named
  split
  · rfl
  · split <;> simp only [placement_cycle_demand_load]

private theorem placement_orient_named_spec {current : Finset C} {G : Host V I}
    {F : Set (Multiset I)} {P : PlacementDemand cell}
    (ha : P.Allows G F) (hNamed : P.x ∈ current ∨ P.y ∈ current ∨ P.z ∈ current) :
    (placement_orient_named current P).Allows G F ∧
      (placement_orient_named current P).x ∈ current ∧
      (placement_orient_named current P).count = P.count := by
  by_cases hx : P.x ∈ current
  · simp only [placement_orient_named,ite_eq_left hx]
    exact ⟨ha,hx,True.intro⟩
  · by_cases hy : P.y ∈ current
    · simp only [placement_orient_named,ite_eq_right hx,ite_eq_left hy]
      exact ⟨placement_cycle_demand_allows ha,hy,rfl⟩
    · simp only [placement_orient_named,ite_eq_right hx,ite_eq_right hy]
      exact ⟨placement_cycle_demand_allows (placement_cycle_demand_allows ha),
        (hNamed.resolve_left hx).resolve_left hy,rfl⟩

/-- A type of count at least two with an oriented singleton root
cannot meet a second singleton cell. Each copy would need the
same edge between those two named vertices. -/
theorem placement_named_shape_from_count (P : PlacementDemand cell) (current : Finset C)
    (available : Finset (Sym2 V))
    (hSingleton : ∀ x ∈ current, ∃ u, cell u = x ∧ ∀ w, cell w = x → w = u)
    (hx : P.x ∈ current) (hCount : 2 ≤ P.count)
    (hLoad : ∀ u x, P.directedLoad u x ≤ placementDirectedDegree cell available u x) :
    P.y ∉ current ∧ P.z ∉ current := by
  obtain ⟨u,hu,hRoot⟩ := hSingleton P.x hx
  have hRootCount := placement_singleton_root_degree P u hRoot
  have bound (x : C) (hC : P.Contains x) (hne : P.x ≠ x) (hc : x ∈ current) : P.count ≤ 1 := by
    obtain ⟨v,_,hv⟩ := hSingleton x hc
    have he : P.directedLoad u x = P.degree u := ite_eq_left ⟨hC,hu.symm ▸ hne⟩
    calc
      _ = P.first u := hRootCount.symm
      _ ≤ P.directedLoad u x := by rw [he]; unfold PlacementDemand.degree; omega
      _ ≤ placementDirectedDegree cell available u x := hLoad u x
      _ ≤ 1 := placement_singleton_degree_le_one available u v x hv
  exact ⟨fun hy => by have h := bound P.y (Or.inr (Or.inl rfl)) P.xy hy; omega,
    fun hz => by have h := bound P.z (Or.inr (Or.inr rfl)) P.xz hz; omega⟩

/-- The named phase applies to the original degree records of all
remaining types meeting a named cell. Orienting the records at
their singleton root preserves every directed ledger entry. -/
theorem placement_named_residual
    (G : Host V I) (F : Set (Multiset I)) (current : Finset C) (used : Finset (Sym2 V))
    (types : List (PlacementDemand cell)) (later : V → C → ℕ) (initialLoss : ℕ)
    (hSingleton : ∀ x ∈ current, ∃ u, cell u = x ∧ ∀ w, cell w = x → w = u)
    (hTypes : ∀ P ∈ types, P.Allows G F ∧
      (P.x ∈ current ∨ P.y ∈ current ∨ P.z ∈ current) ∧ 2 ≤ P.count ∧
      2*(initialLoss+current.card) ≤ P.count)
    (hUsed : ∀ u x, cell u ∉ current → x ∉ current →
      placementDirectedDegree cell used u x ≤ initialLoss)
    (hLedger : ∀ u x, placementDirectedDegree cell (edges G \ used) u x =
      placementLoadSum types u x + later u x)
    (hLater : ∀ u, cell u ∈ current → ∀ x, later u x = 0) :
    ∃ D : Finset (Finset V),
      IsDecomposition G F (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧
      (∀ T ∈ D, ∃ u ∈ T, cell u ∈ current) ∧
      (∀ u x, placementDirectedDegree cell (edges G \ (used ∪ D.biUnion triEdges)) u x = later u x) ∧
      (∀ e ∈ edges G \ (used ∪ D.biUnion triEdges), ∀ u ∈ e, cell u ∉ current) ∧
      (∀ u x, cell u ∉ current → x ∉ current →
        placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x ≤ initialLoss+current.card) := by
  let jobs := types.map (placement_orient_named current)
  have hSum (u : V) (x : C) : placementLoadSum jobs u x = placementLoadSum types u x := by
    simp only [jobs,placementLoadSum,List.map_map,Function.comp_def,placement_orient_named_load]
  have hLedger' (u : V) (x : C) : placementDirectedDegree cell (edges G \ used) u x =
      placementLoadSum jobs u x + later u x := by rw [hSum,hLedger]
  refine placement_pack_named_from_records G F current used jobs later initialLoss hSingleton ?_
    hUsed hLedger' hLater
  intro P hp
  obtain ⟨Q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hA,hNamed,hC,hB⟩ := hTypes Q hq
  obtain ⟨ha,hx,hCount⟩ := placement_orient_named_spec hA hNamed
  have hLoad (u : V) (x : C) :
      (placement_orient_named current Q).directedLoad u x ≤ placementDirectedDegree cell (edges G \ used) u x := by
    rw [placement_orient_named_load,hLedger]
    exact (placement_load_sum_sublist (List.singleton_sublist.mpr hq) u x).trans (Nat.le_add_right _ _)
  obtain ⟨hy,hz⟩ := placement_named_shape_from_count _ current (edges G \ used)
    hSingleton hx (hCount.symm ▸ hC) hLoad
  exact ⟨ha,hx,hy,hz,hCount.symm ▸ hB⟩

#print axioms placement_named_shape_from_count
#print axioms placement_named_residual

end

end DLP.PaperC
