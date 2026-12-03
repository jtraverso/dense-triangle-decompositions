import ThreeBlockPlacementDemand
import ThreeBlockPlacementOrdered
import ThreeBlockPlacementRectangularSplit

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V C : Type} [Fintype V] {cell : V → C}

/-- Read the three columns from the per-vertex degrees of a single
permitted type. Each column uses exactly the record of its cell. -/
def PlacementDemand.ofDegreeRecords (x y z : C) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : ℕ) (d : V → ℕ)
    (ht : ∀ c, c = x ∨ c = y ∨ c = z → ∑ v ∈ univ.filter (fun v => cell v = c), d v = p) :
    PlacementDemand cell where
  x := x
  y := y
  z := z
  xy := hxy
  xz := hxz
  yz := hyz
  count := p
  first u := if cell u = x then d u else 0
  second u := if cell u = y then d u else 0
  third u := if cell u = z then d u else 0
  firstTotal := (sum_filter _ _).symm.trans (ht x (Or.inl rfl))
  secondTotal := (sum_filter _ _).symm.trans (ht y (Or.inr (Or.inl rfl)))
  thirdTotal := (sum_filter _ _).symm.trans (ht z (Or.inr (Or.inr rfl)))
  firstSupport u h := by by_contra hn; simp [hn] at h
  secondSupport u h := by by_contra hn; simp [hn] at h
  thirdSupport u h := by by_contra hn; simp [hn] at h

theorem PlacementDemand.of_degree_records_degree (x y z : C) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : ℕ) (d : V → ℕ)
    (ht : ∀ c, c = x ∨ c = y ∨ c = z → ∑ v ∈ univ.filter (fun v => cell v = c), d v = p)
    (hSupport : ∀ u, cell u ≠ x → cell u ≠ y → cell u ≠ z → d u = 0) (u : V) :
    (PlacementDemand.ofDegreeRecords x y z hxy hxz hyz p d ht).degree u = d u := by
  change (if cell u = x then d u else 0) + (if cell u = y then d u else 0) +
    (if cell u = z then d u else 0) = d u
  by_cases hx : cell u = x
  · simp [hx,hxy,hxz]
  by_cases hy : cell u = y
  · simp [hy,hxy.symm,hyz]
  by_cases hz : cell u = z
  · simp [hz,hxz.symm,hyz.symm]
  simp [hx,hy,hz,hSupport u hx hy hz]

#print axioms PlacementDemand.of_degree_records_degree

theorem PlacementDemand.of_degree_records_load
    (x y z : C) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : ℕ) (d : V → ℕ)
    (ht : ∀ c, c = x ∨ c = y ∨ c = z → ∑ v ∈ univ.filter (fun v => cell v = c), d v = p)
    (hSupport : ∀ u, cell u ≠ x → cell u ≠ y → cell u ≠ z → d u = 0) (u : V) (c : C) :
    (PlacementDemand.ofDegreeRecords x y z hxy hxz hyz p d ht).directedLoad u c =
      if (x = c ∨ y = c ∨ z = c) ∧ cell u ≠ c then d u else 0 := by
  unfold PlacementDemand.directedLoad
  rw [PlacementDemand.of_degree_records_degree x y z hxy hxz hyz p d ht hSupport]
  by_cases h : (x = c ∨ y = c ∨ z = c) ∧ cell u ≠ c <;>
    simp [PlacementDemand.Contains,PlacementDemand.ofDegreeRecords,h]

#print axioms PlacementDemand.of_degree_records_load

/-- An unordered type with its three column totals supplies one
placement demand and its contribution to the directed edge ledger. -/
theorem placement_demand_of_unordered_records (j : Finset C) (hj : j.card = 3)
    (p : ℕ) (d : V → ℕ) (hSupport : ∀ u, cell u ∉ j → d u = 0)
    (hTotals : ∀ c ∈ j, ∑ v ∈ univ.filter (fun v => cell v = c), d v = p) :
    ∃ P : PlacementDemand cell, P.count = p ∧ (∀ c, P.Contains c ↔ c ∈ j) ∧
      (∀ u, P.degree u = d u) ∧
      ∀ u c, P.directedLoad u c = if c ∈ j ∧ cell u ≠ c then d u else 0 := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hj
  have hContains (c : C) : (x = c ∨ y = c ∨ z = c) ↔ c ∈ ({x,y,z} : Finset C) := by
    simp only [mem_insert,mem_singleton,eq_comm]
  have hTotals' (c : C) (hc : c = x ∨ c = y ∨ c = z) :
      ∑ v ∈ univ.filter (fun v => cell v = c), d v = p :=
    hTotals c (hContains c |>.mp (by simpa only [eq_comm] using hc))
  have hSupport' (u : V) (hx : cell u ≠ x) (hy : cell u ≠ y) (hz : cell u ≠ z) : d u = 0 :=
    hSupport u (by simp [hx,hy,hz])
  let P : PlacementDemand cell := PlacementDemand.ofDegreeRecords x y z hxy hxz hyz p d hTotals'
  refine ⟨P,rfl,hContains,PlacementDemand.of_degree_records_degree x y z hxy hxz hyz p d hTotals' hSupport',?_⟩
  intro u c
  simpa only [hContains] using PlacementDemand.of_degree_records_load x y z hxy hxz hyz p d hTotals' hSupport' u c

#print axioms placement_demand_of_unordered_records

/-- Put the type records in count order and recover their directed
load from the row equations. -/
theorem placement_list_of_unordered_records (T : Finset (Finset C)) (p : Finset C → ℕ)
    (d : V → Finset C → ℕ) (hTypes : ∀ j ∈ T, j.card = 3)
    (hSupport : ∀ j ∈ T, ∀ u, cell u ∉ j → d u j = 0)
    (hTotals : ∀ j ∈ T, ∀ c ∈ j, ∑ v ∈ univ.filter (fun v => cell v = c), d v j = p j) :
    ∃ demand : ↥T → PlacementDemand cell,
      (∀ j, (demand j).count = p j.1 ∧ (∀ c, (demand j).Contains c ↔ c ∈ j.1) ∧
        ∀ u, (demand j).degree u = d u j.1) ∧
      let listed := (reserveSortedLabels T.attach (fun j => p j.1)).map demand
      listed.length = T.card ∧ listed.Pairwise (fun P Q => P.count ≤ Q.count) ∧
        ∀ u c, placementLoadSum listed u c =
          ∑ j ∈ T, if c ∈ j ∧ cell u ≠ c then d u j else 0 := by
  have hEach (j : ↥T) := placement_demand_of_unordered_records j.1 (hTypes _ j.2) (p j.1)
    (fun u => d u j.1) (hSupport _ j.2) (hTotals _ j.2)
  choose demand hCount hContains hDegree hLoad using hEach
  refine ⟨demand,(fun j => ⟨hCount j,hContains j,hDegree j⟩),?_,?_,?_⟩
  · simp only [List.length_map,reserve_sorted_labels_length,card_attach]
  · rw [List.pairwise_map]
    simpa only [hCount] using reserve_sorted_labels_order T.attach (fun j => p j.1)
  · intro u c
    simp only [placementLoadSum,List.map_map,Function.comp_def,reserve_sorted_labels_sum,hLoad]
    exact sum_attach T (fun j => if c ∈ j ∧ cell u ≠ c then d u j else 0)

#print axioms placement_list_of_unordered_records

end

end DLP.PaperC
