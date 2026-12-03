import ThreeBlockPlacementFixedPhase
import ThreeBlockPlacementRectangularSplit
import ThreeBlockPlacementStagePairs

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I J : Type} [Fintype V] [Fintype J] [LinearOrder C] {cell : V → C}

/-- A fixed-row record has its unique later cell first. -/
def PlacementDemand.isCurrentFixed (P : PlacementDemand cell) (current : Finset C) : Prop :=
  P.x ∉ current ∧ P.y ∈ current ∧ P.z ∈ current

set_option maxHeartbeats 1500000 in
/-- Place exactly the two-current records in count order. Their
fixed edges come from the reserve sample's ambient partitions. -/
theorem placement_pack_current_fixed (G : Host V I) (F : Set (Multiset I))
    (active current : Finset C) (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (used : Finset (Sym2 V)) (E F₀ q W B : ℕ) {m M ε : ℝ}
    (hJ : Fintype.card J ≤ q) (hB : 1 ≤ B) (hm : 0 < m)
    (hEarly : (E : ℝ) ≤ ε*m) (hBudget : placementTwoCurrentBudget m W F₀ q B ε < 1)
    (hSize : ∀ x ∈ active, m ≤ (Fintype.card (ReserveFibre cell x) : ℝ))
    (hActive : ∀ i x, (demand i).Contains x → x ∈ active)
    (hAllow : ∀ i, (demand i).Allows G F)
    (hBulk : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)
    (hWidth : ∀ i u, (demand i).Contains (cell u) →
      |((demand i).degree u : ℝ)-(demand i).count/Fintype.card (ReserveFibre cell (cell u))| ≤ W)
    (hOrder : ∀ i, (demand i).isCurrentFixed current → (demand i).y < (demand i).z)
    (hUsed : let H := E+F₀+q*(B*(E+F₀+W+1)+W)
      ∀ u x, cell u ∈ active → x ∈ active →
        ((cell u ∈ current ∧ x ∉ current) ∨ (cell u ∉ current ∧ x ∈ current)) →
        placementDirectedDegree cell used u x ≤ H)
    (hCurrent : ∀ x ∈ current, (Fintype.card (ReserveFibre cell x) : ℝ) ≤ M)
    (hLater : ∀ x ∈ active, x ∉ current → M ≤ ε*Fintype.card (ReserveFibre cell x))
    (hHigh : ∀ i, (demand i).isCurrentFixed current → (B : ℝ)*(E+F₀+W+1)*m ≤ ((demand i).count : ℝ))
    (parts : ∀ p : placementCurrentPairs current demand, PlacementPairPartition demand (placementReserveKind bulk)
      (edges G \ used) p.1.1 p.1.2) :
    ∃ (ids : List J) (D : Finset (Finset V)), ids.Nodup ∧
      (∀ i, i ∈ ids ↔ (demand i).isCurrentFixed current) ∧
      IsDecomposition G F (D.biUnion triEdges) D ∧ Disjoint (D.biUnion triEdges) used ∧
      (∀ p : placementCurrentPairs current demand, Disjoint (D.biUnion triEdges)
        (placementFibreEdges ((parts p).part none) ((placement_mem_current_pairs current demand _ _).mp p.2).2.1.ne)) ∧
      (∀ u x, placementDirectedDegree cell (D.biUnion triEdges) u x = placementLoadSum (ids.map demand) u x) ∧
      (∀ x y, x ∈ current → y ∉ current → ∀ u z,
        ((cell u = x ∧ z = y) ∨ (cell u = y ∧ z = x)) →
        (placementDirectedDegree cell (D.biUnion triEdges) u z : ℝ) ≤
          (Fintype.card (ReserveFibre cell x) : ℝ)*
            ((univ : Finset V).filter (fun v => cell v ∈ current)).card/
              Fintype.card (ReserveFibre cell (cell u)) + (q : ℝ)*W) := by
  let S := (univ : Finset J).filter (fun i => (demand i).isCurrentFixed current)
  let count (i : J) := (demand i).count
  let ids := reserveSortedLabels S count
  have hMem (i : J) : i ∈ ids ↔ (demand i).isCurrentFixed current := by
    simp only [ids,reserve_sorted_labels_mem,S,mem_filter,mem_univ,true_and]
  have hNodup : ids.Nodup := ((List.mergeSort_perm S.toList _).nodup_iff).mpr (nodup_toList S)
  have hLen : ids.length ≤ q := by
    dsimp only [ids]
    rw [reserve_sorted_labels_length]
    exact (card_le_univ _).trans hJ
  have hPairs (p : C × C) (hp : p ∈ placementCurrentPairs current demand) :=
    (placement_mem_current_pairs current demand _ _).mp hp
  obtain ⟨D,hD,hFree,hProtected,hDegree,hProfile⟩ := placement_pack_fixed_from_partitions
    G F active current demand bulk used (fun p hp => (hPairs p hp).2.1) (fun p hp => (hPairs p hp).1)
    parts ids hNodup E F₀ q W B hB hm hSize hEarly hBudget (reserve_sorted_labels_order S count) hLen (by
      intro i hi
      obtain ⟨hx,hy,hz⟩ := (hMem i).mp hi
      exact ⟨hAllow i,fun hb => hx (hBulk i hb _ (Or.inl rfl)),hx,
        placement_fixed_pair_mem_current_pairs current demand i hy hz (hOrder i ((hMem i).mp hi))⟩)
    (fun i _ => hActive i)
    (fun i _ u hu => by have h := (abs_le.mp (hWidth i u hu)).2; linarith only [h])
    hUsed hCurrent (fun i hi => hLater _ (hActive i _ (Or.inl rfl)) ((hMem i).mp hi).1)
    (fun i hi => hHigh i ((hMem i).mp hi))
  exact ⟨ids,D,hNodup,hMem,hD,hFree,hProtected,hDegree,hProfile⟩

#print axioms placement_pack_current_fixed

end

end DLP.PaperC
