import ThreeBlockPlacementGroupSplit

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {V C I : Type} [Fintype V] {cell : V → C}

/-- Restrict a fixed list of types to those supported on the active cells. -/
def placementActiveRecords (active : Finset C) (types : List (PlacementDemand cell)) :
    List (PlacementDemand cell) :=
  types.filter (fun P => decide (∀ x, P.Contains x → x ∈ active))

theorem placement_later_active_records (active current : Finset C)
    (types : List (PlacementDemand cell)) :
    placementLaterRecords current (placementActiveRecords active types) =
      placementActiveRecords (active \ current) types := by
  rw [placementLaterRecords,placementActiveRecords,List.filter_filter]
  apply List.filter_congr
  intro P _
  have h :
      (∀ x, P.Contains x → x ∈ active \ current) ↔
        (∀ x, P.Contains x → x ∈ active) ∧ ∀ x ∈ current, ¬ P.Contains x := by
    constructor
    · intro h
      exact ⟨fun x hx => (mem_sdiff.mp (h x hx)).1,
        fun x hx hP => (mem_sdiff.mp (h x hP)).2 hx⟩
    · intro h x hx
      exact mem_sdiff.mpr ⟨h.1 x hx,fun hx' => h.2 x hx' hx⟩
  change (decide (∀ x ∈ current, ¬ P.Contains x) &&
    decide (∀ x, P.Contains x → x ∈ active)) =
      decide (∀ x, P.Contains x → x ∈ active \ current)
  rw [h,and_comm,Bool.decide_and]

/-- Run the scale induction on the actual used edges. The simultaneous
invariant tracks the exact surviving ledger and the directed loss bound. -/
theorem placement_fold_scales (H : Host V I) (F : Set (Multiset I))
    (types : List (PlacementDemand cell)) (r F₀ : ℕ)
    (active current : ℕ → Finset C) (E : ℕ → ℕ)
    (hEmpty : active r = ∅)
    (hActive : ∀ i < r, active (i+1) = active i \ current i)
    (hMass : ∀ i < r,
      E i + ((univ : Finset V).filter (fun v => cell v ∈ current i)).card ≤ E (i+1))
    (hStep : ∀ i < r, ∀ used : Finset (Sym2 V),
      (∀ u x, cell u ∈ active i → x ∈ active i → placementDirectedDegree cell used u x ≤ E i+F₀) →
      (∀ u x, placementDirectedDegree cell (edges H \ used) u x =
        placementLoadSum (placementActiveRecords (active i) types) u x) →
      ∃ (spent : Finset (Sym2 V)) (D : Finset (Finset V)),
        spent ⊆ edges H \ used ∧ IsDecomposition H F spent D ∧
        (∀ u x, placementDirectedDegree cell (edges H \ (used ∪ spent)) u x =
          placementLoadSum (placementLaterRecords (current i) (placementActiveRecords (active i) types)) u x) ∧
        ∀ u x, cell u ∈ active i \ current i → x ∈ active i \ current i →
          placementDirectedDegree cell (used ∪ spent) u x ≤
            E i+F₀+((univ : Finset V).filter (fun v => cell v ∈ current i)).card)
    (used : Finset (Sym2 V)) (D : Finset (Finset V))
    (hD : IsDecomposition H F used D)
    (hUsed : ∀ u x, cell u ∈ active 0 → x ∈ active 0 → placementDirectedDegree cell used u x ≤ E 0+F₀)
    (hStart : ∀ u x, placementDirectedDegree cell (edges H \ used) u x =
      placementLoadSum (placementActiveRecords (active 0) types) u x) :
    ∃ full : Finset (Finset V), IsDecomposition H F (edges H) full ∧ D ⊆ full := by
  have inv (i : ℕ) (hi : i ≤ r) :
      ∃ (U : Finset (Sym2 V)) (P : Finset (Finset V)),
        IsDecomposition H F U P ∧ D ⊆ P ∧
        (∀ u x, cell u ∈ active i → x ∈ active i → placementDirectedDegree cell U u x ≤ E i+F₀) ∧
        ∀ u x, placementDirectedDegree cell (edges H \ U) u x =
          placementLoadSum (placementActiveRecords (active i) types) u x := by
    induction i with
    | zero => exact ⟨used,D,hD,subset_rfl,hUsed,hStart⟩
    | succ i ih =>
      have hi' : i < r := hi
      obtain ⟨U,P,hP,hKeep,hBound,hLedger⟩ := ih hi'.le
      obtain ⟨spent,Q,hSpent,hQ,hNext,hLoss⟩ := hStep i hi' U hBound hLedger
      have hApart : Disjoint U spent :=
        disjoint_left.mpr (fun e he hf => (mem_sdiff.mp (hSpent hf)).2 he)
      refine ⟨U ∪ spent,P ∪ Q,hP.union hQ hApart,hKeep.trans subset_union_left,?_,?_⟩
      · intro u x hu hx
        rw [hActive i hi'] at hu hx
        calc
          _ ≤ _ := hLoss u x hu hx
          _ ≤ E (i+1)+F₀ := by have := hMass i hi'; omega
      · intro u x
        rw [hNext,placement_later_active_records,hActive i hi']
  obtain ⟨U,P,hP,hKeep,_,hFinal⟩ := inv r le_rfl
  have hNil : placementActiveRecords (active r) types = [] := by
    rw [hEmpty,placementActiveRecords]
    apply List.filter_eq_nil_iff.mpr
    intro p _ hp
    exact notMem_empty _ ((of_decide_eq_true hp) p.x (Or.inl rfl))
  have hZero (u : V) (x : C) : placementDirectedDegree cell (edges H \ U) u x = 0 := by
    rw [hFinal,hNil]
    rfl
  have hSub : edges H ⊆ U := by
    intro e he
    by_contra he'
    revert he he'
    refine Sym2.inductionOn e ?_
    intro u v he he'
    have hMem : v ∈ (univ : Finset V).filter
        (fun w => cell w = cell v ∧ s(u,w) ∈ edges H \ U) :=
      mem_filter.mpr ⟨mem_univ _,rfl,mem_sdiff.mpr ⟨he,he'⟩⟩
    exact (card_pos.mpr ⟨v,hMem⟩).ne' (hZero u (cell v))
  have hUsedSub : U ⊆ edges H := by
    rw [← hP.2.2]
    exact biUnion_subset.mpr (fun t ht => triEdges_subset_edges (hP.1 t ht))
  exact ⟨P,(Subset.antisymm hUsedSub hSub) ▸ hP,hKeep⟩

#print axioms placement_fold_scales

end

end DLP.PaperC
