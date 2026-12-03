import ThreeBlockPlacementOrderAlphabet
import ThreeBlockPlacementNameThreshold
import ThreeBlockReserveGroupLedger

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

private theorem placement_choose_bounded_named_order (K : ℕ) (needed : ℕ → ℕ) :
    ∃ N : ℕ, ∀ {C V : Type} [Fintype C] [Fintype V], Fintype.card C ≤ K →
      N ≤ Fintype.card V → ∀ cell : V → C,
      ∃ H ≤ N, ∃ named : Finset V, named.card ≤ H ∧
        (∀ x : C, let kept := univ.filter (fun u : V => scaleRefinedCell cell named u = Sum.inl x)
          kept = ∅ ∨ max 2 (needed H) ≤ kept.card) ∧
        ∃ top : C, max 2 (needed H) ≤ (univ.filter
          (fun u : V => scaleRefinedCell cell named u = Sum.inl top)).card := by
  obtain ⟨a,_,hMono,hNeed⟩ := scale_choose_naming_thresholds K (fun H => max 2 (needed H))
  refine ⟨K*a (K+1)+1,?_⟩
  intro C V _ _ hK hN cell
  obtain ⟨i,hi,named,_,hNamed,hKept,top,_,hTop⟩ := scale_refine_small_cells cell K hK a hMono hN
  have h := (hNeed i).le
  refine ⟨K*a i,?_,named,hNamed,(fun x => (hKept x).imp_right (fun hx => h.trans hx)),top,h.trans hTop⟩
  exact (Nat.mul_le_mul_left _ (hMono.monotone (hi.trans (Nat.le_succ K)))).trans (Nat.le_succ _)

/-- Name the vertices in the small cells, then place the refined
labels in a fixed finite alphabet in order of their actual sizes. -/
theorem placement_choose_ordered_refinement (K : ℕ) (needed : ℕ → ℕ) :
    ∃ N : ℕ, ∀ {C V : Type} [Fintype C] [Fintype V],
      Fintype.card C ≤ K → N ≤ Fintype.card V → ∀ cell : V → C,
      ∃ H ≤ N, ∃ refined : V → Fin (K+H), ∃ collapse : Fin (K+H) → C,
        ∃ kept named : Finset (Fin (K+H)),
          (∀ v, collapse (refined v) = cell v) ∧
          kept.Nonempty ∧ kept.card ≤ K ∧ named.card ≤ H ∧ Disjoint kept named ∧
          (∀ x ∈ kept, needed H ≤ Fintype.card (ReserveFibre refined x)) ∧
          (∀ x y, x ∈ kept → y ∈ kept → x < y →
            Fintype.card (ReserveFibre refined x) ≤ Fintype.card (ReserveFibre refined y)) ∧
          (∀ x ∈ named, ∃ u, refined u = x ∧ ∀ v, refined v = x → v = u) ∧
          ∀ v, refined v ∈ kept ∪ named := by
  obtain ⟨N,hN⟩ := placement_choose_bounded_named_order K needed
  refine ⟨N,?_⟩
  intro C V _ _ hK hn cell
  obtain ⟨H,hH,marks,hMarks,hKept,top,hTop⟩ := hN hK hn cell
  let raw := scaleRefinedCell cell marks
  let size (x : C ⊕ ↥marks) := ((univ : Finset V).filter (fun v => raw v = x)).card
  obtain ⟨rank,hRank⟩ := placement_order_alphabet size
  have hr : Fintype.card (C ⊕ ↥marks) ≤ K+H := by
    rw [Fintype.card_sum,Fintype.card_coe]
    exact Nat.add_le_add hK hMarks
  let e : (C ⊕ ↥marks) ↪ Fin (K+H) :=
    rank.toEmbedding.trans ⟨Fin.castLE hr, Fin.castLE_injective hr⟩
  let refined := e ∘ raw
  letI : Nonempty (C ⊕ ↥marks) := ⟨Sum.inl top⟩
  let collapse (x : Fin (K+H)) : C := (Function.invFun e x).elim id (fun v => cell v.1)
  let alive : Finset C := univ.filter (fun c => 0 < size (Sum.inl c))
  let kept := alive.map (Function.Embedding.inl.trans e)
  let named := (scaleNamedLabels (C := C) marks).map e
  have hKeptCard : kept.card ≤ K := by
    rw [card_map]
    exact (card_le_univ _).trans hK
  have hNamedCard : named.card ≤ H := by
    rw [card_map,scale_named_labels_card]
    exact hMarks
  have hFibre (x : C ⊕ ↥marks) : Fintype.card (ReserveFibre refined (e x)) = size x := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext v; simp [size,refined,e.injective.eq_iff])
  have hTopPos : 0 < size (Sum.inl top) := lt_of_lt_of_le (by decide : 0 < 2) ((le_max_left _ _).trans hTop)
  have hAlive : alive.Nonempty := ⟨top,mem_filter.mpr ⟨mem_univ _,hTopPos⟩⟩
  refine ⟨H,hH,refined,collapse,kept,named,?_,hAlive.map,hKeptCard,hNamedCard,?_,?_,?_,?_,?_⟩
  · intro v
    change (Function.invFun e (e (raw v))).elim id (fun w => cell w.1) = cell v
    rw [Function.leftInverse_invFun e.injective (raw v)]
    exact scale_refined_cell_collapse cell marks v
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,he⟩ := mem_map.mp hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    have hn : (Sum.inr v : C ⊕ ↥marks) = Sum.inl a := e.injective he
    cases hn
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    change needed H ≤ Fintype.card (ReserveFibre refined (e (Sum.inl a)))
    rw [hFibre]
    have hpos := (mem_filter.mp ha).2
    rcases hKept a with hempty | hlarge
    · simp [size,raw,hempty] at hpos
    · exact (le_max_right _ _).trans hlarge
  · intro x y hx hy hxy
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := mem_map.mp hy
    change Fintype.card (ReserveFibre refined (e (Sum.inl a))) ≤ Fintype.card (ReserveFibre refined (e (Sum.inl b)))
    rw [hFibre,hFibre]
    have hle : rank (Sum.inl a) ≤ rank (Sum.inl b) := hxy.le
    simpa using hRank hle
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,hUnique⟩ := scale_refined_named_singleton cell marks a ha
    exact ⟨v,congrArg e hv,fun w hw => hUnique w (e.injective hw)⟩
  · intro v
    by_cases hv : v ∈ marks
    · apply mem_union_right
      exact mem_map.mpr ⟨Sum.inr ⟨v,hv⟩,mem_image.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩,
        by simp [refined,raw,scaleRefinedCell,hv]⟩
    · apply mem_union_left
      have hraw : raw v = Sum.inl (cell v) := by simp [raw,scaleRefinedCell,hv]
      have hpos : 0 < size (Sum.inl (cell v)) :=
        card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hraw⟩⟩
      exact mem_map.mpr ⟨cell v,mem_filter.mpr ⟨mem_univ _,hpos⟩,congrArg e hraw.symm⟩

#print axioms placement_choose_ordered_refinement

end

end DLP.PaperC
