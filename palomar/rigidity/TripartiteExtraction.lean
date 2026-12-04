module

public import TripartitePivot

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

local instance (priority := 10000) tripartiteExtractionAdj (G : SimpleGraph V) (u v : V) :
    Decidable (G.Adj u v) := Classical.propDecidable _

/-- Vertices that have not yet been assigned a block number. -/
def tripartiteRemainder (W : Finset V) (f : V → Option ℕ) : Finset V :=
  W.filter fun v => f v = none

omit [Fintype V] in
private theorem mem_remainder {W : Finset V} {f : V → Option ℕ} {v : V} :
    v ∈ tripartiteRemainder W f ↔ v ∈ W ∧ f v = none := mem_filter

private def adjacentPairs (G : SimpleGraph V) (X Y : Finset V) : Finset (V × V) :=
  (X ×ˢ Y).filter fun p => G.Adj p.1 p.2

private def partitionTarget (G : SimpleGraph V) (X Y : Finset V)
    (f g : V → Option ℕ) : Finset (V × V) :=
  (X ×ˢ Y).filter fun p =>
    (f p.1 = none ∧ g p.2 = none ∧ G.Adj p.1 p.2) ∨
      ∃ j : ℕ, f p.1 = some j ∧ g p.2 = some j

private def pairDifference (P Q : Finset (V × V)) : Finset (V × V) :=
  (P \ Q) ∪ (Q \ P)

/-- Pairs changed to complete equally numbered blocks and preserve the
remaining rectangle. The two coordinates belong to different color classes. -/
def tripartitePairEdits (G : SimpleGraph V) (X Y : Finset V)
    (f g : V → Option ℕ) : Finset (V × V) :=
  pairDifference (adjacentPairs G X Y) (partitionTarget G X Y f g)

private def stepPairs (G : SimpleGraph V) (X Y S T : Finset V) : Finset (V × V) :=
  (X ×ˢ Y).filter fun p =>
    (p.1 ∈ S ∧ p.2 ∈ T ∧ ¬G.Adj p.1 p.2) ∨
    (p.1 ∈ S ∧ p.2 ∉ T ∧ G.Adj p.1 p.2) ∨
    (p.1 ∉ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2)

omit [Fintype V] in
private theorem mem_adjacent_pairs (G : SimpleGraph V) (X Y : Finset V) (p : V × V) :
    p ∈ adjacentPairs G X Y ↔ p ∈ X ×ˢ Y ∧ G.Adj p.1 p.2 := mem_filter

omit [Fintype V] in
private theorem mem_partition_target (G : SimpleGraph V) (X Y : Finset V)
    (f g : V → Option ℕ) (p : V × V) :
    p ∈ partitionTarget G X Y f g ↔ p ∈ X ×ˢ Y ∧
      ((f p.1 = none ∧ g p.2 = none ∧ G.Adj p.1 p.2) ∨
        ∃ j : ℕ, f p.1 = some j ∧ g p.2 = some j) := mem_filter

omit [Fintype V] in
private theorem mem_step_pairs (G : SimpleGraph V) (X Y S T : Finset V) (p : V × V) :
    p ∈ stepPairs G X Y S T ↔ p ∈ X ×ˢ Y ∧
      ((p.1 ∈ S ∧ p.2 ∈ T ∧ ¬G.Adj p.1 p.2) ∨
        (p.1 ∈ S ∧ p.2 ∉ T ∧ G.Adj p.1 p.2) ∨
        (p.1 ∉ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2)) := mem_filter

private def numberBlock (f : V → Option ℕ) (S : Finset V) (q : ℕ) : V → Option ℕ :=
  fun v => if v ∈ S then some q else f v

omit [Fintype V] in
private theorem empty_label_edits (G : SimpleGraph V) (X Y : Finset V) :
    tripartitePairEdits G X Y (fun _ => none) (fun _ => none) = ∅ := by
  ext p
  simp [tripartitePairEdits, pairDifference, adjacentPairs, partitionTarget]

omit [Fintype V] in
private theorem numberBlock_remainder (W S : Finset V) (f : V → Option ℕ) (q : ℕ) :
    tripartiteRemainder W (numberBlock f S q) = tripartiteRemainder W f \ S := by
  ext v
  simp only [mem_remainder, mem_sdiff]
  by_cases h : v ∈ S <;> simp [numberBlock, h]

/-- The assigned labels are below q, and each of the q labels has at
least m vertices on this side. Unassigned vertices may remain. -/
def validTripartiteLabels (W : Finset V) (f : V → Option ℕ) (q m : ℕ) : Prop :=
  (∀ v ∈ W, ∀ j, f v = some j → j < q) ∧
    ∀ j < q, m ≤ (W.filter fun v => f v = some j).card

omit [Fintype V] in
private theorem numberBlock_valid (W S : Finset V) (f : V → Option ℕ) (q m : ℕ)
    (hf : validTripartiteLabels W f q m) (hS : S ⊆ tripartiteRemainder W f) (hm : m ≤ S.card) :
    validTripartiteLabels W (numberBlock f S q) (q + 1) m := by
  have hSW : S ⊆ W := fun v hv => (mem_remainder.mp (hS hv)).1
  constructor
  · intro v hv j hj
    by_cases hs : v ∈ S
    · have h : q = j := by simpa [numberBlock, hs] using hj
      omega
    · have h := hf.1 v hv j (by simpa [numberBlock, hs] using hj)
      omega
  · intro j hj
    by_cases h : j = q
    · subst j
      have he : W.filter (fun v => numberBlock f S q v = some q) = S := by
        ext v
        by_cases hv : v ∈ S
        · simp [numberBlock, hv, hSW hv]
        · constructor
          · intro hm'
            obtain ⟨hvW, hvq⟩ := mem_filter.mp hm'
            have hn := hf.1 v hvW q (by simpa [numberBlock, hv] using hvq)
            exact (Nat.lt_irrefl _ hn).elim
          · exact fun hn => (hv hn).elim
      rwa [he]
    · have hjq : j < q := by omega
      have he : W.filter (fun v => numberBlock f S q v = some j) =
          W.filter (fun v => f v = some j) := by
        ext v
        simp only [mem_filter]
        by_cases hv : v ∈ S
        · have hn := (mem_remainder.mp (hS hv)).2
          simp [numberBlock, hv, hn, Ne.symm h]
        · simp [numberBlock, hv]
      rw [he]
      exact hf.2 j hjq

omit [Fintype V] in
private theorem restriction_change_le (G : SimpleGraph V) (X Y S T : Finset V)
    (f g : V → Option ℕ) (q : ℕ)
    (hf : ∀ u ∈ X, f u ≠ some q) (hg : ∀ v ∈ Y, g v ≠ some q)
    (hS : S ⊆ tripartiteRemainder X f) (hT : T ⊆ tripartiteRemainder Y g) :
    tripartitePairEdits G X Y (numberBlock f S q) (numberBlock g T q) ⊆
      tripartitePairEdits G X Y f g ∪
        stepPairs G (tripartiteRemainder X f) (tripartiteRemainder Y g) S T := by
  rintro ⟨u,v⟩ hm
  simp only [tripartitePairEdits, pairDifference, mem_union, mem_sdiff] at hm ⊢
  have hp : (u,v) ∈ X ×ˢ Y := by
    rcases hm with h | h
    · exact (mem_filter.mp h.1).1
    · exact (mem_filter.mp h.1).1
  obtain ⟨hu, hv⟩ := mem_product.mp hp
  change u ∈ X at hu
  change v ∈ Y at hv
  simp only [mem_adjacent_pairs, mem_partition_target, mem_step_pairs, mem_remainder,
    mem_product] at hm ⊢
  by_cases huS : u ∈ S
  · have huf := (mem_remainder.mp (hS huS)).2
    by_cases hvT : v ∈ T
    · have hvg := (mem_remainder.mp (hT hvT)).2
      simp [numberBlock, hu, hv, huS, hvT, huf, hvg] at hm ⊢
      tauto
    · have hng := hg v hv
      cases hvg : g v with
      | none =>
        simp [numberBlock, hu, hv, huS, hvT, huf, hvg] at hm ⊢
        tauto
      | some j =>
        have hj : j ≠ q := fun h => hng (h ▸ hvg)
        simp [numberBlock, hu, hv, huS, hvT, huf, hvg, hj] at hm ⊢
        tauto
  · by_cases hvT : v ∈ T
    · have hvg := (mem_remainder.mp (hT hvT)).2
      have hnf := hf u hu
      cases huf : f u with
      | none =>
        simp [numberBlock, hu, hv, huS, hvT, huf, hvg] at hm ⊢
        tauto
      | some j =>
        have hj : j ≠ q := fun h => hnf (h ▸ huf)
        simp [numberBlock, hu, hv, huS, hvT, huf, hvg, Ne.symm hj] at hm ⊢
        tauto
    · simp [numberBlock, hu, hv, huS, hvT] at hm ⊢
      tauto

omit [Fintype V] in
private theorem stepPairs_card_le_rows (G : SimpleGraph V) (X Y S T : Finset V) :
    (stepPairs G X Y S T).card ≤ ∑ u ∈ X, (tripartiteBlockRowEdits G S Y T u).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun p : V × V => (⟨p.1,p.2⟩ : Σ _ : V, V))
  · rintro ⟨u,v⟩ hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    refine mem_sigma.mpr ⟨hu, ?_⟩
    by_cases hs : u ∈ S <;> by_cases ht : v ∈ T <;>
      simp [tripartiteBlockRowEdits, neighborhoodIn, hs, ht, hv] at h ⊢
    all_goals tauto
  · rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ h
    exact Prod.ext (congrArg Sigma.fst h) (congrArg (fun p : Σ _ : V, V => p.2) h)

omit [Fintype V] in
private theorem pivot_step_pairs (G : SimpleGraph V) (B C : Finset V) (x : V) :
    stepPairs G B C (neighborhoodIn G B x) (neighborhoodIn G C x) =
      tripartitePivotEdits G B C x := by
  ext p
  by_cases hb : p.1 ∈ B <;> by_cases hc : p.2 ∈ C <;>
    simp [stepPairs, tripartitePivotEdits, neighborhoodIn, hb, hc]

/-- Total number of changes in the three ordered cross-color rectangles. -/
def tripartiteEditCount (G : SimpleGraph V) (A B C : Finset V)
    (f g h : V → Option ℕ) : ℕ :=
  (tripartitePairEdits G A B f g).card + (tripartitePairEdits G A C f h).card +
    (tripartitePairEdits G B C g h).card

omit [Fintype V] in
private theorem adjacentPairs_rows (G : SimpleGraph V) (X Y : Finset V) :
    (adjacentPairs G X Y).card = ∑ u ∈ X, (neighborhoodIn G Y u).card := by
  calc
    _ = ∑ p ∈ X ×ˢ Y, if G.Adj p.1 p.2 then (1 : ℕ) else 0 :=
      (sum_boole (fun p : V × V => G.Adj p.1 p.2) (X ×ˢ Y)).symm
    _ = ∑ u ∈ X, ∑ v ∈ Y, if G.Adj u v then (1 : ℕ) else 0 := by rw [sum_product]
    _ = _ := sum_congr rfl fun u _ => sum_boole (G.Adj u) Y

omit [Fintype V] in
private theorem adjacentPairs_cols (G : SimpleGraph V) (X Y : Finset V) :
    (adjacentPairs G X Y).card = ∑ v ∈ Y, (neighborhoodIn G X v).card := by
  calc
    _ = ∑ u ∈ X, (neighborhoodIn G Y u).card := adjacentPairs_rows G X Y
    _ = ∑ u ∈ X, ∑ v ∈ Y, if G.Adj u v then (1 : ℕ) else 0 :=
      sum_congr rfl (fun u _ => (sum_boole (G.Adj u) Y).symm)
    _ = ∑ v ∈ Y, ∑ u ∈ X, if G.Adj u v then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v _
      simp only [G.adj_comm _ v, sum_boole, neighborhoodIn, Nat.cast_id]

omit [Fintype V] in
private theorem crossingPairs_le (G : SimpleGraph V) (X Y S T : Finset V)
    (f g : V → Option ℕ) (hS : S ⊆ X) (hT : T ⊆ Y)
    (h : ∀ u ∈ S, ∀ v ∈ T,
      (f u = none ∧ g v ≠ none) ∨ (f u ≠ none ∧ g v = none)) :
    (adjacentPairs G S T).card ≤ (tripartitePairEdits G X Y f g).card := by
  apply card_le_card
  rintro ⟨u,v⟩ hp
  obtain ⟨hp, ha⟩ := mem_filter.mp hp
  obtain ⟨hu, hv⟩ := mem_product.mp hp
  apply mem_union_left
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hS hu, hT hv⟩, ha⟩, ?_⟩
  intro hp
  have hh := (mem_filter.mp hp).2
  rcases h u hu v hv with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂] at hh

omit [Fintype V] in
private theorem count_step_edits (G : SimpleGraph V) (A B C S T W : Finset V)
    (f g h : V → Option ℕ) (q m : ℕ)
    (hf : validTripartiteLabels A f q m) (hg : validTripartiteLabels B g q m)
    (hh : validTripartiteLabels C h q m)
    (hS : S ⊆ tripartiteRemainder A f) (hT : T ⊆ tripartiteRemainder B g)
    (hW : W ⊆ tripartiteRemainder C h) :
    tripartiteEditCount G A B C (numberBlock f S q) (numberBlock g T q) (numberBlock h W q) ≤
      tripartiteEditCount G A B C f g h +
        (stepPairs G (tripartiteRemainder A f) (tripartiteRemainder B g) S T).card +
        (stepPairs G (tripartiteRemainder A f) (tripartiteRemainder C h) S W).card +
        (stepPairs G (tripartiteRemainder B g) (tripartiteRemainder C h) T W).card := by
  have han (v : V) (hv : v ∈ A) : f v ≠ some q := fun h => Nat.lt_irrefl _ (hf.1 v hv q h)
  have hbn (v : V) (hv : v ∈ B) : g v ≠ some q := fun h => Nat.lt_irrefl _ (hg.1 v hv q h)
  have hcn (v : V) (hv : v ∈ C) : h v ≠ some q := fun h => Nat.lt_irrefl _ (hh.1 v hv q h)
  have h₁ := (card_le_card (restriction_change_le G A B S T f g q han hbn hS hT)).trans (card_union_le _ _)
  have h₂ := (card_le_card (restriction_change_le G A C S W f h q han hcn hS hW)).trans (card_union_le _ _)
  have h₃ := (card_le_card (restriction_change_le G B C T W g h q hbn hcn hT hW)).trans (card_union_le _ _)
  unfold tripartiteEditCount
  omega

omit [Fintype V] in
private theorem reattach_pair_edits (G : SimpleGraph V) (X Y : Finset V)
    (f g : V → Option ℕ) :
    (tripartitePairEdits G X Y (numberBlock f (tripartiteRemainder X f) 0)
        (numberBlock g (tripartiteRemainder Y g) 0)).card ≤
      (tripartitePairEdits G X Y f g).card +
        (tripartiteRemainder X f).card * Y.card + X.card * (tripartiteRemainder Y g).card := by
  let S := tripartiteRemainder X f
  let T := tripartiteRemainder Y g
  have hsub : tripartitePairEdits G X Y (numberBlock f S 0) (numberBlock g T 0) ⊆
      (tripartitePairEdits G X Y f g ∪ (S ×ˢ Y)) ∪ (X ×ˢ T) := by
    rintro ⟨u,v⟩ hp
    simp only [tripartitePairEdits, pairDifference, mem_union, mem_sdiff] at hp
    have huv : (u,v) ∈ X ×ˢ Y := by
      rcases hp with h | h
      · exact (mem_filter.mp h.1).1
      · exact (mem_filter.mp h.1).1
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    by_cases hs : u ∈ S
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hs,hv⟩))
    by_cases ht : v ∈ T
    · exact mem_union_right _ (mem_product.mpr ⟨hu,ht⟩)
    exact mem_union_left _ (mem_union_left _ (by
      have he : (u,v) ∈ partitionTarget G X Y (numberBlock f S 0) (numberBlock g T 0) ↔
          (u,v) ∈ partitionTarget G X Y f g := by
        simp only [mem_partition_target]
        simp [numberBlock, hs, ht]
      simpa only [tripartitePairEdits, pairDifference, mem_union, mem_sdiff, he] using hp))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  exact h.trans (by
    rw [card_product, ← card_product (s := S) (t := Y)]
    exact Nat.add_le_add_right (card_union_le _ _) _)

omit [Fintype V] in
private theorem reattach_valid (W : Finset V) (f : V → Option ℕ) (q m : ℕ)
    (hq : 0 < q) (hf : validTripartiteLabels W f q m) :
    validTripartiteLabels W (numberBlock f (tripartiteRemainder W f) 0) q m := by
  constructor
  · intro v hv j hj
    by_cases hs : v ∈ tripartiteRemainder W f
    · have hzero : 0 = j := by simpa [numberBlock, hs] using hj
      omega
    · exact hf.1 v hv j (by simpa [numberBlock, hs] using hj)
  · intro j hj
    refine (hf.2 j hj).trans (card_le_card ?_)
    intro v hv
    obtain ⟨hv, he⟩ := mem_filter.mp hv
    have hn : v ∉ tripartiteRemainder W f := by simp [mem_remainder, he]
    exact mem_filter.mpr ⟨hv, by simpa [numberBlock, hn] using he⟩

omit [Fintype V] in
private theorem rows_to_assigned_le (G : SimpleGraph V) (X Y S : Finset V)
    (f g : V → Option ℕ) (hS : S ⊆ tripartiteRemainder X f) :
    (∑ u ∈ S, (neighborhoodIn G (Y \ tripartiteRemainder Y g) u).card) ≤
      (tripartitePairEdits G X Y f g).card := by
  rw [← adjacentPairs_rows]
  apply crossingPairs_le G X Y S (Y \ tripartiteRemainder Y g) f g
    (fun u hu => (mem_remainder.mp (hS hu)).1) sdiff_subset
  intro u hu v hv
  obtain ⟨hvY, hvR⟩ := mem_sdiff.mp hv
  exact Or.inl ⟨(mem_remainder.mp (hS hu)).2, fun h => hvR (mem_remainder.mpr ⟨hvY,h⟩)⟩

omit [Fintype V] in
private theorem cols_to_assigned_le (G : SimpleGraph V) (X Y T : Finset V)
    (f g : V → Option ℕ) (hT : T ⊆ tripartiteRemainder Y g) :
    (∑ v ∈ T, (neighborhoodIn G (X \ tripartiteRemainder X f) v).card) ≤
      (tripartitePairEdits G X Y f g).card := by
  rw [← adjacentPairs_cols]
  apply crossingPairs_le G X Y (X \ tripartiteRemainder X f) T f g sdiff_subset
    (fun v hv => (mem_remainder.mp (hT hv)).1)
  intro u hu v hv
  obtain ⟨huX, huR⟩ := mem_sdiff.mp hu
  exact Or.inr ⟨fun h => huR (mem_remainder.mpr ⟨huX,h⟩), (mem_remainder.mp (hT hv)).2⟩

omit [Fintype V] in
private theorem remainder_no_labels (W : Finset V) (f : V → Option ℕ) (m : ℕ)
    (h : validTripartiteLabels W f 0 m) : tripartiteRemainder W f = W := by
  ext u
  refine ⟨fun hu => (mem_remainder.mp hu).1, fun hu => mem_remainder.mpr ⟨hu, ?_⟩⟩
  cases he : f u with
  | none => rfl
  | some j => exact (Nat.not_lt_zero _ (h.1 u hu j he)).elim

/-- The three synchronized partial partitions and their common edit budget
at termination. The three remainders are read directly from the labels. -/
structure TripartiteExtractionResult (G : SimpleGraph V) (A B C : Finset V)
    (m gap d K : ℕ) where
  q : ℕ
  a : V → Option ℕ
  b : V → Option ℕ
  c : V → Option ℕ
  q_pos : 0 < q
  a_valid : validTripartiteLabels A a q m
  b_valid : validTripartiteLabels B b q m
  c_valid : validTripartiteLabels C c q m
  block_count : q * m ≤ A.card
  edits : tripartiteEditCount G A B C a b c ≤ q * K
  remainingA : (tripartiteRemainder A a).card * gap ≤ q * K
  remainingB : (tripartiteRemainder B b).card * d ≤
    (tripartiteRemainder B b).card * (tripartiteRemainder A a).card + q * K
  remainingC : (tripartiteRemainder C c).card * d ≤
    (tripartiteRemainder C c).card * (tripartiteRemainder A a).card + q * K

set_option maxHeartbeats 2200000 in
/-- Iterate the certified tripartite step. The uniform size condition
allows the cumulative crossings to be charged when selecting the third side. -/
theorem capped_tripartite_extraction (H : Complex V) (c : V → Fin 4)
    (A₀ B₀ C₀ : Finset V) (hA₀ : A₀.Nonempty)
    (hA : ∀ x ∈ A₀, c x = 1) (hB : ∀ y ∈ B₀, c y = 2) (hC : ∀ z ∈ C₀, c z = 3)
    (m gap d L K Q : ℕ) (hm : 0 < m)
    (hAB : ∀ x ∈ A₀, m + gap ≤ (neighborhoodIn H.graphᶜ B₀ x).card)
    (hAC : ∀ x ∈ A₀, m + gap ≤ (neighborhoodIn H.graphᶜ C₀ x).card)
    (hBA : ∀ y ∈ B₀, d ≤ (neighborhoodIn H.graphᶜ A₀ y).card)
    (hCA : ∀ z ∈ C₀, d ≤ (neighborhoodIn H.graphᶜ A₀ z).card)
    (hL : ∀ x ∈ A₀, (rootedLeeViolations H c x).card ≤ L)
    (τ : ℚ) (hτ₀ : 0 ≤ τ) (hτ : τ < 1 / 4)
    (hdense : 2 * (L : ℚ) ≤ τ * ((m : ℚ) * m))
    (hcost : (L : ℚ) + 4 * τ * A₀.card * ((B₀.card : ℚ) + C₀.card) ≤ K)
    (hQ : A₀.card < (Q+1) * m)
    (hthird : (m : ℚ) + 2 * τ * A₀.card + ((Q*K : ℕ) : ℚ) / m ≤ d) :
    Nonempty (TripartiteExtractionResult H.graphᶜ A₀ B₀ C₀ m gap d K) := by
  let G := H.graphᶜ
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  suffices step : ∀ (A : Finset V) (q : ℕ) (a b e : V → Option ℕ),
      A = tripartiteRemainder A₀ a →
      validTripartiteLabels A₀ a q m → validTripartiteLabels B₀ b q m →
      validTripartiteLabels C₀ e q m →
      q * m + A.card ≤ A₀.card →
      tripartiteEditCount G A₀ B₀ C₀ a b e ≤ q * K →
      Nonempty (TripartiteExtractionResult G A₀ B₀ C₀ m gap d K) by
    apply step A₀ 0 (fun _ => none) (fun _ => none) (fun _ => none)
    · simp [tripartiteRemainder]
    · simp [validTripartiteLabels]
    · simp [validTripartiteLabels]
    · simp [validTripartiteLabels]
    · simp
    · simp [tripartiteEditCount, empty_label_edits]
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro q a b e hAr ha hb he hcount hedit
    let B := tripartiteRemainder B₀ b
    let C := tripartiteRemainder C₀ e
    have hAin : A ⊆ A₀ := fun v hv => (mem_remainder.mp (hAr ▸ hv)).1
    have hBin : B ⊆ B₀ := filter_subset _ _
    have hCin : C ⊆ C₀ := filter_subset _ _
    have hABcross := rows_to_assigned_le G A₀ B₀ A a b (by rw [hAr])
    have hACcross := rows_to_assigned_le G A₀ C₀ A a e (by rw [hAr])
    have hBAcross := cols_to_assigned_le G A₀ B₀ B a b Subset.rfl
    have hCAcross := cols_to_assigned_le G A₀ C₀ C a e Subset.rfl
    by_cases hp : ∃ x ∈ A, m ≤ (neighborhoodIn G B x).card ∧ m ≤ (neighborhoodIn G C x).card
    · obtain ⟨x, hx, hs, ht⟩ := hp
      let S := neighborhoodIn G B x
      let T := neighborhoodIn G C x
      let W := A.filter fun y => S.card < 2 * (neighborhoodIn G S y).card
      have hSB : S ⊆ B := filter_subset _ _
      have hTC : T ⊆ C := filter_subset _ _
      have hWA : W ⊆ A := filter_subset _ _
      have hsne : S.Nonempty := card_pos.mp (hm.trans_le hs)
      have htne : T.Nonempty := card_pos.mp (hm.trans_le ht)
      have hmS : (m : ℚ) ≤ S.card := by exact_mod_cast hs
      have hmT : (m : ℚ) ≤ T.card := by exact_mod_cast ht
      have hrect : 2 * (L : ℚ) ≤ τ * ((S.card : ℚ) * T.card) :=
        hdense.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hmS hmT hm'.le (Nat.cast_nonneg _)) hτ₀)
      have hstep := tripartite_block_step H c A B C x hx
        (fun v hv => hA v (hAin hv)) (fun v hv => hB v (hBin hv)) (fun v hv => hC v (hCin hv))
        L (fun v hv => hL v (hAin hv)) τ hτ hsne htne hrect
      have hq : q ≤ Q := by
        by_contra h
        have hmul := Nat.mul_le_mul_right m (show Q+1 ≤ q by omega)
        omega
      have hprev : (∑ v ∈ S, (neighborhoodIn G (A₀ \ A) v).card) ≤ Q*K := by
        rw [hAr]
        have hc := cols_to_assigned_le G A₀ B₀ S a b hSB
        unfold tripartiteEditCount at hedit
        exact hc.trans (by
          have h := Nat.mul_le_mul_right K hq
          omega)
      have hPA : Disjoint (A₀ \ A) A := Finset.disjoint_left.mpr fun _ hu hv =>
        (mem_sdiff.mp hu).2 hv
      have hjoin : (A₀ \ A) ∪ A = A₀ := by rw [union_comm, union_sdiff_of_subset hAin]
      have hWsize := tripartite_third_side_size H c A (A₀ \ A) B C x hx
        (fun v hv => hA v (hAin hv)) (fun v hv => hB v (hBin hv)) (fun v hv => hC v (hCin hv))
        hPA d (Q*K) L (fun v hv => hL v (hAin hv)) τ hτ hsne htne hrect
        (fun v hv => by simpa [hjoin] using hBA v (hBin (hSB hv))) hprev
      have hmW : m ≤ W.card := by
        have hArat : (A.card : ℚ) ≤ A₀.card := by exact_mod_cast card_le_card hAin
        have hbudgetS : ((Q*K : ℕ) : ℚ) ≤ ((Q*K : ℕ) : ℚ) / m * S.card := by
          calc
            _ = ((Q*K : ℕ) : ℚ) / m * m := (div_mul_cancel₀ _ hm'.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hmS (by positivity)
        have hrows := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hArat (by positivity : 0 ≤ 2*τ)) (Nat.cast_nonneg (α := ℚ) S.card)
        have hthird' := mul_le_mul_of_nonneg_right hthird (Nat.cast_nonneg (α := ℚ) S.card)
        have hr : (m : ℚ) ≤ W.card := by
          refine le_of_mul_le_mul_right ?_ (hm'.trans_le hmS)
          linarith only [hWsize, hbudgetS, hrows, hthird']
        exact_mod_cast hr
      have hlocal :
          (stepPairs G A B W S).card + (stepPairs G A C W T).card +
            (stepPairs G B C S T).card ≤ K := by
        have hrowB : ((stepPairs G A B W S).card : ℚ) ≤
            ∑ y ∈ A, ((tripartiteBlockRowEdits G W B S y).card : ℚ) := by
          exact_mod_cast stepPairs_card_le_rows G A B W S
        have hrowC : ((stepPairs G A C W T).card : ℚ) ≤
            ∑ y ∈ A, ((tripartiteBlockRowEdits G W C T y).card : ℚ) := by
          exact_mod_cast stepPairs_card_le_rows G A C W T
        have hBC : stepPairs G B C S T = tripartitePivotEdits G B C x := pivot_step_pairs G B C x
        have hbc := hstep.2
        rw [sum_add_distrib] at hbc
        have ha' : (A.card : ℚ) ≤ A₀.card := by exact_mod_cast card_le_card hAin
        have hb' : (S.card : ℚ) ≤ B₀.card := by exact_mod_cast card_le_card (hSB.trans hBin)
        have hc' : (T.card : ℚ) ≤ C₀.card := by exact_mod_cast card_le_card (hTC.trans hCin)
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul ha' (add_le_add hb' hc') (by positivity) (by positivity)) (by positivity : 0 ≤ 4*τ)
        have hr : ((stepPairs G A B W S).card : ℚ) + ((stepPairs G A C W T).card : ℚ) +
            ((stepPairs G B C S T).card : ℚ) ≤ K := by
          rw [hBC]
          linarith only [hrowB, hrowC, hbc, hmul, hcost]
        exact_mod_cast hr
      have hlt : A \ W ⊂ A := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset, fun eq => (mem_sdiff.mp (eq.symm ▸ hx)).2 hstep.1⟩
      have hWrem : W ⊆ tripartiteRemainder A₀ a := hAr ▸ hWA
      apply ih (A \ W) hlt (q+1) (numberBlock a W q) (numberBlock b S q) (numberBlock e T q)
      · rw [numberBlock_remainder, ← hAr]
      · exact numberBlock_valid A₀ W a q m ha hWrem hmW
      · exact numberBlock_valid B₀ S b q m hb hSB hs
      · exact numberBlock_valid C₀ T e q m he hTC ht
      · rw [Nat.add_mul, one_mul]
        have h := card_sdiff_add_card_eq_card hWA
        omega
      · have ht := count_step_edits G A₀ B₀ C₀ W S T a b e q m ha hb he hWrem hSB hTC
        rw [← hAr] at ht
        change _ ≤ tripartiteEditCount G A₀ B₀ C₀ a b e +
          (stepPairs G A B W S).card + (stepPairs G A C W T).card + (stepPairs G B C S T).card at ht
        rw [Nat.add_mul, one_mul]
        omega
    · have hstop (x : V) (hx : x ∈ A) :
          (neighborhoodIn G B x).card < m ∨ (neighborhoodIn G C x).card < m := by
        by_cases h : m ≤ (neighborhoodIn G B x).card
        · exact Or.inr (lt_of_not_ge (fun h' => hp ⟨x,hx,h,h'⟩))
        · exact Or.inl (lt_of_not_ge h)
      have hq : 0 < q := by
        by_contra hn
        have hz : q = 0 := by omega
        subst q
        have hAA : A = A₀ := hAr.trans (remainder_no_labels A₀ a m ha)
        have hBB : B = B₀ := remainder_no_labels B₀ b m hb
        have hCC : C = C₀ := remainder_no_labels C₀ e m he
        obtain ⟨x,hx⟩ := hA₀
        have hs := hstop x (hAA.symm ▸ hx)
        rw [hBB,hCC] at hs
        have h₁ : m ≤ (neighborhoodIn G B₀ x).card :=
          (Nat.le_add_right m gap).trans (hAB x hx)
        have h₂ : m ≤ (neighborhoodIn G C₀ x).card :=
          (Nat.le_add_right m gap).trans (hAC x hx)
        exact hs.elim (fun h => (not_le_of_gt h) h₁) (fun h => (not_le_of_gt h) h₂)
      obtain ⟨hrestA, hrestB, hrestC⟩ := tripartite_stopping_bounds G A B C A₀ B₀ C₀
        hAin hBin hCin m gap d (fun v hv => hAB v (hAin hv)) (fun v hv => hAC v (hAin hv))
        (fun v hv => hBA v (hBin hv)) (fun v hv => hCA v (hCin hv)) hstop
      refine ⟨⟨q,a,b,e,hq,ha,hb,he, (Nat.le_add_right _ _).trans hcount, hedit, ?_, ?_, ?_⟩⟩
      · rw [← hAr]
        change (∑ v ∈ A, (neighborhoodIn G (B₀ \ B) v).card) ≤ _ at hABcross
        change (∑ v ∈ A, (neighborhoodIn G (C₀ \ C) v).card) ≤ _ at hACcross
        unfold tripartiteEditCount at hedit
        omega
      · rw [← hAr]
        change B.card * d ≤ B.card * A.card + q*K
        change (∑ v ∈ B, (neighborhoodIn G (A₀ \ tripartiteRemainder A₀ a) v).card) ≤ _ at hBAcross
        rw [← hAr] at hBAcross
        unfold tripartiteEditCount at hedit
        omega
      · rw [← hAr]
        change C.card * d ≤ C.card * A.card + q*K
        change (∑ v ∈ C, (neighborhoodIn G (A₀ \ tripartiteRemainder A₀ a) v).card) ≤ _ at hCAcross
        rw [← hAr] at hCAcross
        unfold tripartiteEditCount at hedit
        omega

/-- Assign the three remainders to block zero. This preserves all existing
assignments and counts changes only on pairs incident with a remainder. -/
theorem TripartiteExtractionResult.reattach {G : SimpleGraph V} {A B C : Finset V}
    {m gap d K : ℕ} (r : TripartiteExtractionResult G A B C m gap d K) :
    let RA := tripartiteRemainder A r.a
    let RB := tripartiteRemainder B r.b
    let RC := tripartiteRemainder C r.c
    ∃ a b c : V → Option ℕ,
      validTripartiteLabels A a r.q m ∧ validTripartiteLabels B b r.q m ∧
      validTripartiteLabels C c r.q m ∧
      tripartiteRemainder A a = ∅ ∧ tripartiteRemainder B b = ∅ ∧ tripartiteRemainder C c = ∅ ∧
      (∀ v ∉ RA, a v = r.a v) ∧ (∀ v ∉ RB, b v = r.b v) ∧ (∀ v ∉ RC, c v = r.c v) ∧
      tripartiteEditCount G A B C a b c ≤ r.q*K +
        RA.card * (B.card + C.card) + RB.card * (A.card + C.card) + RC.card * (A.card + B.card) := by
  intro RA RB RC
  let a := numberBlock r.a RA 0
  let b := numberBlock r.b RB 0
  let c := numberBlock r.c RC 0
  refine ⟨a,b,c, reattach_valid A r.a r.q m r.q_pos r.a_valid,
    reattach_valid B r.b r.q m r.q_pos r.b_valid,
    reattach_valid C r.c r.q m r.q_pos r.c_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show a = numberBlock r.a RA 0 from rfl, numberBlock_remainder]
    exact sdiff_self
  · rw [show b = numberBlock r.b RB 0 from rfl, numberBlock_remainder]
    exact sdiff_self
  · rw [show c = numberBlock r.c RC 0 from rfl, numberBlock_remainder]
    exact sdiff_self
  · intro v hv
    simp [a, numberBlock, hv]
  · intro v hv
    simp [b, numberBlock, hv]
  · intro v hv
    simp [c, numberBlock, hv]
  · have hab := reattach_pair_edits G A B r.a r.b
    have hac := reattach_pair_edits G A C r.a r.c
    have hbc := reattach_pair_edits G B C r.b r.c
    have he := r.edits
    change (tripartitePairEdits G A B a b).card ≤
      (tripartitePairEdits G A B r.a r.b).card + RA.card * B.card + A.card * RB.card at hab
    change (tripartitePairEdits G A C a c).card ≤
      (tripartitePairEdits G A C r.a r.c).card + RA.card * C.card + A.card * RC.card at hac
    change (tripartitePairEdits G B C b c).card ≤
      (tripartitePairEdits G B C r.b r.c).card + RB.card * C.card + B.card * RC.card at hbc
    unfold tripartiteEditCount at he ⊢
    simp only [Nat.mul_add]
    simp only [Nat.mul_comm] at hab hac hbc he ⊢
    omega

omit [Fintype V] in
/-- Once all vertices are assigned, the target contains exactly the pairs
whose endpoints have the same block number. -/
theorem mem_completed_tripartite_edits (G : SimpleGraph V) (X Y : Finset V)
    (f g : V → Option ℕ) (hX : tripartiteRemainder X f = ∅)
    (u v : V) (hu : u ∈ X) (hv : v ∈ Y) :
    (u,v) ∈ tripartitePairEdits G X Y f g ↔
      (G.Adj u v ∧ ¬(∃ j, f u = some j ∧ g v = some j)) ∨
      (¬G.Adj u v ∧ ∃ j, f u = some j ∧ g v = some j) := by
  have hn : f u ≠ none := fun h => notMem_empty _ (hX ▸ mem_remainder.mpr ⟨hu,h⟩)
  simp only [tripartitePairEdits, pairDifference, mem_union, mem_sdiff, mem_partition_target,
    mem_adjacent_pairs, mem_product, hu, hv, hn, true_and, false_and, false_or]
  tauto

#print axioms capped_tripartite_extraction
#print axioms TripartiteExtractionResult.reattach
#print axioms mem_completed_tripartite_edits

end
end DLP.PaperC
