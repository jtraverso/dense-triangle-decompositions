module

public import ZeroPositiveBlocks
public import BlockAgreement

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

local instance (priority := 10000) tripartiteClassicalAdj (G : SimpleGraph V) (u v : V) :
    Decidable (G.Adj u v) := Classical.propDecidable _

/-- Pairs to add inside the two pivot neighborhoods or to remove between
one of the pivot neighborhoods and the opposite residual complement.
Pairs with neither endpoint in a pivot neighborhood are left in place. -/
def tripartitePivotEdits (G : SimpleGraph V) (B C : Finset V) (x : V) : Finset (V × V) :=
  (B ×ˢ C).filter fun p =>
    (G.Adj x p.1 ∧ G.Adj x p.2 ∧ ¬G.Adj p.1 p.2) ∨
    (G.Adj x p.1 ∧ ¬G.Adj x p.2 ∧ G.Adj p.1 p.2) ∨
    (¬G.Adj x p.1 ∧ G.Adj x p.2 ∧ G.Adj p.1 p.2)

private theorem one_present_pair_card (G : SimpleGraph V) {u v w : V}
    (h : G.Adj u v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : ¬G.Adj u w) (hv : ¬G.Adj v w) :
    (presentTripleEdges G ({u,v,w} : Finset V)).card = 1 := by
  have he : presentTripleEdges G ({u,v,w} : Finset V) = {s(u,v)} := by
    ext e
    rw [mem_presentTripleEdges, Trades.triEdges_triple h.ne huw hvw]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨he, hg⟩
      rcases he with rfl | rfl | rfl
      · rfl
      · exact False.elim (hu (G.mem_edgeSet.mp (mem_edgeFinset.mp hg)))
      · exact False.elim (hv (G.mem_edgeSet.mp (mem_edgeFinset.mp hg)))
    · rintro rfl
      exact ⟨Or.inl rfl, mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)⟩
  rw [he, card_singleton]

omit [Fintype V] in
private theorem adj_of_no_missing (G : SimpleGraph V) {a b : V}
    (hne : a ≠ b) (h : ¬(Gᶜ).Adj a b) : G.Adj a b := by
  by_contra hn
  exact h ((compl_adj G _ _).mpr ⟨hne, hn⟩)

/-- A pivot edit has a distinct \(123\) witness through the pivot. -/
theorem tripartite_pivot_edits_le (H : Complex V) (c : V → Fin 4)
    (B C : Finset V) (x : V) (hx : c x = 1)
    (hB : ∀ v ∈ B, c v = 2) (hC : ∀ v ∈ C, c v = 3) :
    (tripartitePivotEdits H.graphᶜ B C x).card ≤ (rootedLeeViolations H c x).card := by
  let f (p : V × V) : Finset V := {x,p.1,p.2}
  have hxv (v : V) (hv : v ∈ B) : x ≠ v := by
    intro he
    exact (by decide : (1 : Fin 4) ≠ 2) ((hx.symm.trans (congrArg c he)).trans (hB v hv))
  have hxw (w : V) (hw : w ∈ C) : x ≠ w := by
    intro he
    exact (by decide : (1 : Fin 4) ≠ 3) ((hx.symm.trans (congrArg c he)).trans (hC w hw))
  have hvw (v w : V) (hv : v ∈ B) (hw : w ∈ C) : v ≠ w := by
    intro he
    exact (by decide : (2 : Fin 4) ≠ 3) (((hB v hv).symm.trans (congrArg c he)).trans (hC w hw))
  apply card_le_card_of_injOn f
  · rintro ⟨v,w⟩ hp
    obtain ⟨hvw', h⟩ := mem_filter.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvw'
    have hn₁ := hxv v hv
    have hn₂ := hxw w hw
    have hn₃ := hvw v w hv hw
    have hsum : color (c x) + color (c v) + color (c w) = 0 := by
      rw [hx, hB v hv, hC w hw]
      decide
    have hone : (presentTripleEdges H.graph ({x,v,w} : Finset V)).card = 1 := by
      rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · have hp' : ({x,v,w} : Finset V) = {v,w,x} := by
          ext z
          simp only [mem_insert, mem_singleton]
          tauto
        rw [hp']
        exact one_present_pair_card H.graph (adj_of_no_missing H.graph hn₃ h₃) hn₁.symm hn₂.symm
          (fun h => ((compl_adj H.graph _ _).mp h₁).2 h.symm)
          (fun h => ((compl_adj H.graph _ _).mp h₂).2 h.symm)
      · have hp' : ({x,v,w} : Finset V) = {x,w,v} := by
          ext z
          simp only [mem_insert, mem_singleton]
          tauto
        rw [hp']
        exact one_present_pair_card H.graph (adj_of_no_missing H.graph hn₂ h₂) hn₁ hn₃.symm
          ((compl_adj H.graph _ _).mp h₁).2
          (fun h => ((compl_adj H.graph _ _).mp h₃).2 h.symm)
      · exact one_present_pair_card H.graph (adj_of_no_missing H.graph hn₁ h₁) hn₂ hn₃
          ((compl_adj H.graph _ _).mp h₂).2 ((compl_adj H.graph _ _).mp h₃).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, card_triple_eq_three_iff.mpr ⟨hn₁, hn₂, hn₃⟩⟩, ?_, hone⟩, ?_⟩
    · simpa [f, sum_insert, hn₁, hn₂, hn₃, add_assoc] using hsum
    · exact mem_insert_self _ _
  · rintro ⟨v,w⟩ hp ⟨v',w'⟩ hq he
    obtain ⟨hv, hw⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hv', hw'⟩ := mem_product.mp (mem_filter.mp hq).1
    have hvIn : v ∈ f (v',w') := he ▸ (by simp [f] : v ∈ f (v,w))
    have hwIn : w ∈ f (v',w') := he ▸ (by simp [f] : w ∈ f (v,w))
    change v ∈ ({x,v',w'} : Finset V) at hvIn
    change w ∈ ({x,v',w'} : Finset V) at hwIn
    simp only [mem_insert, mem_singleton] at hvIn hwIn
    exact Prod.ext ((hvIn.resolve_left (hxv v hv).symm).resolve_right (hvw v w' hv hw'))
      ((hwIn.resolve_left (hxw w hw).symm).resolve_left (hvw v' w hv' hw).symm)

/-- Nonedges inside the two pivot neighborhoods are charged to the pivot's
rooted violations. -/
theorem tripartite_pivot_absent_le (H : Complex V) (c : V → Fin 4)
    (B C : Finset V) (x : V) (hx : c x = 1)
    (hB : ∀ v ∈ B, c v = 2) (hC : ∀ v ∈ C, c v = 3) :
    let G := H.graphᶜ
    let S := neighborhoodIn G B x
    let T := neighborhoodIn G C x
    (((S ×ˢ T).filter fun p => ¬G.Adj p.1 p.2).card) ≤
      (rootedLeeViolations H c x).card := by
  intro G S T
  refine (card_le_card ?_).trans (tripartite_pivot_edits_le H c B C x hx hB hC)
  intro p hp
  obtain ⟨hp, ha⟩ := mem_filter.mp hp
  obtain ⟨hs, ht⟩ := mem_product.mp hp
  obtain ⟨hv, hxs⟩ := mem_filter.mp hs
  obtain ⟨hw, hxt⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩, Or.inl ⟨hxs,hxt,ha⟩⟩

/-- A row with exactly one missing neighbor on a pair in an opposite
rectangle contributes a violation unless that pair is already absent. -/
theorem tripartite_row_split_le (H : Complex V) (c : V → Fin 4)
    (B C : Finset V) (y : V) (hy : c y = 1)
    (hB : ∀ v ∈ B, c v = 2) (hC : ∀ v ∈ C, c v = 3) :
    let G := H.graphᶜ
    let S := neighborhoodIn G B y
    let T := neighborhoodIn G C y
    S.card * (C \ T).card + (B \ S).card * T.card ≤
      (rootedLeeViolations H c y).card +
        (((B ×ˢ C).filter fun p => ¬G.Adj p.1 p.2).card) := by
  intro G S T
  let J := (S ×ˢ (C \ T)) ∪ ((B \ S) ×ˢ T)
  let K := (B ×ˢ C).filter fun p => ¬G.Adj p.1 p.2
  have hd : Disjoint (S ×ˢ (C \ T)) ((B \ S) ×ˢ T) :=
    Finset.disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (mem_product.mp hq).1).2 (mem_product.mp hp).1
  have hJ : J ⊆ tripartitePivotEdits G B C y ∪ K := by
    intro p hp
    by_cases h : G.Adj p.1 p.2
    · apply mem_union_left
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨hs, ht⟩ := mem_product.mp hp
        obtain ⟨hv, hys⟩ := mem_filter.mp hs
        obtain ⟨hw, hn⟩ := mem_sdiff.mp ht
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,
          Or.inr (Or.inl ⟨hys, fun hyt => hn (mem_filter.mpr ⟨hw,hyt⟩), h⟩)⟩
      · obtain ⟨hs, ht⟩ := mem_product.mp hp
        obtain ⟨hv, hn⟩ := mem_sdiff.mp hs
        obtain ⟨hw, hyt⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hv,hw⟩,
          Or.inr (Or.inr ⟨fun hys => hn (mem_filter.mpr ⟨hv,hys⟩), hyt, h⟩)⟩
    · apply mem_union_right
      refine mem_filter.mpr ⟨?_, h⟩
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨hs, ht⟩ := mem_product.mp hp
        exact mem_product.mpr ⟨(mem_filter.mp hs).1,(mem_sdiff.mp ht).1⟩
      · obtain ⟨hs, ht⟩ := mem_product.mp hp
        exact mem_product.mpr ⟨(mem_sdiff.mp hs).1,(mem_filter.mp ht).1⟩
  rw [← card_product, ← card_product, ← card_union_of_disjoint hd]
  exact ((card_le_card hJ).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (tripartite_pivot_edits_le H c B C y hy hB hC) _)

set_option maxHeartbeats 650000 in
/-- The two pivot neighborhoods provide a dense rectangle. Applying the
row split estimate there gives the finite criterion for the third side. -/
theorem tripartite_pivot_row_agreement (H : Complex V) (c : V → Fin 4)
    (B C : Finset V) (x y : V) (hx : c x = 1) (hy : c y = 1)
    (hB : ∀ v ∈ B, c v = 2) (hC : ∀ v ∈ C, c v = 3) (τ : ℚ) (hτ : τ < 1 / 4) :
    let G := H.graphᶜ
    let S := neighborhoodIn G B x
    let T := neighborhoodIn G C x
    let a := ((neighborhoodIn G S y).card : ℚ) / S.card
    let b := ((neighborhoodIn G T y).card : ℚ) / T.card
    S.Nonempty → T.Nonempty →
    ((rootedLeeViolations H c x).card : ℚ) + (rootedLeeViolations H c y).card ≤
      τ * ((S.card : ℚ) * T.card) →
    (a ≤ 1 / 2 ∧ a ≤ 2 * τ ∧ b ≤ 2 * τ) ∨
      (1 / 2 < a ∧ 1 - a ≤ 2 * τ ∧ 1 - b ≤ 2 * τ) := by
  intro G S T a b hs ht hbudget
  let U := neighborhoodIn G S y
  let W := neighborhoodIn G T y
  have hUS : U ⊆ S := filter_subset _ _
  have hWT : W ⊆ T := filter_subset _ _
  have hs' : (0 : ℚ) < S.card := by exact_mod_cast card_pos.mpr hs
  have ht' : (0 : ℚ) < T.card := by exact_mod_cast card_pos.mpr ht
  have hS : ∀ v ∈ S, c v = 2 := fun v hv => hB v (mem_filter.mp hv).1
  have hT : ∀ v ∈ T, c v = 3 := fun v hv => hC v (mem_filter.mp hv).1
  have hbudget' := (tripartite_row_split_le H c S T y hy hS hT).trans
    (Nat.add_le_add_left (tripartite_pivot_absent_le H c B C x hx hB hC) _)
  have hnum : (U.card : ℚ) * (T \ W).card + ((S \ U).card : ℚ) * W.card ≤
      ((rootedLeeViolations H c y).card : ℚ) + (rootedLeeViolations H c x).card := by
    exact_mod_cast hbudget'
  have hsu : ((S \ U).card : ℚ) = (S.card : ℚ) - U.card := by
    have h : ((S \ U).card : ℚ) + U.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hUS
    linarith only [h]
  have htw : ((T \ W).card : ℚ) = (T.card : ℚ) - W.card := by
    have h : ((T \ W).card : ℚ) + W.card = T.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hWT
    linarith only [h]
  have heq : (a * (1 - b) + b * (1 - a)) * ((S.card : ℚ) * T.card) =
      (U.card : ℚ) * (T \ W).card + ((S \ U).card : ℚ) * W.card := by
    rw [hsu, htw]
    change (((U.card : ℚ) / S.card) * (1 - ((W.card : ℚ) / T.card)) +
      ((W.card : ℚ) / T.card) * (1 - ((U.card : ℚ) / S.card))) * ((S.card : ℚ) * T.card) = _
    field_simp [ne_of_gt hs', ne_of_gt ht']
  have hnorm : a * (1 - b) + b * (1 - a) ≤ τ := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hs' ht')
    rw [heq]
    exact hnum.trans (by simpa only [add_comm] using hbudget)
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hs'.le
  have hb : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) ht'.le
  have ha' : a ≤ 1 := (div_le_iff₀ hs').2 (by simpa using (show (U.card : ℚ) ≤ S.card by
    exact_mod_cast card_le_card hUS))
  have hb' : b ≤ 1 := (div_le_iff₀ ht').2 (by simpa using (show (W.card : ℚ) ≤ T.card by
    exact_mod_cast card_le_card hWT))
  rcases block_row_agreement a b τ ha ha' hb hb' hτ.le hnorm with hs' | ht'
  · exact Or.inl ⟨by linarith only [hτ, hs'.1], hs'⟩
  · exact Or.inr ⟨by linarith only [hτ, ht'.1], ht'⟩

set_option maxHeartbeats 700000 in
/-- A retained row cannot send many missing edges outside either
opposite pivot neighborhood if it has many missing neighbors in the
other neighborhood. Both products are paid by the same rooted budgets. -/
theorem tripartite_pivot_row_tails_le (H : Complex V) (c : V → Fin 4)
    (B C : Finset V) (x y : V) (hx : c x = 1) (hy : c y = 1)
    (hB : ∀ v ∈ B, c v = 2) (hC : ∀ v ∈ C, c v = 3) :
    let G := H.graphᶜ
    let S := neighborhoodIn G B x
    let T := neighborhoodIn G C x
    let L := (rootedLeeViolations H c x).card + (rootedLeeViolations H c y).card
    (neighborhoodIn G (B \ S) y).card * (neighborhoodIn G T y).card ≤ L ∧
      (neighborhoodIn G S y).card * (neighborhoodIn G (C \ T) y).card ≤ L := by
  intro G S T L
  have charge (P Q : Finset V) (hPB : P ⊆ B) (hQC : Q ⊆ C)
      (hyP : ∀ v ∈ P, G.Adj y v) (hyQ : ∀ w ∈ Q, G.Adj y w)
      (hxPQ : ∀ v ∈ P, ∀ w ∈ Q,
        (G.Adj x v ∧ ¬G.Adj x w) ∨ (¬G.Adj x v ∧ G.Adj x w)) :
      P.card * Q.card ≤ L := by
    have hsub : P ×ˢ Q ⊆ tripartitePivotEdits G B C x ∪ tripartitePivotEdits G B C y := by
      intro p hp
      obtain ⟨hv, hw⟩ := mem_product.mp hp
      have h' : p ∈ B ×ˢ C := mem_product.mpr ⟨hPB hv,hQC hw⟩
      by_cases h : G.Adj p.1 p.2
      · apply mem_union_left
        rcases hxPQ _ hv _ hw with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact mem_filter.mpr ⟨h', Or.inr (Or.inl ⟨ha,hb,h⟩)⟩
        · exact mem_filter.mpr ⟨h', Or.inr (Or.inr ⟨ha,hb,h⟩)⟩
      · exact mem_union_right _ (mem_filter.mpr ⟨h', Or.inl ⟨hyP _ hv,hyQ _ hw,h⟩⟩)
    rw [← card_product]
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add (tripartite_pivot_edits_le H c B C x hx hB hC)
        (tripartite_pivot_edits_le H c B C y hy hB hC))
  constructor
  · apply charge _ _
      (fun _ hv => (mem_sdiff.mp (mem_filter.mp hv).1).1)
      (fun _ hw => (mem_filter.mp (mem_filter.mp hw).1).1)
      (fun _ hv => (mem_filter.mp hv).2) (fun _ hw => (mem_filter.mp hw).2)
    intro v hv w hw
    obtain ⟨hvB, hvS⟩ := mem_sdiff.mp (mem_filter.mp hv).1
    exact Or.inr ⟨fun h => hvS (mem_filter.mpr ⟨hvB,h⟩),
      (mem_filter.mp (mem_filter.mp hw).1).2⟩
  · apply charge _ _
      (fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).1)
      (fun _ hw => (mem_sdiff.mp (mem_filter.mp hw).1).1)
      (fun _ hv => (mem_filter.mp hv).2) (fun _ hw => (mem_filter.mp hw).2)
    intro v hv w hw
    obtain ⟨hwC, hwT⟩ := mem_sdiff.mp (mem_filter.mp hw).1
    exact Or.inl ⟨(mem_filter.mp (mem_filter.mp hv).1).2,
      fun h => hwT (mem_filter.mpr ⟨hwC,h⟩)⟩

/-- For one row, fill its selected block and delete its external
neighbors when the row is selected. Otherwise delete only its neighbors
in the selected block. The remaining pairs are left in place. -/
def tripartiteBlockRowEdits (G : SimpleGraph V) (Astar B Bstar : Finset V) (u : V) :
    Finset V :=
  let N := neighborhoodIn G Bstar u
  if u ∈ Astar then (Bstar \ N) ∪ neighborhoodIn G (B \ Bstar) u else N

omit [Fintype V] in
private theorem fill_row_card_le (U S : Finset V) (hUS : U ⊆ S) (τ : ℚ)
    (hs : (0 : ℚ) < S.card) (h : 1 - (U.card : ℚ) / S.card ≤ 2 * τ) :
    ((S \ U).card : ℚ) ≤ 2 * τ * S.card := by
  have hcount : ((S \ U).card : ℚ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hUS
  have h' : ((S.card : ℚ) - U.card) / S.card ≤ 2 * τ := by
    rwa [sub_div, div_self (ne_of_gt hs)]
  linarith only [(div_le_iff₀ hs).mp h', hcount]

set_option maxHeartbeats 850000 in
/-- One pivot identifies three sides and pays for every pair touching the
new block that must change in the three cross-color graphs. -/
theorem tripartite_block_step (H : Complex V) (c : V → Fin 4)
    (A B C : Finset V) (x : V) (hx : x ∈ A)
    (hA : ∀ v ∈ A, c v = 1) (hB : ∀ v ∈ B, c v = 2) (hC : ∀ v ∈ C, c v = 3)
    (L : ℕ) (hL : ∀ y ∈ A, (rootedLeeViolations H c y).card ≤ L)
    (τ : ℚ) (hτ : τ < 1 / 4) :
    let G := H.graphᶜ
    let S := neighborhoodIn G B x
    let T := neighborhoodIn G C x
    let Astar := A.filter fun y => S.card < 2 * (neighborhoodIn G S y).card
    S.Nonempty → T.Nonempty → 2 * (L : ℚ) ≤ τ * ((S.card : ℚ) * T.card) →
    x ∈ Astar ∧
      ((tripartitePivotEdits G B C x).card : ℚ) +
        (∑ y ∈ A, (((tripartiteBlockRowEdits G Astar B S y).card : ℚ) +
          ((tripartiteBlockRowEdits G Astar C T y).card : ℚ))) ≤
        (L : ℚ) + 4 * τ * A.card * ((S.card : ℚ) + T.card) := by
  intro G S T Astar hs ht hbudget
  have hs' : (0 : ℚ) < S.card := by exact_mod_cast card_pos.mpr hs
  have ht' : (0 : ℚ) < T.card := by exact_mod_cast card_pos.mpr ht
  have hτ₀ : 0 ≤ τ := by
    by_contra hn
    have h := mul_neg_of_neg_of_pos (lt_of_not_ge hn) (mul_pos hs' ht')
    linarith [Nat.cast_nonneg (α := ℚ) L]
  have hxstar : x ∈ Astar := by
    have he : neighborhoodIn G S x = S := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨hx, ?_⟩
    rw [he]
    have hh := card_pos.mpr hs
    omega
  have hpivot : ((tripartitePivotEdits G B C x).card : ℚ) ≤ L := by
    exact_mod_cast (tripartite_pivot_edits_le H c B C x (hA x hx) hB hC).trans (hL x hx)
  have hrow (y : V) (hy : y ∈ A) :
      ((tripartiteBlockRowEdits G Astar B S y).card : ℚ) +
        ((tripartiteBlockRowEdits G Astar C T y).card : ℚ) ≤
          4 * τ * ((S.card : ℚ) + T.card) := by
    let U := neighborhoodIn G S y
    let W := neighborhoodIn G T y
    let P := neighborhoodIn G (B \ S) y
    let Q := neighborhoodIn G (C \ T) y
    let a := (U.card : ℚ) / S.card
    let b := (W.card : ℚ) / T.card
    have hsum : ((rootedLeeViolations H c x).card : ℚ) + (rootedLeeViolations H c y).card ≤
        τ * ((S.card : ℚ) * T.card) := by
      have h : ((rootedLeeViolations H c x).card : ℚ) + (rootedLeeViolations H c y).card ≤
          (L : ℚ) + L := by exact_mod_cast Nat.add_le_add (hL x hx) (hL y hy)
      linarith only [h, hbudget]
    have hclass := tripartite_pivot_row_agreement H c B C x y (hA x hx) (hA y hy) hB hC τ hτ hs ht hsum
    change (a ≤ 1 / 2 ∧ a ≤ 2 * τ ∧ b ≤ 2 * τ) ∨
      (1 / 2 < a ∧ 1 - a ≤ 2 * τ ∧ 1 - b ≤ 2 * τ) at hclass
    rcases hclass with ⟨hhalf, ha, hb⟩ | ⟨hhalf, ha, hb⟩
    · have hcard : 2 * U.card ≤ S.card := by
        have h : (U.card : ℚ) ≤ (1 / 2 : ℚ) * S.card := (div_le_iff₀ hs').mp hhalf
        have h' : 2 * (U.card : ℚ) ≤ S.card := by linarith only [h]
        exact_mod_cast h'
      have hyA : y ∉ Astar := fun hy' => (not_lt_of_ge hcard) (mem_filter.mp hy').2
      simp only [tripartiteBlockRowEdits, hyA, ite_false]
      have hu : (U.card : ℚ) ≤ 2 * τ * S.card := (div_le_iff₀ hs').mp ha
      have hw : (W.card : ℚ) ≤ 2 * τ * T.card := (div_le_iff₀ ht').mp hb
      change (U.card : ℚ) + W.card ≤ _
      nlinarith only [hu, hw, mul_nonneg hτ₀ hs'.le, mul_nonneg hτ₀ ht'.le]
    · have hcard : S.card < 2 * U.card := by
        have h : (1 / 2 : ℚ) * S.card < U.card := (lt_div_iff₀ hs').mp hhalf
        have h' : (S.card : ℚ) < 2 * U.card := by linarith only [h]
        exact_mod_cast h'
      have hyA : y ∈ Astar := mem_filter.mpr ⟨hy,hcard⟩
      have hfS := fill_row_card_le U S (filter_subset _ _) τ hs' ha
      have hfT := fill_row_card_le W T (filter_subset _ _) τ ht' hb
      obtain ⟨hp, hq⟩ := tripartite_pivot_row_tails_le H c B C x y (hA x hx) (hA y hy) hB hC
      have hp' : (P.card : ℚ) * W.card ≤ τ * ((S.card : ℚ) * T.card) := by
        have h : (P.card : ℚ) * W.card ≤
            ((rootedLeeViolations H c x).card : ℚ) + (rootedLeeViolations H c y).card := by
          exact_mod_cast hp
        exact h.trans hsum
      have hq' : (U.card : ℚ) * Q.card ≤ τ * ((S.card : ℚ) * T.card) := by
        have h : (U.card : ℚ) * Q.card ≤
            ((rootedLeeViolations H c x).card : ℚ) + (rootedLeeViolations H c y).card := by
          exact_mod_cast hq
        exact h.trans hsum
      have huHalf : (S.card : ℚ) / 2 ≤ U.card := by
        have h : (1 / 2 : ℚ) * S.card ≤ U.card := (le_div_iff₀ hs').mp hhalf.le
        linarith only [h]
      have hwHalf : (T.card : ℚ) / 2 ≤ W.card := by
        have h : (1 / 2 : ℚ) ≤ b := by linarith only [hτ, hb]
        have h' : (1 / 2 : ℚ) * T.card ≤ W.card := (le_div_iff₀ ht').mp h
        linarith only [h']
      have hpBound : (P.card : ℚ) ≤ 2 * τ * S.card := by
        refine le_of_mul_le_mul_right ?_ ht'
        have h := mul_le_mul_of_nonneg_left hwHalf (Nat.cast_nonneg (α := ℚ) P.card)
        nlinarith only [h, hp']
      have hqBound : (Q.card : ℚ) ≤ 2 * τ * T.card := by
        refine le_of_mul_le_mul_right ?_ hs'
        have h := mul_le_mul_of_nonneg_right huHalf (Nat.cast_nonneg (α := ℚ) Q.card)
        nlinarith only [h, hq']
      simp only [tripartiteBlockRowEdits, hyA, ite_true]
      have hsumS : (((S \ U) ∪ P).card : ℚ) ≤ ((S \ U).card : ℚ) + P.card := by
        exact_mod_cast card_union_le (S \ U) P
      have hsumT : (((T \ W) ∪ Q).card : ℚ) ≤ ((T \ W).card : ℚ) + Q.card := by
        exact_mod_cast card_union_le (T \ W) Q
      change (((S \ U) ∪ P).card : ℚ) + (((T \ W) ∪ Q).card : ℚ) ≤ _
      linarith only [hsumS, hsumT, hfS, hfT, hpBound, hqBound]
  refine ⟨hxstar, (add_le_add hpivot (sum_le_sum hrow)).trans_eq ?_⟩
  simp [nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

set_option maxHeartbeats 800000 in
/-- A lower bound on the third side. Previous crossings and the nearly
empty rows account for all missing neighbors not assigned to that side. -/
theorem tripartite_third_side_size (H : Complex V) (c : V → Fin 4)
    (A P B C : Finset V) (x : V) (hx : x ∈ A)
    (hA : ∀ v ∈ A, c v = 1) (hB : ∀ v ∈ B, c v = 2) (hC : ∀ v ∈ C, c v = 3)
    (hPA : Disjoint P A) (d K L : ℕ)
    (hL : ∀ y ∈ A, (rootedLeeViolations H c y).card ≤ L)
    (τ : ℚ) (hτ : τ < 1 / 4) :
    let G := H.graphᶜ
    let S := neighborhoodIn G B x
    let T := neighborhoodIn G C x
    let Astar := A.filter fun y => S.card < 2 * (neighborhoodIn G S y).card
    S.Nonempty → T.Nonempty → 2 * (L : ℚ) ≤ τ * ((S.card : ℚ) * T.card) →
    (∀ v ∈ S, d ≤ (neighborhoodIn G (P ∪ A) v).card) →
    (∑ v ∈ S, (neighborhoodIn G P v).card) ≤ K →
    (d : ℚ) * S.card ≤ (K : ℚ) + (Astar.card : ℚ) * S.card +
      2 * τ * A.card * S.card := by
  intro G S T Astar hs ht hbudget hcol hprev
  have hs' : (0 : ℚ) < S.card := by exact_mod_cast card_pos.mpr hs
  have ht' : (0 : ℚ) < T.card := by exact_mod_cast card_pos.mpr ht
  have hτ₀ : 0 ≤ τ := by
    by_contra hn
    have h := mul_neg_of_neg_of_pos (lt_of_not_ge hn) (mul_pos hs' ht')
    linarith [Nat.cast_nonneg (α := ℚ) L]
  have hbelow (y : V) (hy : y ∈ A) (hy' : y ∉ Astar) :
      ((neighborhoodIn G S y).card : ℚ) ≤ 2 * τ * S.card := by
    have hsum : ((rootedLeeViolations H c x).card : ℚ) + (rootedLeeViolations H c y).card ≤
        τ * ((S.card : ℚ) * T.card) := by
      have h : ((rootedLeeViolations H c x).card : ℚ) + (rootedLeeViolations H c y).card ≤
          (L : ℚ) + L := by exact_mod_cast Nat.add_le_add (hL x hx) (hL y hy)
      linarith only [h, hbudget]
    rcases tripartite_pivot_row_agreement H c B C x y (hA x hx) (hA y hy) hB hC τ hτ hs ht hsum
      with h | h
    · exact (div_le_iff₀ hs').mp h.2.1
    · have hc : (1 / 2 : ℚ) * S.card < (neighborhoodIn G S y).card := (lt_div_iff₀ hs').mp h.1
      have hc' : (S.card : ℚ) < 2 * ((neighborhoodIn G S y).card : ℚ) := by linarith only [hc]
      exact False.elim (hy' (mem_filter.mpr ⟨hy, by exact_mod_cast hc'⟩))
  have hswap : (∑ v ∈ S, ((neighborhoodIn G A v).card : ℚ)) =
      ∑ y ∈ A, ((neighborhoodIn G S y).card : ℚ) := by
    calc
      _ = ∑ v ∈ S, ∑ y ∈ A, if G.Adj v y then (1 : ℚ) else 0 :=
        sum_congr rfl (fun _ _ => natCast_card_filter _ _)
      _ = ∑ y ∈ A, ∑ v ∈ S, if G.Adj v y then (1 : ℚ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro y _
        simp only [G.adj_comm _ y, sum_boole, neighborhoodIn]
  have hsel (y : V) (hy : y ∈ A) : ((neighborhoodIn G S y).card : ℚ) ≤
      (if y ∈ Astar then (S.card : ℚ) else 0) + 2 * τ * S.card := by
    by_cases h : y ∈ Astar
    · simp only [h, ite_true]
      have hc : ((neighborhoodIn G S y).card : ℚ) ≤ S.card := by
        exact_mod_cast card_le_card (filter_subset (G.Adj y) S)
      nlinarith only [hc, mul_nonneg hτ₀ hs'.le]
    · simpa [h] using hbelow y hy h
  have hsum : (∑ y ∈ A, ((neighborhoodIn G S y).card : ℚ)) ≤
      (Astar.card : ℚ) * S.card + 2 * τ * A.card * S.card := by
    apply (sum_le_sum hsel).trans_eq
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [← sum_filter]
    change (∑ _y ∈ A.filter (fun y => y ∈ Astar), (S.card : ℚ)) +
      (A.card : ℚ) * (2 * τ * S.card) = _
    have hfilter : A.filter (fun y => y ∈ Astar) = Astar := by
      ext y
      exact ⟨fun h => (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
    rw [hfilter]
    simp [nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have hd (v : V) (hv : v ∈ S) : (d : ℚ) ≤
      ((neighborhoodIn G P v).card : ℚ) + ((neighborhoodIn G A v).card : ℚ) := by
    have h := hcol v hv
    have hdis : Disjoint (P.filter (G.Adj v)) (A.filter (G.Adj v)) :=
      hPA.mono (filter_subset _ _) (filter_subset _ _)
    change d ≤ ((P ∪ A).filter (G.Adj v)).card at h
    rw [filter_union, card_union_of_disjoint hdis] at h
    exact_mod_cast h
  have htally : (d : ℚ) * S.card ≤
      (∑ v ∈ S, ((neighborhoodIn G P v).card : ℚ)) +
        (∑ v ∈ S, ((neighborhoodIn G A v).card : ℚ)) := by
    simpa [sum_add_distrib, nsmul_eq_mul, mul_comm] using (sum_le_sum hd)
  have hprev' : (∑ v ∈ S, ((neighborhoodIn G P v).card : ℚ)) ≤ K := by
    exact_mod_cast hprev
  rw [hswap] at htally
  linarith only [htally, hprev', hsum]

omit [Fintype V] in
private theorem neighborhoodIn_card_split (G : SimpleGraph V) (X W : Finset V)
    (hWX : W ⊆ X) (v : V) :
    (neighborhoodIn G X v).card =
      (neighborhoodIn G W v).card + (neighborhoodIn G (X \ W) v).card := by
  have he : neighborhoodIn G X v =
      neighborhoodIn G W v ∪ neighborhoodIn G (X \ W) v := by
    calc
      _ = neighborhoodIn G (W ∪ (X \ W)) v :=
        congrArg (fun S => neighborhoodIn G S v) (union_sdiff_of_subset hWX).symm
      _ = _ := filter_union (G.Adj v) W (X \ W)
  have hd : Disjoint W (X \ W) :=
    Finset.disjoint_left.mpr fun _ hw h => (mem_sdiff.mp h).2 hw
  rw [he]
  exact card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))

omit [Fintype V] in
/-- With no pivot left, the remaining first-side vertices have lost
neighbors to earlier blocks. The other residual sides are bounded by
their crossing losses to the first side and its remaining size. -/
theorem tripartite_stopping_bounds (G : SimpleGraph V)
    (A B C A₀ B₀ C₀ : Finset V) (hA : A ⊆ A₀) (hB : B ⊆ B₀) (hC : C ⊆ C₀)
    (m g d : ℕ)
    (hAB : ∀ x ∈ A, m + g ≤ (neighborhoodIn G B₀ x).card)
    (hAC : ∀ x ∈ A, m + g ≤ (neighborhoodIn G C₀ x).card)
    (hBA : ∀ y ∈ B, d ≤ (neighborhoodIn G A₀ y).card)
    (hCA : ∀ y ∈ C, d ≤ (neighborhoodIn G A₀ y).card)
    (hstop : ∀ x ∈ A,
      (neighborhoodIn G B x).card < m ∨ (neighborhoodIn G C x).card < m) :
    A.card * g ≤ (∑ x ∈ A, (neighborhoodIn G (B₀ \ B) x).card) +
        (∑ x ∈ A, (neighborhoodIn G (C₀ \ C) x).card) ∧
      B.card * d ≤ B.card * A.card + ∑ y ∈ B, (neighborhoodIn G (A₀ \ A) y).card ∧
      C.card * d ≤ C.card * A.card + ∑ y ∈ C, (neighborhoodIn G (A₀ \ A) y).card := by
  have hgap (x : V) (hx : x ∈ A) : g ≤
      (neighborhoodIn G (B₀ \ B) x).card + (neighborhoodIn G (C₀ \ C) x).card := by
    have hb := hAB x hx
    have hc := hAC x hx
    rw [neighborhoodIn_card_split G B₀ B hB x] at hb
    rw [neighborhoodIn_card_split G C₀ C hC x] at hc
    rcases hstop x hx with h | h <;> omega
  have hrest (S : Finset V) (hcol : ∀ y ∈ S, d ≤ (neighborhoodIn G A₀ y).card) :
      S.card * d ≤ S.card * A.card + ∑ y ∈ S, (neighborhoodIn G (A₀ \ A) y).card := by
    have hrow (y : V) (hy : y ∈ S) : d ≤ A.card + (neighborhoodIn G (A₀ \ A) y).card := by
      have h := hcol y hy
      rw [neighborhoodIn_card_split G A₀ A hA y] at h
      exact h.trans (Nat.add_le_add_right (card_le_card (filter_subset _ _)) _)
    simpa [sum_add_distrib, nsmul_eq_mul] using (sum_le_sum hrow)
  exact ⟨by simpa [sum_add_distrib, nsmul_eq_mul] using (sum_le_sum hgap), hrest B hBA, hrest C hCA⟩

#print axioms tripartite_pivot_edits_le
#print axioms tripartite_pivot_absent_le
#print axioms tripartite_row_split_le
#print axioms tripartite_pivot_row_agreement
#print axioms tripartite_pivot_row_tails_le
#print axioms tripartite_block_step
#print axioms tripartite_third_side_size
#print axioms tripartite_stopping_bounds

end
end DLP.PaperC
