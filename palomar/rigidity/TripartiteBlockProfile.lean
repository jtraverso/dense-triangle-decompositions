module

public import TripartiteExtraction
public import LeeDegreeProfile

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section

variable {V : Type}

private theorem card_sub_card_le_symmDiff (S T : Finset V) :
    |(S.card : ℝ) - T.card| ≤ (((S \ T) ∪ (T \ S)).card : ℝ) := by
  have hS : ((S \ T).card : ℝ) + (S ∩ T).card = S.card := by
    exact_mod_cast card_sdiff_add_card_inter S T
  have hT : ((T \ S).card : ℝ) + (S ∩ T).card = T.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter T S
  have hdis : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  rw [card_union_of_disjoint hdis, Nat.cast_add]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (S \ T).card],
    by linarith [Nat.cast_nonneg (α := ℝ) (T \ S).card]⟩

set_option maxHeartbeats 900000 in
/-- The degree deviations on a block and the edits in its rectangle
control the size of its partner block. -/
theorem tripartite_partner_size_mul_le (G : SimpleGraph V) (X Y : Finset V)
    (f g : V → Option ℕ) (hX : tripartiteRemainder X f = ∅) (j : ℕ) (r : ℝ) :
    let S := X.filter fun u => f u = some j
    let T := Y.filter fun v => g v = some j
    (S.card : ℝ) * |(T.card : ℝ) - r| ≤
      (∑ u ∈ S, |((neighborhoodIn G Y u).card : ℝ) - r|) +
        ((tripartitePairEdits G X Y f g).card : ℝ) := by
  intro S T
  let E := tripartitePairEdits G X Y f g
  let row (u : V) := E.filter fun p => p.1 = u
  have hrow (u : V) (hu : u ∈ S) :
      |(T.card : ℝ) - (neighborhoodIn G Y u).card| ≤ (row u).card := by
    have ⟨huX, hfu⟩ : u ∈ X ∧ f u = some j := mem_filter.mp hu
    let N := neighborhoodIn G Y u
    let e : V ↪ V × V := ⟨fun v => (u,v), fun _ _ h => congrArg Prod.snd h⟩
    have hmap : ((T \ N) ∪ (N \ T)).map e ⊆ row u := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hp
      have hvY : v ∈ Y := by
        rcases mem_union.mp hv with hv | hv
        · exact (mem_filter.mp (mem_sdiff.mp hv).1).1
        · exact (mem_filter.mp (mem_sdiff.mp hv).1).1
      refine mem_filter.mpr ⟨?_, rfl⟩
      change (u,v) ∈ tripartitePairEdits G X Y f g
      rw [mem_completed_tripartite_edits G X Y f g hX u v huX hvY]
      have hlabel : (∃ l, f u = some l ∧ g v = some l) ↔ g v = some j := by
        constructor
        · rintro ⟨l, hl, hv⟩
          exact (Option.some.inj (hl.symm.trans hfu)) ▸ hv
        · intro hv
          exact ⟨j, hfu, hv⟩
      rw [hlabel]
      have hv' : (g v = some j ∧ ¬G.Adj u v) ∨ (G.Adj u v ∧ g v ≠ some j) := by
        simpa only [mem_union, mem_sdiff, T, N, neighborhoodIn, mem_filter, hvY, true_and] using hv
      tauto
    have hc : (((T \ N) ∪ (N \ T)).card : ℝ) ≤ (row u).card := by
      have hh := card_le_card hmap
      rw [card_map] at hh
      exact_mod_cast hh
    exact (card_sub_card_le_symmDiff T N).trans hc
  have hcount : (∑ u ∈ S, ((row u).card : ℝ)) ≤ (E.card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast ((sum_card_fiberwise_eq_card_filter E S Prod.fst).trans_le
      (card_le_card (filter_subset _ _)))
  calc
    _ = ∑ u ∈ S, |(T.card : ℝ) - r| := by simp [nsmul_eq_mul]
    _ ≤ ∑ u ∈ S, (|((neighborhoodIn G Y u).card : ℝ) - r| + (row u).card) := by
      apply sum_le_sum
      intro u hu
      exact (abs_sub_le _ ((neighborhoodIn G Y u).card : ℝ) _).trans
        (by linarith only [hrow u hu])
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add_right hcount _

/-- A uniform degree bound on the reference side gives an additive
size bound in the other class. -/
theorem tripartite_partner_size_le (G : SimpleGraph V) (X Y : Finset V)
    (f g : V → Option ℕ) (hX : tripartiteRemainder X f = ∅)
    (q m : ℕ) (hm : 0 < m) (hf : validTripartiteLabels X f q m)
    (j : ℕ) (hj : j < q) (r h : ℝ)
    (hdeg : ∀ u ∈ X, |((neighborhoodIn G Y u).card : ℝ) - r| ≤ h) :
    |((Y.filter fun v => g v = some j).card : ℝ) - r| ≤
      h + ((tripartitePairEdits G X Y f g).card : ℝ) / m := by
  let S := X.filter fun u => f u = some j
  let e : ℝ := (tripartitePairEdits G X Y f g).card
  have hS : (m : ℝ) ≤ S.card := by exact_mod_cast hf.2 j hj
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hh := tripartite_partner_size_mul_le G X Y f g hX j r
  have hsum : (∑ u ∈ S, |((neighborhoodIn G Y u).card : ℝ) - r|) ≤ S.card * h := by
    calc
      _ ≤ ∑ u ∈ S, h := sum_le_sum fun u hu => hdeg u (mem_filter.mp hu).1
      _ = _ := by simp [nsmul_eq_mul]
  have hscaled : (S.card : ℝ) * |((Y.filter fun v => g v = some j).card : ℝ) - r| ≤
      (S.card : ℝ) * (h + e / m) := by
    calc
      _ ≤ S.card * h + e := hh.trans (add_le_add_left hsum _)
      _ ≤ _ := by
        have hmul := mul_le_mul_of_nonneg_right hS (div_nonneg (Nat.cast_nonneg _) hm'.le : 0 ≤ e / m)
        have hid : (m : ℝ) * (e / m) = e := mul_div_cancel₀ _ hm'.ne'
        linarith only [hmul, hid]
  exact le_of_mul_le_mul_left hscaled (hm'.trans_le hS)

private theorem swap_mem_completed_edits (G : SimpleGraph V) (X Y : Finset V)
    (f g : V → Option ℕ) (hX : tripartiteRemainder X f = ∅)
    (hY : tripartiteRemainder Y g = ∅) :
    Set.MapsTo Prod.swap (tripartitePairEdits G X Y f g : Set (V × V))
      (tripartitePairEdits G Y X g f : Set (V × V)) := by
  rintro ⟨u,v⟩ hp
  change (u,v) ∈ tripartitePairEdits G X Y f g at hp
  have hsides : (u,v) ∈ X ×ˢ Y := by
    have hp' := hp
    unfold tripartitePairEdits at hp'
    change (u,v) ∈ _ ∪ _ at hp'
    rcases mem_union.mp hp' with ha | ha
    · exact (mem_filter.mp (mem_sdiff.mp ha).1).1
    · exact (mem_filter.mp (mem_sdiff.mp ha).1).1
  obtain ⟨hu,hv⟩ := mem_product.mp hsides
  change (v,u) ∈ tripartitePairEdits G Y X g f
  rw [mem_completed_tripartite_edits G Y X g f hY v u hv hu]
  rw [mem_completed_tripartite_edits G X Y f g hX u v hu hv] at hp
  have hlabels : (∃ j, g v = some j ∧ f u = some j) ↔
      (∃ j, f u = some j ∧ g v = some j) := exists_congr fun _ => and_comm
  simpa only [G.adj_comm v u, hlabels] using hp

/-- Reversing the order of the two sides preserves the edit count. -/
theorem card_completed_tripartite_edits_swap (G : SimpleGraph V) (X Y : Finset V)
    (f g : V → Option ℕ) (hX : tripartiteRemainder X f = ∅)
    (hY : tripartiteRemainder Y g = ∅) :
    (tripartitePairEdits G X Y f g).card = (tripartitePairEdits G Y X g f).card :=
  card_nbij' Prod.swap Prod.swap (swap_mem_completed_edits G X Y f g hX hY)
    (swap_mem_completed_edits G Y X g f hY hX) (fun _ _ => rfl) (fun _ _ => rfl)

/-- After reattachment, the same edit budget bounds every block on
each of the three sides. -/
theorem completed_tripartite_block_sizes (G : SimpleGraph V) (A B C : Finset V)
    (a b c : V → Option ℕ) (q m E : ℕ) (hm : 0 < m)
    (ha : validTripartiteLabels A a q m) (hb : validTripartiteLabels B b q m)
    (hA : tripartiteRemainder A a = ∅) (hB : tripartiteRemainder B b = ∅)
    (hedits : tripartiteEditCount G A B C a b c ≤ E) (r h : ℝ)
    (hAB : ∀ u ∈ A, |((neighborhoodIn G B u).card : ℝ) - r| ≤ h)
    (hAC : ∀ u ∈ A, |((neighborhoodIn G C u).card : ℝ) - r| ≤ h)
    (hBA : ∀ u ∈ B, |((neighborhoodIn G A u).card : ℝ) - r| ≤ h) :
    ∀ j < q,
      |((A.filter fun u => a u = some j).card : ℝ) - r| ≤ h + (E : ℝ) / m ∧
      |((B.filter fun u => b u = some j).card : ℝ) - r| ≤ h + (E : ℝ) / m ∧
      |((C.filter fun u => c u = some j).card : ℝ) - r| ≤ h + (E : ℝ) / m := by
  intro j hj
  have hEab : (tripartitePairEdits G A B a b).card ≤ E := by
    unfold tripartiteEditCount at hedits
    omega
  have hEac : (tripartitePairEdits G A C a c).card ≤ E := by
    unfold tripartiteEditCount at hedits
    omega
  have hbound (k : ℕ) (hk : k ≤ E) : h + (k : ℝ) / m ≤ h + (E : ℝ) / m := by
    have hk' : (k : ℝ) ≤ E := by exact_mod_cast hk
    exact add_le_add_right (div_le_div_of_nonneg_right hk' (Nat.cast_nonneg m)) h
  have hEba : (tripartitePairEdits G B A b a).card ≤ E :=
    (card_completed_tripartite_edits_swap G A B a b hA hB) ▸ hEab
  exact ⟨(tripartite_partner_size_le G B A b a hB q m hm hb j hj r h hBA).trans (hbound _ hEba),
    (tripartite_partner_size_le G A B a b hA q m hm ha j hj r h hAB).trans (hbound _ hEab),
    (tripartite_partner_size_le G A C a c hA q m hm ha j hj r h hAC).trans (hbound _ hEac)⟩

/-- A completed numbered partition with uniformly controlled blocks
has about its number of blocks times the reference size. -/
theorem completed_block_count_error (X : Finset V) (f : V → Option ℕ)
    (q m : ℕ) (hf : validTripartiteLabels X f q m) (hX : tripartiteRemainder X f = ∅)
    (r h : ℝ) (hsize : ∀ j < q, |((X.filter fun u => f u = some j).card : ℝ) - r| ≤ h) :
    |(X.card : ℝ) - (q : ℝ) * r| ≤ (q : ℝ) * h := by
  let tag (u : V) := (f u).getD 0
  have htag (u : V) (hu : u ∈ X) : f u = some (tag u) := by
    cases hfu : f u with
    | none => exact (notMem_empty u (hX ▸ mem_filter.mpr ⟨hu,hfu⟩)).elim
    | some j => simp [tag, hfu]
  have hmaps : Set.MapsTo tag (X : Set V) (range q : Set ℕ) :=
    fun u hu => mem_range.mpr (hf.1 u hu _ (htag u hu))
  have hcard : X.card = ∑ j ∈ range q, (X.filter fun u => f u = some j).card := by
    rw [card_eq_sum_card_fiberwise hmaps]
    apply sum_congr rfl
    intro j _
    congr 1
    ext u
    simp only [mem_filter]
    constructor <;> rintro ⟨hu,hj⟩
    · exact ⟨hu, hj ▸ htag u hu⟩
    · exact ⟨hu, Option.some.inj ((htag u hu).symm.trans hj)⟩
  have hsum : (∑ j ∈ range q, (((X.filter fun u => f u = some j).card : ℝ) - r)) =
      (X.card : ℝ) - (q : ℝ) * r := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← hcard]
    simp [nsmul_eq_mul]
  rw [← hsum]
  calc
    _ ≤ ∑ j ∈ range q, |((X.filter fun u => f u = some j).card : ℝ) - r| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range q, h := sum_le_sum fun j hj => hsize j (mem_range.mp hj)
    _ = _ := by simp [nsmul_eq_mul]

/-- Two approximate block counts agree once their combined count
errors are smaller than one reference block. -/
theorem block_counts_eq_of_combined_error (p q : ℕ) (r b e₁ e₂ : ℝ) (hr : 0 < r)
    (hp : |(p : ℝ) * r - b| ≤ e₁) (hq : |(q : ℝ) * r - b| ≤ e₂)
    (he : e₁ + e₂ < r) : p = q := by
  have h : |(p : ℝ) * r - (q : ℝ) * r| ≤ e₁ + e₂ := by
    rw [abs_sub_comm ((q : ℝ) * r) b] at hq
    exact (abs_sub_le _ b _).trans (add_le_add hp hq)
  rw [← sub_mul, abs_mul, abs_of_pos hr] at h
  have hl : |(p : ℝ) - q| < 1 := by
    by_contra! hlarge
    have hb := mul_le_mul_of_nonneg_right hlarge hr.le
    linarith only [h, he, hb]
  have hpq : p < q + 1 := by
    have hh : (p : ℝ) < (q : ℝ) + 1 := by linarith only [(abs_lt.mp hl).2]
    exact_mod_cast hh
  have hqp : q < p + 1 := by
    have hh : (q : ℝ) < (p : ℝ) + 1 := by linarith only [(abs_lt.mp hl).1]
    exact_mod_cast hh
  omega

variable [Fintype V]

/-- In a different color, the retained missing degree loses at most
one neighbor for each discarded vertex. -/
theorem lee_retained_cross_degree_le (C : Complex V) (c : V → Fin 4) (W : Finset V)
    (u : V) (k : Fin 4) (hu : c u ≠ k) (r t : ℝ)
    (hdegree : |(leeMissingCount C c u k : ℝ) - r| ≤ t) :
    |((neighborhoodIn C.graphᶜ (W.filter fun v => c v = k) u).card : ℝ) - r| ≤
      t + (((univ : Finset V) \ W).card : ℝ) := by
  let N := (univ.filter fun v => c v = k) \ C.nbrs u
  have hN : N.card = leeMissingCount C c u k := rfl
  have hret : neighborhoodIn C.graphᶜ (W.filter fun v => c v = k) u = N ∩ W := by
    ext v
    simp only [neighborhoodIn, mem_filter, N, mem_inter, mem_sdiff, mem_univ, true_and,
      C.mem_nbrs, compl_adj]
    constructor
    · rintro ⟨⟨hw,hk⟩,_,hn⟩
      exact ⟨⟨hk,hn⟩,hw⟩
    · rintro ⟨⟨hk,hn⟩,hw⟩
      refine ⟨⟨hw,hk⟩, ?_,hn⟩
      rintro rfl
      exact hu hk
  have hcard : ((N \ W).card : ℝ) + (N ∩ W).card = N.card := by
    exact_mod_cast card_sdiff_add_card_inter N W
  have hloss : ((N \ W).card : ℝ) ≤ ((univ \ W).card : ℝ) := by
    exact_mod_cast card_le_card (sdiff_subset_sdiff (subset_univ N) (Subset.rfl : W ⊆ W))
  rw [hret]
  calc
    _ ≤ |((N ∩ W).card : ℝ) - N.card| + |(N.card : ℝ) - r| := abs_sub_le _ _ _
    _ = ((N \ W).card : ℝ) + |(N.card : ℝ) - r| := by
      rw [show ((N ∩ W).card : ℝ) - N.card = -((N \ W).card : ℝ) by linarith only [hcard],
        abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ _ := by rw [hN]; linarith only [hloss, hdegree]

/-- The original degree cap on the retained vertices pays for every
completed positive block, including the loss of discarded vertices. -/
theorem lee_completed_tripartite_block_sizes (H : Complex V) (c : V → Fin 4) (W : Finset V)
    (D : ℕ) (t : ℝ)
    (hprofile : ∀ u ∈ W, ∀ k, |(leeMissingCount H c u k : ℝ) - (D : ℝ) / 4| ≤ t)
    (a b d : V → Option ℕ) (q m E : ℕ) (hm : 0 < m) :
    let A := W.filter fun u => c u = 1
    let B := W.filter fun u => c u = 2
    let C := W.filter fun u => c u = 3
    let R := t + (((univ : Finset V) \ W).card : ℝ) + (E : ℝ) / m
    validTripartiteLabels A a q m → validTripartiteLabels B b q m →
      tripartiteRemainder A a = ∅ → tripartiteRemainder B b = ∅ →
      tripartiteEditCount H.graphᶜ A B C a b d ≤ E →
      ∀ j < q,
        |((A.filter fun u => a u = some j).card : ℝ) - (D : ℝ) / 4| ≤ R ∧
        |((B.filter fun u => b u = some j).card : ℝ) - (D : ℝ) / 4| ≤ R ∧
        |((C.filter fun u => d u = some j).card : ℝ) - (D : ℝ) / 4| ≤ R := by
  intro A B C R ha hb hA hB he
  have hdeg (i k : Fin 4) (hik : i ≠ k) (u : V)
      (hu : u ∈ W.filter fun u => c u = i) :
      |((neighborhoodIn H.graphᶜ (W.filter fun v => c v = k) u).card : ℝ) - (D : ℝ) / 4| ≤
        t + (((univ : Finset V) \ W).card : ℝ) := by
    obtain ⟨hw, hcu⟩ := mem_filter.mp hu
    exact lee_retained_cross_degree_le H c W u k
      (fun heq => hik (hcu.symm.trans heq)) _ _ (hprofile u hw k)
  exact completed_tripartite_block_sizes H.graphᶜ A B C a b d q m E hm ha hb hA hB he _ _
    (hdeg 1 2 (by decide)) (hdeg 1 3 (by decide)) (hdeg 2 1 (by decide))

#print axioms tripartite_partner_size_mul_le
#print axioms completed_tripartite_block_sizes
#print axioms completed_block_count_error
#print axioms block_counts_eq_of_combined_error
#print axioms lee_retained_cross_degree_le
#print axioms lee_completed_tripartite_block_sizes

end
end DLP.PaperC
