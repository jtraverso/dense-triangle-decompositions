module

public import TripartiteBlockProfile

@[expose] public section


namespace DLP.PaperC

open Finset
open scoped Classical BigOperators

noncomputable section

variable {V : Type}

/-- Summing block sizes gives the count error for the unnumbered
partitions used by the zero-class and positive internal constructions. -/
theorem unnumbered_block_count_error (X : Finset V) (P : Finset (Finset V))
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hcover : P.biUnion id = X)
    (r h : ℝ) (hsize : ∀ B ∈ P, |(B.card : ℝ) - r| ≤ h) :
    |(X.card : ℝ) - (P.card : ℝ) * r| ≤ (P.card : ℝ) * h := by
  have hcard : X.card = ∑ B ∈ P, B.card := hcover ▸ card_biUnion hdis
  have hsum : (∑ B ∈ P, ((B.card : ℝ) - r)) = (X.card : ℝ) - P.card * r := by
    rw [sum_sub_distrib, ← Nat.cast_sum, ← hcard]
    simp [nsmul_eq_mul]
  rw [← hsum]
  calc
    _ ≤ ∑ B ∈ P, |(B.card : ℝ) - r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ B ∈ P, h := sum_le_sum hsize
    _ = _ := by simp [nsmul_eq_mul]

/-- Restrict an internal partition after pruning. If fewer vertices
are removed than the size of any block, the block count is preserved. -/
theorem restrict_unnumbered_partition (X W : Finset V) (hWX : W ⊆ X)
    (P : Finset (Finset V)) (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hcover : P.biUnion id = X)
    (hlarge : ∀ B ∈ P, (X \ W).card < B.card)
    (r h : ℝ) (hsize : ∀ B ∈ P, |(B.card : ℝ) - r| ≤ h) :
    let P' := P.image fun B => B ∩ W
    (P' : Set (Finset V)).PairwiseDisjoint id ∧ P'.biUnion id = W ∧ P'.card = P.card ∧
      ∀ B ∈ P', |(B.card : ℝ) - r| ≤ h + ((X \ W).card : ℝ) := by
  intro P'
  have hBX (B : Finset V) (hB : B ∈ P) : B ⊆ X :=
    fun u hu => hcover ▸ mem_biUnion.mpr ⟨B,hB,hu⟩
  have hstep (B : Finset V) (hB : B ∈ P) : (B \ W).card ≤ (X \ W).card :=
    card_le_card (sdiff_subset_sdiff_left W (hBX B hB))
  have hnon (B : Finset V) (hB : B ∈ P) : (B ∩ W).Nonempty := by
    apply card_pos.mp
    have hh := card_sdiff_add_card_inter B W
    have hn := hlarge B hB
    have he := hstep B hB
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB C hC hne
    obtain ⟨B₀,hB₀,rfl⟩ := mem_image.mp hB
    obtain ⟨C₀,hC₀,rfl⟩ := mem_image.mp hC
    have hne₀ : B₀ ≠ C₀ := fun he => hne (by rw [he])
    exact (hdis hB₀ hC₀ hne₀).mono inter_subset_left inter_subset_left
  · ext u
    constructor
    · intro hu
      obtain ⟨B,hB,huB⟩ := mem_biUnion.mp hu
      obtain ⟨C,_,rfl⟩ := mem_image.mp hB
      exact (mem_inter.mp huB).2
    · intro hu
      have huX := hWX hu
      obtain ⟨B,hB,huB⟩ := mem_biUnion.mp (hcover.symm ▸ huX)
      exact mem_biUnion.mpr ⟨B ∩ W,mem_image.mpr ⟨B,hB,rfl⟩, mem_inter.mpr ⟨huB,hu⟩⟩
  · apply card_image_of_injOn
    intro B hB C hC he
    by_contra hne
    obtain ⟨u,hu⟩ := hnon B hB
    change B ∩ W = C ∩ W at he
    have hv : u ∈ C ∩ W := by rwa [← he]
    exact disjoint_left.mp (hdis hB hC hne) (mem_inter.mp hu).1 (mem_inter.mp hv).1
  · intro B hB
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
    have he : ((C \ W).card : ℝ) + (C ∩ W).card = C.card := by
      exact_mod_cast card_sdiff_add_card_inter C W
    have hl : ((C \ W).card : ℝ) ≤ (X \ W).card := by exact_mod_cast hstep C hC
    have hg : |((C ∩ W).card : ℝ) - C.card| ≤ (X \ W).card := by
      rw [show ((C ∩ W).card : ℝ) - C.card = -((C \ W).card : ℝ) by linarith only [he],
        abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hl
    exact (abs_sub_le _ (C.card : ℝ) _).trans (by linarith only [hg, hsize C hC])

/-- The four internal partitions have the count of the completed
tripartite partition whenever their count errors fit within one block. -/
theorem lee_assembly_common_block_count (X : Fin 4 → Finset V)
    (P : Fin 4 → Finset (Finset V)) (f : V → Option ℕ)
    (q m n : ℕ) (r : ℝ) (hr : 0 < r)
    (a h : Fin 4 → ℝ) (hT : ℝ)
    (hclass : ∀ i, |((X i).card : ℝ) - (n : ℝ) / 4| ≤ a i)
    (hdis : ∀ i, (P i : Set (Finset V)).PairwiseDisjoint id)
    (hcover : ∀ i, (P i).biUnion id = X i)
    (hsize : ∀ i, ∀ B ∈ P i, |(B.card : ℝ) - r| ≤ h i)
    (hf : validTripartiteLabels (X 1) f q m) (hX : tripartiteRemainder (X 1) f = ∅)
    (hsizeT : ∀ j < q, |(((X 1).filter fun u => f u = some j).card : ℝ) - r| ≤ hT)
    (hsep : ∀ i, ((P i).card : ℝ) * h i + a i + ((q : ℝ) * hT + a 1) < r) :
    (∀ i, (P i).card = q) ∧ |(q : ℝ) * r - (n : ℝ) / 4| ≤ (q : ℝ) * hT + a 1 := by
  have ht := completed_block_count_error (X 1) f q m hf hX r hT hsizeT
  rw [abs_sub_comm] at ht
  have hq : |(q : ℝ) * r - (n : ℝ) / 4| ≤ (q : ℝ) * hT + a 1 :=
    (abs_sub_le _ ((X 1).card : ℝ) _).trans (add_le_add ht (hclass 1))
  refine ⟨fun i => ?_, hq⟩
  have hp := unnumbered_block_count_error (X i) (P i) (hdis i) (hcover i) r (h i) (hsize i)
  rw [abs_sub_comm] at hp
  exact block_counts_eq_of_combined_error (P i).card q r ((n : ℝ) / 4) _ _ hr
    ((abs_sub_le _ ((X i).card : ℝ) _).trans (add_le_add hp (hclass i))) hq (hsep i)

/-- The partner cells in a zero-to-positive system are indexed by
the same positive blocks. Positive partner sizes ensure that distinct
indices give distinct cells. -/
theorem lee_partner_block_count (U : Finset V) (P : Finset (Finset V))
    (partner : V → Finset V)
    (hnon : ∀ B ∈ P, (U.filter fun u => partner u = B).Nonempty) :
    (P.image (fun B => U.filter fun u => partner u = B)).card = P.card := by
  apply card_image_of_injOn
  intro B hB B' _ he
  obtain ⟨u, hu⟩ := hnon B hB
  change (U.filter fun u => partner u = B) = (U.filter fun u => partner u = B') at he
  have hu' : u ∈ U.filter fun u => partner u = B' := by rwa [← he]
  exact (mem_filter.mp hu).2.symm.trans (mem_filter.mp hu').2

/-- The size-weighted budget of the coupled construction ensures that
all zero-side partner cells survive as soon as the budget is below
the minimum positive block size times the reference size. -/
theorem lee_partner_block_count_of_budget (U : Finset V) (P : Finset (Finset V))
    (partner : V → Finset V) (m : ℕ) (r E : ℝ) (hr : 0 ≤ r)
    (hmin : ∀ B ∈ P, m ≤ B.card) (hbudget : E < (m : ℝ) * r)
    (hsize : ∀ B ∈ P,
      (B.card : ℝ) * |((U.filter fun u => partner u = B).card : ℝ) - r| ≤ E) :
    (P.image (fun B => U.filter fun u => partner u = B)).card = P.card := by
  apply lee_partner_block_count
  intro B hB
  by_contra h
  have hzero := not_nonempty_iff_eq_empty.mp h
  have he := hsize B hB
  rw [hzero, card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hr] at he
  have hm : (m : ℝ) ≤ B.card := by exact_mod_cast hmin B hB
  have hlo := mul_le_mul_of_nonneg_right hm hr
  linarith only [he, hlo, hbudget]

/-- Round the order down to a positive multiple of the number of
blocks in all four colors. -/
theorem lee_rounded_order (n q : ℕ) (hq : 0 < q) (hlarge : 4 * q ≤ n) :
    let k := n / (4 * q)
    let n' := 4 * q * k
    0 < k ∧ 0 < n' ∧ n' ≤ n ∧ n - n' = n % (4 * q) ∧ n - n' < 4 * q := by
  intro k n'
  have hden : 0 < 4 * q := by omega
  have hk : 0 < k := Nat.div_pos hlarge hden
  have hadd : n % (4 * q) + n' = n := Nat.mod_add_div n (4 * q)
  have hmod := Nat.mod_lt n hden
  exact ⟨hk, Nat.mul_pos hden hk, by omega, by omega, by omega⟩

/-- Choose exactly the rounded number of vertices, and bound the
number removed by the remainder in division by four times the block count. -/
theorem lee_round_vertex_set (U : Finset V) (q : ℕ) (hq : 0 < q) (hlarge : 4 * q ≤ U.card) :
    ∃ W ⊆ U, W.card = 4 * q * (U.card / (4 * q)) ∧
      (U \ W).card = U.card % (4 * q) ∧ (U \ W).card < 4 * q := by
  obtain ⟨_, _, hle, hdiff, hbound⟩ := lee_rounded_order U.card q hq hlarge
  obtain ⟨W, hWU, hW⟩ := exists_subset_card_eq (s := U) hle
  exact ⟨W, hWU, hW, by rwa [card_sdiff_of_subset hWU, hW],
    by rwa [card_sdiff_of_subset hWU, hW]⟩

set_option maxHeartbeats 1400000 in
/-- Balance a partition by retaining up to the target size in every
cell and reallocating the surplus to the remaining slots. -/
theorem balance_cells {I : Type} [Fintype I] [DecidableEq I]
    (U : Finset V) (a : V → I) (k : I → ℕ)
    (hsize : U.card = ∑ i, k i) :
    ∃ b : V → I, (∀ i, (U.filter fun u => b u = i).card = k i) ∧
      (U.filter fun u => b u ≠ a u).card ≤ ∑ i, ((U.filter fun u => a u = i).card - k i) := by
  let A (i : I) := U.filter fun u => a u = i
  have hkeep (i : I) : ∃ F ⊆ A i, F.card = min (A i).card (k i) :=
    exists_subset_card_eq (min_le_left _ _)
  choose F hF hFcard using hkeep
  let K := (univ : Finset I).biUnion F
  let R := U \ K
  have hKU : K ⊆ U := by
    intro u hu
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp (hF i hi)).1
  have hdis : ((univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun u hui huj =>
      hij ((mem_filter.mp (hF i hui)).2.symm.trans (mem_filter.mp (hF j huj)).2)
  have hK : K.card = ∑ i, (F i).card := card_biUnion hdis
  have hR : R.card + K.card = U.card := card_sdiff_add_card_eq_card hKU
  have hFk (i : I) : (F i).card ≤ k i := (hFcard i).le.trans (min_le_right _ _)
  let Slots := Σ i : I, Fin (k i - (F i).card)
  have hslots : Fintype.card (↥R) = Fintype.card Slots := by
    simp only [Fintype.card_coe, Slots, Fintype.card_sigma, Fintype.card_fin]
    have hh : (∑ i, ((k i - (F i).card) + (F i).card)) = ∑ i, k i :=
      sum_congr rfl fun i _ => Nat.sub_add_cancel (hFk i)
    rw [sum_add_distrib, ← hK, ← hsize] at hh
    omega
  let e : (↥R) ≃ Slots := Fintype.equivOfCardEq hslots
  let b (u : V) : I := if hu : u ∈ R then (e ⟨u,hu⟩).1 else a u
  let place (i : I) : Fin (k i - (F i).card) ↪ V :=
    ⟨fun j => (e.symm ⟨i,j⟩).val, fun j j' heq => by
      have hh : (⟨i,j⟩ : Slots) = ⟨i,j'⟩ := e.symm.injective (Subtype.ext heq)
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hh⟩
  let fill (i : I) := (univ : Finset (Fin (k i - (F i).card))).map (place i)
  have hfill (i : I) (u : V) : u ∈ fill i ↔ u ∈ R ∧ b u = i := by
    constructor
    · intro hu
      obtain ⟨j, _, rfl⟩ := mem_map.mp hu
      have hmem : place i j ∈ R := (e.symm ⟨i,j⟩).property
      refine ⟨hmem, ?_⟩
      rw [show b (place i j) = (e (e.symm ⟨i,j⟩)).1 by simp only [b, dite_eq_left hmem]; rfl,
        e.apply_symm_apply]
    · rintro ⟨hu, hh⟩
      cases he : e ⟨u,hu⟩ with
      | mk j z =>
        have hj : j = i := by simpa only [b, dite_eq_left hu, he] using hh
        subst j
        refine mem_map.mpr ⟨z, mem_univ _, ?_⟩
        change (e.symm ⟨i,z⟩).val = u
        rw [← he, e.symm_apply_apply]
  refine ⟨b, ?_, ?_⟩
  · intro i
    have hcell : (U.filter fun u => b u = i) = F i ∪ fill i := by
      ext u
      simp only [mem_filter, mem_union, hfill]
      constructor
      · rintro ⟨hu, hbu⟩
        by_cases hr : u ∈ R
        · exact Or.inr ⟨hr,hbu⟩
        · have hk : u ∈ K := by
            by_contra hn
            exact hr (mem_sdiff.mpr ⟨hu,hn⟩)
          obtain ⟨j, _, hj⟩ := mem_biUnion.mp hk
          have hai : a u = i := by simpa only [b, dite_eq_right hr] using hbu
          have hji : j = i := ((mem_filter.mp (hF j hj)).2.symm.trans hai)
          exact Or.inl (hji ▸ hj)
      · rintro (hu | ⟨hu,hb⟩)
        · have ha := mem_filter.mp (hF i hu)
          have hk : u ∈ K := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
          exact ⟨ha.1, by simpa only [b, dite_eq_right (fun hr : u ∈ R => (mem_sdiff.mp hr).2 hk)]
            using ha.2⟩
        · exact ⟨(mem_sdiff.mp hu).1,hb⟩
    have hd : Disjoint (F i) (fill i) := by
      apply disjoint_left.mpr
      intro u hu hv
      exact (mem_sdiff.mp ((hfill i u).mp hv).1).2 (mem_biUnion.mpr ⟨i,mem_univ _,hu⟩)
    rw [hcell, card_union_of_disjoint hd]
    have hfillcard : (fill i).card = k i - (F i).card := by simp [fill]
    rw [hfillcard, Nat.add_sub_of_le (hFk i)]
  · have hchange : (U.filter fun u => b u ≠ a u) ⊆ R := by
      intro u hu
      by_contra hr
      exact (mem_filter.mp hu).2 (by simp only [b, dite_eq_right hr])
    have hA : U.card = ∑ i, (A i).card :=
      card_eq_sum_card_fiberwise (f := a) (t := univ) (fun _ _ => mem_univ _)
    have hs : (∑ i, (((A i).card - k i) + (F i).card)) = U.card := by
      rw [hA]
      apply sum_congr rfl
      intro i _
      rw [hFcard]
      omega
    rw [sum_add_distrib, ← hK] at hs
    exact (card_le_card hchange).trans (by change R.card ≤ ∑ i, ((A i).card - k i); omega)

theorem balance_equal_cells {I : Type} [Fintype I] [DecidableEq I]
    (U : Finset V) (a : V → I) (k : ℕ)
    (hsize : U.card = Fintype.card I * k) :
    ∃ b : V → I, (∀ i, (U.filter fun u => b u = i).card = k) ∧
      (U.filter fun u => b u ≠ a u).card ≤ ∑ i, ((U.filter fun u => a u = i).card - k) :=
  balance_cells U a (fun _ => k) (by simpa using hsize)

/-- Choose the rounded vertex set and balance its four colors, charging
the recolorings to the surplus of each original color on this set. -/
theorem lee_round_and_balance_colors (U : Finset V) (c : V → Fin 4)
    (q : ℕ) (hq : 0 < q) (hlarge : 4 * q ≤ U.card) :
    let k := U.card / (4 * q)
    ∃ (W : Finset V) (c' : V → Fin 4), W ⊆ U ∧ W.card = 4 * q * k ∧
      (U \ W).card < 4 * q ∧ (∀ i, (W.filter fun u => c' u = i).card = q * k) ∧
      (W.filter fun u => c' u ≠ c u).card ≤
        ∑ i, ((W.filter fun u => c u = i).card - q * k) := by
  intro k
  obtain ⟨W,hWU,hW,_,hdel⟩ := lee_round_vertex_set U q hq hlarge
  have heq : W.card = Fintype.card (Fin 4) * (q * k) := by
    rw [Fintype.card_fin, ← mul_assoc]
    exact hW
  obtain ⟨c',hcol,hchange⟩ := balance_equal_cells W c (q*k) heq
  exact ⟨W,c',hWU,hW,hdel,hcol,hchange⟩

/-- Every block system has its own old labels. On a balanced color
class each system can be rebalanced independently at its surplus cost.
A system used in two places may use the same adjusted labels in both. -/
theorem lee_balance_block_systems {J : Type} (W : Finset V) (c : V → Fin 4)
    (q k : ℕ) (hcolor : ∀ i, (W.filter fun u => c u = i).card = q * k)
    (owner : J → Fin 4) (a : J → V → Fin q) :
    ∃ b : J → V → Fin q, ∀ j,
      let X := W.filter fun u => c u = owner j
      (∀ i, (X.filter fun u => b j u = i).card = k) ∧
        (X.filter fun u => b j u ≠ a j u).card ≤
          ∑ i, ((X.filter fun u => a j u = i).card - k) := by
  have heq (j : J) :
      (W.filter fun u => c u = owner j).card = Fintype.card (Fin q) * k := by
    rw [Fintype.card_fin, hcolor]
  choose b hb hc using (fun j =>
    balance_equal_cells (W.filter fun u => c u = owner j) (a j) k (heq j))
  exact ⟨b,fun j => ⟨hb j,hc j⟩⟩

/-- Bound the triples affected by moved vertices and edited pairs.
Pairs and triples are counted as unordered sets. -/
theorem lee_face_edit_incidence_bound (U S : Finset V) (E T : Finset (Finset V))
    (hT : ∀ F ∈ T, F.card = 3 ∧ F ⊆ U)
    (hE : ∀ P ∈ E, P.card = 2)
    (hHit : ∀ F ∈ T, (∃ v ∈ S, v ∈ F) ∨ ∃ P ∈ E, P ⊆ F) :
    T.card ≤ S.card * U.card ^ 2 + E.card * U.card := by
  let byVertex := image₂ (fun (v : V) (p : V × V) => ({v,p.1,p.2} : Finset V)) S (U ×ˢ U)
  let byPair := image₂ (fun (P : Finset V) (v : V) => insert v P) E U
  have hit : T ⊆ byVertex ∪ byPair := by
    intro F hF
    obtain ⟨hc,hU⟩ := hT F hF
    rcases hHit F hF with ⟨u,huS,huF⟩ | ⟨P,hPE,hPF⟩
    · have hs : ({u} : Finset V) ⊆ F := singleton_subset_iff.mpr huF
      have ht : (F \ {u}).card = 2 := by rw [card_sdiff_of_subset hs, hc, card_singleton]
      obtain ⟨v,w,_,he⟩ := card_eq_two.mp ht
      have hv : v ∈ F \ {u} := by rw [he]; simp
      have hw : w ∈ F \ {u} := by rw [he]; simp
      apply mem_union_left
      apply mem_image₂.mpr
      refine ⟨u,huS,(v,w),mem_product.mpr ⟨hU (mem_sdiff.mp hv).1,hU (mem_sdiff.mp hw).1⟩,?_⟩
      change insert u {v,w} = F
      rw [← he, ← singleton_union, union_comm, sdiff_union_of_subset hs]
    · have ht : (F \ P).card = 1 := by rw [card_sdiff_of_subset hPF, hc, hE P hPE]
      obtain ⟨v,he⟩ := card_eq_one.mp ht
      have hv : v ∈ F \ P := by rw [he]; simp
      apply mem_union_right
      apply mem_image₂.mpr
      refine ⟨P,hPE,v,hU (mem_sdiff.mp hv).1,?_⟩
      rw [← singleton_union, ← he, sdiff_union_of_subset hPF]
  have hV : byVertex.card ≤ S.card * U.card ^ 2 := by
    simpa only [card_product, pow_two] using
      card_image₂_le (fun (v : V) (p : V × V) => ({v,p.1,p.2} : Finset V)) S (U ×ˢ U)
  have hP : byPair.card ≤ E.card * U.card := card_image₂_le _ _ _
  exact (card_le_card hit).trans ((card_union_le _ _).trans (Nat.add_le_add hV hP))

#print axioms lee_assembly_common_block_count
#print axioms restrict_unnumbered_partition
#print axioms lee_partner_block_count_of_budget
#print axioms lee_round_vertex_set
#print axioms balance_cells
#print axioms balance_equal_cells
#print axioms lee_round_and_balance_colors
#print axioms lee_balance_block_systems
#print axioms lee_face_edit_incidence_bound

end
end DLP.PaperC
