module

public import ZeroClassExtraction
public import PhysicalLeeIncidence

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle DLP.Structural SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

local instance (priority := 10000) classicalAdj (G : SimpleGraph V) (u v : V) :
    Decidable (G.Adj u v) := Classical.propDecidable _

/-- Neighbors of a vertex on a specified side of the host. -/
def neighborhoodIn (G : SimpleGraph V) (S : Finset V) (u : V) : Finset V :=
  S.filter (G.Adj u)

/-- The bad triples through a pivot of color zero. When the other two
vertices have the same positive color, these are the \(0ii\) violations. -/
def rootedLeeViolations (C : Complex V) (c : V → Fin 4) (u : V) : Finset (Finset V) :=
  (leeBadOneEdgeTriples C c).filter fun T => u ∈ T

private theorem present_edges_of_one_adj (G : SimpleGraph V) {a b v : V}
    (hab : G.Adj a b) (hav : a ≠ v) (hbv : b ≠ v)
    (ha : ¬G.Adj a v) (hb : ¬G.Adj b v) :
    presentTripleEdges G ({a, b, v} : Finset V) = {s(a,b)} := by
  ext e
  rw [mem_presentTripleEdges, Trades.triEdges_triple hab.ne hav hbv]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨he, hg⟩
    rcases he with rfl | rfl | rfl
    · rfl
    · exact False.elim (ha (G.mem_edgeSet.mp (mem_edgeFinset.mp hg)))
    · exact False.elim (hb (G.mem_edgeSet.mp (mem_edgeFinset.mp hg)))
  · rintro rfl
    exact ⟨Or.inl rfl, mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)⟩

private theorem mem_bad_zero_positive (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    {u v w : V} (hu : c u = 0) (hv : c v = i) (hw : c w = i)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he : (presentTripleEdges C.graph ({u,v,w} : Finset V)).card = 1) :
    ({u,v,w} : Finset V) ∈ leeBadOneEdgeTriples C c := by
  have hsum : color (c u) + color (c v) + color (c w) = 0 := by
    apply (color_sum_zero_iff_lee_completion _ _ _).mpr
    by_cases h : i = 0
    · simp [hu, hv, hw, leeCompletion, h]
    · simp [hu, hv, hw, leeCompletion, Ne.symm h]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _, card_triple_eq_three_iff.mpr ⟨huv, huw, hvw⟩⟩, ?_, he⟩
  simpa [sum_insert, huv, huw, hvw, add_assoc] using hsum

private theorem pair_count_le_rooted (C : Complex V) (c : V → Fin 4) (u : V)
    (S : Finset V) (hu : u ∉ S) (E : Finset (Sym2 V)) (hE : E ⊆ triEdges S)
    (hbad : ∀ e ∈ E, insert u e.toFinset ∈ leeBadOneEdgeTriples C c) :
    E.card ≤ (rootedLeeViolations C c u).card := by
  have hp (e : Sym2 V) (he : e ∈ E) : u ∉ e.toFinset := by
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb, _⟩ := mem_triEdges.mp (hE he)
      simp only [Sym2.toFinset_mk_eq, mem_insert, mem_singleton]
      rintro (h | h)
      · exact hu (h.symm ▸ ha)
      · exact hu (h.symm ▸ hb)
  apply card_le_card_of_injOn (fun e => insert u e.toFinset)
  · intro e he
    exact mem_filter.mpr ⟨hbad e he, mem_insert_self _ _⟩
  · intro e he f hf h
    have h' := congrArg (fun T : Finset V => T.erase u) h
    have heq : e.toFinset = f.toFinset := by
      simpa only [erase_insert (hp e he), erase_insert (hp f hf)] using h'
    apply Sym2.ext
    intro v
    rw [← Sym2.mem_toFinset (z := e), ← Sym2.mem_toFinset (z := f), heq]

/-- Edits inside the positive residual set when the missing neighbors of a
zero-class pivot are extracted as a clique. -/
def positivePivotEdits (G : SimpleGraph V) (S : Finset V) (u : V) : Finset (Sym2 V) :=
  let B := neighborhoodIn G S u
  (triEdges B \ G.edgeFinset) ∪ edgesBetween G B (S \ B)

/-- Each edit at a positive block extracted by a zero-class pivot is paid
for by a distinct bad triple through that pivot. -/
theorem positive_pivot_edits_le (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    (hi : i ≠ 0) (u : V) (hu : c u = 0) (S : Finset V) (hc : ∀ v ∈ S, c v = i) :
    (positivePivotEdits C.graphᶜ S u).card ≤ (rootedLeeViolations C c u).card := by
  let B := neighborhoodIn C.graphᶜ S u
  have huS : u ∉ S := fun h => hi ((hc u h).symm.trans hu)
  have hB : B ⊆ S := filter_subset _ _
  apply pair_count_le_rooted C c u S huS
  · intro e he
    rcases mem_union.mp he with he | he
    · induction e using Sym2.ind with
      | _ v w =>
        obtain ⟨hv, hw, hn⟩ := mem_triEdges.mp (mem_sdiff.mp he).1
        exact mem_triEdges.mpr ⟨hB hv, hB hw, hn⟩
    · obtain ⟨hg, v, hv, w, hw, rfl⟩ := mem_filter.mp he
      exact mem_triEdges.mpr ⟨hB hv, (mem_sdiff.mp hw).1,
        ((C.graphᶜ).mem_edgeSet.mp (mem_edgeFinset.mp hg)).ne⟩
  · intro e he
    rcases mem_union.mp he with he | he
    · induction e using Sym2.ind with
      | _ v w =>
        obtain ⟨ht, hf⟩ := mem_sdiff.mp he
        obtain ⟨hv, hw, hvw⟩ := mem_triEdges.mp ht
        obtain ⟨huv, hnv⟩ := (compl_adj C.graph _ _).mp (mem_filter.mp hv).2
        obtain ⟨huw, hnw⟩ := (compl_adj C.graph _ _).mp (mem_filter.mp hw).2
        have adj : C.graph.Adj v w := by
          by_contra h
          exact hf (mem_edgeFinset.mpr ((C.graphᶜ).mem_edgeSet.mpr
            ((compl_adj C.graph _ _).mpr ⟨hvw, h⟩)))
        rw [Sym2.toFinset_mk_eq]
        apply mem_bad_zero_positive C c i hu (hc _ (hB hv)) (hc _ (hB hw)) huv huw hvw
        have hperm : ({u,v,w} : Finset V) = {v,w,u} := by
          ext z
          simp only [mem_insert, mem_singleton]
          tauto
        rw [hperm, present_edges_of_one_adj C.graph adj huv.symm huw.symm
          (fun h => hnv h.symm) (fun h => hnw h.symm), card_singleton]
    · obtain ⟨hf, v, hv, w, hw, rfl⟩ := mem_filter.mp he
      obtain ⟨hwS, hwB⟩ := mem_sdiff.mp hw
      obtain ⟨huv, hnv⟩ := (compl_adj C.graph _ _).mp (mem_filter.mp hv).2
      obtain ⟨hvw, hn_vw⟩ := (compl_adj C.graph _ _).mp
        ((C.graphᶜ).mem_edgeSet.mp (mem_edgeFinset.mp hf))
      have huw : u ≠ w := fun heq => huS (heq.symm ▸ hwS)
      have adj : C.graph.Adj u w := by
        by_contra h
        exact hwB (mem_filter.mpr ⟨hwS, (compl_adj C.graph _ _).mpr ⟨huw, h⟩⟩)
      rw [Sym2.toFinset_mk_eq]
      apply mem_bad_zero_positive C c i hu (hc _ (hB hv)) (hc _ hwS) huv huw hvw
      have hperm : ({u,v,w} : Finset V) = {u,w,v} := by
        ext z
        simp only [mem_insert, mem_singleton]
        tauto
      rw [hperm, present_edges_of_one_adj C.graph adj huv hvw.symm hnv
        (fun h => hn_vw h.symm), card_singleton]

/-- Splitting a row into disjoint sets of missing neighbors creates a pair
for each choice of one vertex from each set. A pair is either a missing
edge or witnesses a distinct violation through the pivot. -/
theorem missing_row_split_product_le (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    (hi : i ≠ 0) (u : V) (hu : c u = 0) (S T : Finset V)
    (hdis : Disjoint S T) (hc : ∀ v ∈ S ∪ T, c v = i)
    (hrow : ∀ v ∈ S ∪ T, (C.graphᶜ).Adj u v) :
    S.card * T.card ≤ (rootedLeeViolations C c u).card +
      (edgesBetween C.graphᶜ S T).card := by
  let e (p : V × V) := s(p.1,p.2)
  let J := (S ×ˢ T).image e
  let K := J ∩ C.graph.edgeFinset
  have hcard : J.card = S.card * T.card := by
    rw [← card_product]
    apply card_image_of_injOn
    intro p hp q hq h
    rcases Sym2.eq_iff.mp h with h' | h'
    · exact Prod.ext h'.1 h'.2
    · have hpS := (mem_product.mp hp).1
      have hqT := (mem_product.mp hq).2
      exact False.elim (Finset.disjoint_left.mp hdis hpS (h'.1.symm ▸ hqT))
  have hK : K.card ≤ (rootedLeeViolations C c u).card := by
    have huS : u ∉ S ∪ T := fun h => hi ((hc u h).symm.trans hu)
    apply pair_count_le_rooted C c u (S ∪ T) huS
    · intro f hf
      obtain ⟨hfJ, _⟩ := mem_inter.mp hf
      obtain ⟨⟨v,w⟩, hp, rfl⟩ := mem_image.mp hfJ
      obtain ⟨hv, hw⟩ := mem_product.mp hp
      exact mem_triEdges.mpr ⟨mem_union_left _ hv, mem_union_right _ hw,
        fun h => Finset.disjoint_left.mp hdis hv (h.symm ▸ hw)⟩
    · intro f hf
      obtain ⟨hfJ, hfG⟩ := mem_inter.mp hf
      obtain ⟨⟨v,w⟩, hp, rfl⟩ := mem_image.mp hfJ
      obtain ⟨hv, hw⟩ := mem_product.mp hp
      have hvU : v ∈ S ∪ T := mem_union_left _ hv
      have hwU : w ∈ S ∪ T := mem_union_right _ hw
      have adj : C.graph.Adj v w := C.graph.mem_edgeSet.mp (mem_edgeFinset.mp hfG)
      obtain ⟨huv, hnv⟩ := (compl_adj C.graph _ _).mp (hrow _ hvU)
      obtain ⟨huw, hnw⟩ := (compl_adj C.graph _ _).mp (hrow _ hwU)
      change insert u s(v,w).toFinset ∈ _
      rw [Sym2.toFinset_mk_eq]
      apply mem_bad_zero_positive C c i hu (hc _ hvU) (hc _ hwU) huv huw adj.ne
      have hperm : ({u,v,w} : Finset V) = {v,w,u} := by
        ext z
        simp only [mem_insert, mem_singleton]
        tauto
      rw [hperm, present_edges_of_one_adj C.graph adj huv.symm huw.symm
        (fun h => hnv h.symm) (fun h => hnw h.symm), card_singleton]
  have hJ : J ⊆ K ∪ edgesBetween C.graphᶜ S T := by
    intro f hf
    obtain ⟨⟨v,w⟩, hp, rfl⟩ := mem_image.mp hf
    obtain ⟨hv, hw⟩ := mem_product.mp hp
    by_cases adj : C.graph.Adj v w
    · exact mem_union_left _ (mem_inter.mpr ⟨hf, mem_edgeFinset.mpr (C.graph.mem_edgeSet.mpr adj)⟩)
    · have hn : v ≠ w := fun h => Finset.disjoint_left.mp hdis hv (h.symm ▸ hw)
      have hfG := mem_edgeFinset.mpr ((C.graphᶜ).mem_edgeSet.mpr ((compl_adj C.graph _ _).mpr ⟨hn, adj⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hfG, v, hv, w, hw, rfl⟩)
  rw [← hcard]
  exact ((card_le_card hJ).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right hK _)

/-- For any one of the positive clique blocks, the same partition controls
the missing neighbors of a zero-class vertex that fall outside the block. -/
theorem positive_partner_overlap_le (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    (hi : i ≠ 0) (u : V) (hu : c u = 0) (W : Finset V) (hc : ∀ v ∈ W, c v = i)
    (blocks : Finset (Finset V)) (hpair : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (B : Finset V) (hB : B ∈ blocks) :
    let N := neighborhoodIn C.graphᶜ W u
    (N ∩ B).card * (N \ B).card ≤ (rootedLeeViolations C c u).card +
      (extractedBlockEdits C.graphᶜ W ∅ blocks).card := by
  intro N
  let S := N ∩ B
  let T := N \ B
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun _ hs ht =>
    (mem_sdiff.mp ht).2 (mem_inter.mp hs).2
  have hST : S ∪ T ⊆ N := union_subset inter_subset_left sdiff_subset
  have hrow := missing_row_split_product_le C c i hi u hu S T hd
    (fun v hv => hc v (mem_filter.mp (hST hv)).1)
    (fun _ hv => (mem_filter.mp (hST hv)).2)
  have hsub : edgesBetween C.graphᶜ S T ⊆ extractedBlockEdits C.graphᶜ W ∅ blocks := by
    intro e he
    obtain ⟨hg, v, hv, w, hw, rfl⟩ := mem_filter.mp he
    have hvW : v ∈ W := (mem_filter.mp (mem_inter.mp hv).1).1
    have hwW : w ∈ W := (mem_filter.mp (mem_sdiff.mp hw).1).1
    have hne : v ≠ w := ((C.graphᶜ).mem_edgeSet.mp (mem_edgeFinset.mp hg)).ne
    let A := presentTripleEdges C.graphᶜ W
    let D := blocks.biUnion triEdges ∪ presentTripleEdges C.graphᶜ ∅
    change s(v,w) ∈ (A \ D) ∪ (D \ A)
    apply mem_union_left
    refine mem_sdiff.mpr ⟨(mem_presentTripleEdges _ _).mpr
      ⟨mem_triEdges.mpr ⟨hvW, hwW, hne⟩, hg⟩, ?_⟩
    intro hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨B', hB', hb⟩ := mem_biUnion.mp hx
      obtain ⟨hvB', hwB', _⟩ := mem_triEdges.mp hb
      have eq : B' = B := by
        by_contra ne'
        exact Finset.disjoint_left.mp (hpair hB' hB ne') hvB' (mem_inter.mp hv).2
      exact (mem_sdiff.mp hw).2 (eq ▸ hwB')
    · exact notMem_empty v (mem_triEdges.mp ((mem_presentTripleEdges _ _).mp hx).1).1
  exact hrow.trans (Nat.add_le_add_left (card_le_card hsub) _)

omit [Fintype V] in
/-- A block of maximum overlap contains at least the average share of a
row covered by the blocks. -/
theorem exists_large_partner_overlap (N : Finset V) (blocks : Finset (Finset V))
    (hblocks : blocks.Nonempty) (hcover : N ⊆ blocks.biUnion id) :
    ∃ B ∈ blocks, N.card ≤ blocks.card * (N ∩ B).card := by
  obtain ⟨B, hB, hmax⟩ := exists_max_image blocks (fun S => (N ∩ S).card) hblocks
  have hsub : N ⊆ blocks.biUnion (fun S => N ∩ S) := by
    intro u hu
    obtain ⟨S, hS, huS⟩ := mem_biUnion.mp (hcover hu)
    exact mem_biUnion.mpr ⟨S, hS, mem_inter.mpr ⟨hu, huS⟩⟩
  refine ⟨B, hB, (card_le_card hsub).trans ?_⟩
  exact card_biUnion_le_card_mul blocks (fun S => N ∩ S) (N ∩ B).card hmax

/-- Replacing a zero-class row by the complete row to a specified positive
block costs at most the size mismatch plus twice the number of missing
neighbors outside that block. The overlap estimate bounds the latter. -/
theorem positive_partner_row_edits_le (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    (hi : i ≠ 0) (u : V) (hu : c u = 0) (W : Finset V) (hc : ∀ v ∈ W, c v = i)
    (blocks : Finset (Finset V)) (hpair : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (B : Finset V) (hB : B ∈ blocks) :
    let N := neighborhoodIn C.graphᶜ W u
    ((N ∩ B).card : ℝ) * (((N \ B) ∪ (B \ N)).card : ℝ) ≤
      ((N ∩ B).card : ℝ) * |(N.card : ℝ) - (B.card : ℝ)| +
        2 * (((rootedLeeViolations C c u).card : ℝ) +
          ((extractedBlockEdits C.graphᶜ W ∅ blocks).card : ℝ)) := by
  intro N
  have ha : ((N \ B).card : ℝ) + (N ∩ B).card = N.card := by
    exact_mod_cast card_sdiff_add_card_inter N B
  have hb : ((B \ N).card : ℝ) + (N ∩ B).card = B.card := by
    rw [inter_comm]
    exact_mod_cast card_sdiff_add_card_inter B N
  have hdis : Disjoint (N \ B) (B \ N) :=
    Finset.disjoint_left.mpr fun _ hn hb => (mem_sdiff.mp hn).2 (mem_sdiff.mp hb).1
  have hdist : ((((N \ B) ∪ (B \ N)).card : ℝ)) ≤
      |(N.card : ℝ) - (B.card : ℝ)| + 2 * ((N \ B).card : ℝ) := by
    rw [card_union_of_disjoint hdis, Nat.cast_add]
    linarith only [ha, hb, neg_abs_le ((N.card : ℝ) - (B.card : ℝ))]
  have hprod : ((N ∩ B).card : ℝ) * ((N \ B).card : ℝ) ≤
      ((rootedLeeViolations C c u).card : ℝ) +
        ((extractedBlockEdits C.graphᶜ W ∅ blocks).card : ℝ) := by
    exact_mod_cast positive_partner_overlap_le C c i hi u hu W hc blocks hpair B hB
  have hmult := mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg (α := ℝ) (N ∩ B).card)
  rw [mul_add, ← mul_assoc, mul_comm ((N ∩ B).card : ℝ) 2, mul_assoc] at hmult
  linarith only [hmult, hprod]

/-- Find the next positive block when the residual set is large compared
with the rooted violation cap and the missing edges to earlier blocks. -/
theorem exists_positive_pivot_of_crossing_budget (C : Complex V) (c : V → Fin 4)
    (i : Fin 4) (hi : i ≠ 0) (U P R : Finset V) (hU : U.Nonempty)
    (hzero : ∀ u ∈ U, c u = 0) (hpos : ∀ v ∈ P ∪ R, c v = i)
    (hPR : Disjoint P R) (d m g L : ℕ)
    (hcol : ∀ v ∈ R, d ≤ (neighborhoodIn C.graphᶜ U v).card)
    (hrow : ∀ u ∈ U, m + g ≤ (neighborhoodIn C.graphᶜ (P ∪ R) u).card)
    (hbad : ∀ u ∈ U, (rootedLeeViolations C c u).card ≤ L)
    (hbudget : U.card * (L + (edgesBetween C.graphᶜ P R).card) < d * R.card * g) :
    ∃ u ∈ U, m ≤ (neighborhoodIn C.graphᶜ R u).card ∧
      (positivePivotEdits C.graphᶜ R u).card ≤ L := by
  let F := C.graphᶜ
  obtain ⟨u, hu, hmax⟩ :=
    exists_max_image U (fun u => (neighborhoodIn F R u).card) hU
  let A := neighborhoodIn F P u
  let B := neighborhoodIn F R u
  have hsum : (∑ v ∈ R, (neighborhoodIn F U v).card) =
      ∑ u ∈ U, (neighborhoodIn F R u).card := by
    calc
      _ = ∑ v ∈ R, ∑ u ∈ U, if F.Adj v u then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro v _
        exact (sum_boole (F.Adj v) U).symm
      _ = ∑ u ∈ U, ∑ v ∈ R, if F.Adj v u then (1 : ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro u _
        simp only [F.adj_comm _ u, neighborhoodIn, sum_boole, Nat.cast_id]
  have havg : d * R.card ≤ U.card * B.card := by
    calc
      _ = ∑ _v ∈ R, d := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ R, (neighborhoodIn F U v).card := sum_le_sum hcol
      _ = ∑ u ∈ U, (neighborhoodIn F R u).card := hsum
      _ ≤ ∑ _u ∈ U, B.card := sum_le_sum hmax
      _ = _ := by simp
  have hAP : A ⊆ P := filter_subset _ _
  have hBR : B ⊆ R := filter_subset _ _
  have hAB : Disjoint A B := hPR.mono hAP hBR
  have hpos' : ∀ v ∈ A ∪ B, c v = i := fun v hv => hpos v (union_subset_union hAP hBR hv)
  have hrows' (v : V) (hv : v ∈ A ∪ B) : F.Adj u v := by
    rcases mem_union.mp hv with hv | hv
    · exact (mem_filter.mp hv).2
    · exact (mem_filter.mp hv).2
  have hcross : edgesBetween F A B ⊆ edgesBetween F P R := by
    intro e he
    obtain ⟨hf, v, hv, w, hw, h⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hf, v, hAP hv, w, hBR hw, h⟩
  have hprod : A.card * B.card ≤ L + (edgesBetween F P R).card :=
    (missing_row_split_product_le C c i hi u (hzero u hu) A B hAB hpos' hrows').trans
      (Nat.add_le_add (hbad u hu) (card_le_card hcross))
  have hdeg : m + g ≤ A.card + B.card := by
    have h := hrow u hu
    change m + g ≤ ((P ∪ R).filter (F.Adj u)).card at h
    rw [filter_union] at h
    change m + g ≤ (A ∪ B).card at h
    rw [card_union_of_disjoint hAB] at h
    exact h
  have hsize : m ≤ B.card := by
    by_contra hn
    have ha : g ≤ A.card := by omega
    have hmul : d * R.card * g ≤ U.card * (A.card * B.card) := calc
      _ ≤ (U.card * B.card) * g := Nat.mul_le_mul_right g havg
      _ ≤ (U.card * B.card) * A.card := Nat.mul_le_mul_left _ ha
      _ = _ := by ac_rfl
    exact (not_le_of_gt hbudget) (hmul.trans (Nat.mul_le_mul_left _ hprod))
  exact ⟨u, hu, hsize, (positive_pivot_edits_le C c i hi u (hzero u hu) R
    (fun v hv => hpos v (mem_union_right _ hv))).trans (hbad u hu)⟩

#print axioms positive_pivot_edits_le
#print axioms missing_row_split_product_le
#print axioms positive_partner_overlap_le
#print axioms exists_large_partner_overlap
#print axioms positive_partner_row_edits_le
#print axioms exists_positive_pivot_of_crossing_budget

end
end DLP.PaperC
