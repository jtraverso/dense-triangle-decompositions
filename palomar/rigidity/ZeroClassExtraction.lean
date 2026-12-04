module

public import ZeroClassPivot

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V]

private def edgeEdits (E F : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (E \ F) ∪ (F \ E)

/-- Make the extracted blocks cliques, keep the graph on the remainder,
and remove all edges between different parts. -/
def extractedBlockEdits (G : SimpleGraph V) (U R : Finset V)
    (blocks : Finset (Finset V)) : Finset (Sym2 V) :=
  edgeEdits (presentTripleEdges G U) (blocks.biUnion triEdges ∪ presentTripleEdges G R)

omit [Fintype V] in
private theorem edgeEdits_union_subset (A B C D : Finset (Sym2 V)) :
    edgeEdits (A ∪ C) (B ∪ D) ⊆ edgeEdits A B ∪ edgeEdits C D := by
  intro e
  simp only [edgeEdits, mem_union, mem_sdiff]
  tauto

private theorem mem_edgesBetween (G : SimpleGraph V) (S R : Finset V) (u v : V) :
    s(u,v) ∈ edgesBetween G S R ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∈ R) ∨ (v ∈ S ∧ u ∈ R)) := by
  unfold edgesBetween
  rw [mem_filter, mem_edgeFinset, G.mem_edgeSet]
  constructor
  · rintro ⟨ha, a, haS, b, hbR, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, Or.inl ⟨haS, hbR⟩⟩
    · exact ⟨ha, Or.inr ⟨haS, hbR⟩⟩
  · rintro ⟨ha, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨ha, u, hu, v, hv, rfl⟩
    · exact ⟨ha, v, hv, u, hu, Sym2.eq_swap⟩

private theorem presentTripleEdges_split (G : SimpleGraph V) (U S : Finset V) (hS : S ⊆ U) :
    presentTripleEdges G U =
      (presentTripleEdges G S ∪ edgesBetween G S (U \ S)) ∪ presentTripleEdges G (U \ S) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_presentTripleEdges, mem_edgesBetween, mem_union, mem_sdiff,
      mem_triEdges, mem_edgeFinset, G.mem_edgeSet]
    have hu := @hS u
    have hv := @hS v
    have hne : G.Adj u v → u ≠ v := fun h => h.ne
    tauto

private theorem extractedBlockEdits_step (G : SimpleGraph V) (U R : Finset V) (p : V)
    (blocks : Finset (Finset V)) :
    let S := pivotBlock G U p
    extractedBlockEdits G U R (insert S blocks) ⊆
      pivotEditPairs G U p ∪ extractedBlockEdits G (U \ S) R blocks := by
  intro S
  have hS : S ⊆ U := filter_subset _ _
  have hlocal : edgeEdits (presentTripleEdges G S ∪ edgesBetween G S (U \ S)) (triEdges S) ⊆
      pivotEditPairs G U p := by
    intro e
    change e ∈ edgeEdits (presentTripleEdges G S ∪ edgesBetween G S (U \ S)) (triEdges S) →
      e ∈ (triEdges S \ G.edgeFinset) ∪ edgesBetween G S (U \ S)
    simp only [edgeEdits, mem_presentTripleEdges, mem_union, mem_sdiff]
    tauto
  unfold extractedBlockEdits
  rw [biUnion_insert, union_assoc, presentTripleEdges_split G U S hS]
  exact (edgeEdits_union_subset _ _ _ _).trans
    (union_subset_union hlocal Subset.rfl)

set_option maxHeartbeats 400000 in
/-- Extract closed-neighborhood blocks until the remainder has no
pivot of size at least m. The edit budget counts actual graph pairs. -/
theorem capped_pivot_extraction (G : SimpleGraph V) (W : Finset V) (m L : ℕ)
    (hL : ∀ p ∈ W, ((inducedThreePaths G W).filter (fun T => p ∈ T)).card ≤ L) :
    ∃ (blocks : Finset (Finset V)) (R : Finset V),
      (blocks : Set (Finset V)).PairwiseDisjoint id ∧
      Disjoint (blocks.biUnion id) R ∧ blocks.biUnion id ∪ R = W ∧
      (∀ B ∈ blocks, m ≤ B.card) ∧ blocks.card * m ≤ W.card ∧
      (∀ p ∈ R, (pivotBlock G R p).card < m) ∧
      (extractedBlockEdits G W R blocks).card ≤ blocks.card * L := by
  suffices h : ∀ U : Finset V, U ⊆ W →
      ∃ (blocks : Finset (Finset V)) (R : Finset V),
        (blocks : Set (Finset V)).PairwiseDisjoint id ∧
        Disjoint (blocks.biUnion id) R ∧ blocks.biUnion id ∪ R = U ∧
        (∀ B ∈ blocks, m ≤ B.card) ∧ blocks.card * m ≤ U.card ∧
        (∀ p ∈ R, (pivotBlock G R p).card < m) ∧
        (extractedBlockEdits G U R blocks).card ≤ blocks.card * L by
    exact h W Subset.rfl
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hUW
    by_cases h : ∃ p ∈ U, m ≤ (pivotBlock G U p).card
    · obtain ⟨p, hp, hm⟩ := h
      let S := pivotBlock G U p
      let T := U \ S
      have hpS : p ∈ S := mem_filter.mpr ⟨hp, Or.inl rfl⟩
      have hSU : S ⊆ U := filter_subset _ _
      have hTU : T ⊆ U := sdiff_subset
      have hlt : T ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hTU, fun he =>
        (mem_sdiff.mp (he.symm ▸ hp)).2 hpS⟩
      obtain ⟨blocks, R, hdis, hres, hcover, hsize, hcount, hsmall, hedit⟩ :=
        ih T hlt (hTU.trans hUW)
      have hblockT : blocks.biUnion id ⊆ T := hcover ▸ subset_union_left
      have hRT : R ⊆ T := hcover ▸ subset_union_right
      have hST : Disjoint S T := Finset.disjoint_left.mpr
        (fun _ hx hy => (mem_sdiff.mp hy).2 hx)
      have hSX : Disjoint S (blocks.biUnion id) := hST.mono_right hblockT
      have hSnew : S ∉ blocks := by
        intro hs
        exact Finset.disjoint_left.mp hSX hpS (mem_biUnion.mpr ⟨S, hs, hpS⟩)
      have hsub (B : Finset V) (hB : B ∈ blocks) : B ⊆ blocks.biUnion id :=
        fun _ hx => mem_biUnion.mpr ⟨B, hB, hx⟩
      refine ⟨insert S blocks, R, ?_, ?_, ?_, ?_, ?_, hsmall, ?_⟩
      · intro B hB Q hQ hne
        rcases mem_insert.mp hB with rfl | hB <;> rcases mem_insert.mp hQ with rfl | hQ
        · exact (hne rfl).elim
        · exact hSX.mono_right (hsub Q hQ)
        · exact hSX.symm.mono_left (hsub B hB)
        · exact hdis hB hQ hne
      · rw [biUnion_insert, disjoint_union_left]
        exact ⟨hST.mono_right hRT, hres⟩
      · rw [biUnion_insert, union_assoc, hcover]
        exact union_sdiff_of_subset hSU
      · intro B hB
        rcases mem_insert.mp hB with rfl | hB
        · exact hm
        · exact hsize B hB
      · rw [card_insert_of_notMem hSnew, Nat.add_mul, one_mul]
        have hc := card_sdiff_add_card_eq_card hSU
        exact (add_le_add hcount hm).trans_eq hc
      · have h1 := pivot_edit_count_le_paths G U hp
        have h2 : ((inducedThreePaths G U).filter (fun X => p ∈ X)).card ≤
            ((inducedThreePaths G W).filter (fun X => p ∈ X)).card := by
          apply card_le_card
          intro X hX
          obtain ⟨hU, hx⟩ := mem_filter.mp hX
          exact mem_filter.mpr ⟨inducedThreePaths_mono G hUW hU, hx⟩
        have hlocal := h1.trans (h2.trans (hL p (hUW hp)))
        have hh := card_le_card (extractedBlockEdits_step G U R p blocks)
        rw [card_insert_of_notMem hSnew, Nat.add_mul, one_mul]
        exact (hh.trans (card_union_le _ _)).trans
          (by simpa [add_comm] using add_le_add hlocal hedit)
    · refine ⟨∅, U, by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
      · intro p hp
        exact lt_of_not_ge (fun hm => h ⟨p, hp, hm⟩)
      · simp [extractedBlockEdits, edgeEdits]

/-- If the original closed neighborhoods exceed the stopping threshold
by a gap, each residual vertex uses at least that many crossing edits. -/
theorem residual_card_mul_gap_le_edits (G : SimpleGraph V) (W R : Finset V)
    (blocks : Finset (Finset V)) (m gap : ℕ)
    (hres : Disjoint (blocks.biUnion id) R) (hcover : blocks.biUnion id ∪ R = W)
    (hdegree : ∀ p ∈ W, m + gap ≤ (pivotBlock G W p).card)
    (hsmall : ∀ p ∈ R, (pivotBlock G R p).card < m) :
    R.card * gap ≤ (extractedBlockEdits G W R blocks).card := by
  let lost (p : V) := pivotBlock G W p \ pivotBlock G R p
  have hRW : R ⊆ W := hcover ▸ subset_union_right
  have hlost (p : V) (hp : p ∈ R) : gap ≤ (lost p).card := by
    have hsub : pivotBlock G R p ⊆ pivotBlock G W p := by
      intro v hv
      obtain ⟨hvR, h⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hRW hvR, h⟩
    have hlarge := hdegree p (hRW hp)
    have hlt := hsmall p hp
    have hc := card_sdiff_add_card_eq_card hsub
    change gap ≤ (pivotBlock G W p \ pivotBlock G R p).card
    omega
  have hedge (p v : V) (hp : p ∈ R) (hv : v ∈ lost p) :
      v ∈ W ∧ v ∉ R ∧ G.Adj p v := by
    obtain ⟨hvW, hnot⟩ := mem_sdiff.mp hv
    obtain ⟨hW, hrel⟩ := mem_filter.mp hvW
    have hn : v ∉ R := fun h => hnot (mem_filter.mpr ⟨h, hrel⟩)
    exact ⟨hW, hn, hrel.resolve_left (fun h => hn (h.symm ▸ hp))⟩
  let f (x : Σ _ : V, V) := s(x.1,x.2)
  have hm : Set.MapsTo f (R.sigma lost) (extractedBlockEdits G W R blocks) := by
    rintro ⟨p,v⟩ h
    obtain ⟨hp, hv⟩ := mem_sigma.mp h
    obtain ⟨hW, hn, ha⟩ := hedge p v hp hv
    apply mem_union_left
    apply mem_sdiff.mpr
    refine ⟨(mem_presentTripleEdges G W).mpr
      ⟨mem_triEdges.mpr ⟨hRW hp, hW, ha.ne⟩, mem_edgeFinset.mpr (G.mem_edgeSet.mpr ha)⟩, ?_⟩
    intro he
    rcases mem_union.mp he with he | he
    · obtain ⟨B, hB, hpv⟩ := mem_biUnion.mp he
      exact Finset.disjoint_left.mp hres
        (mem_biUnion.mpr ⟨B, hB, (mem_triEdges.mp hpv).1⟩) hp
    · exact hn (mem_triEdges.mp ((mem_presentTripleEdges G R).mp he).1).2.1
  have hi : (R.sigma lost : Set (Σ _ : V, V)).InjOn f := by
    rintro ⟨p,u⟩ hpu ⟨q,v⟩ hqv he
    obtain ⟨hp, hu⟩ := mem_sigma.mp hpu
    have hq : q ∈ R := (mem_sigma.mp hqv).1
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rfl
    · have hs' : u = q := hs
      exact False.elim ((hedge p u hp hu).2.1 (hs'.symm ▸ hq))
  calc
    _ = ∑ _p ∈ R, gap := by simp
    _ ≤ ∑ p ∈ R, (lost p).card := sum_le_sum (fun p hp => hlost p hp)
    _ = (R.sigma lost).card := (card_sigma _ _).symm
    _ ≤ _ := card_le_card_of_injOn f hm hi

private theorem induced_path_load_sum (G : SimpleGraph V) (U : Finset V) :
    (∑ p ∈ U, ((inducedThreePaths G U).filter (fun T => p ∈ T)).card) =
      3 * (inducedThreePaths G U).card := by
  let paths := inducedThreePaths G U
  calc
    _ = ∑ p ∈ U, ∑ T ∈ paths, if p ∈ T then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro p _
      simp only [sum_boole, Nat.cast_id, paths]
    _ = ∑ T ∈ paths, ∑ p ∈ U, if p ∈ T then (1 : ℕ) else 0 := sum_comm
    _ = ∑ _T ∈ paths, (3 : ℕ) := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp (mem_filter.mp hT).1
      have hU : U.filter (fun p => p ∈ T) = T := by
        ext p
        exact mem_filter.trans ⟨fun h => h.2, fun hp => ⟨hsub hp, hp⟩⟩
      rw [sum_boole, Nat.cast_id, hU, hc]
    _ = _ := by simp [paths, mul_comm]

/-- Discard vertices with too many paths and keep the pivot cap on the
induced graph of what remains. The discarded vertices pay for their incidences. -/
theorem prune_high_path_load (G : SimpleGraph V) (U : Finset V) (L : ℕ) :
    ∃ W : Finset V, W ⊆ U ∧ (U \ W).card * (L + 1) ≤ 3 * (inducedThreePaths G U).card ∧
      ∀ p ∈ W, ((inducedThreePaths G W).filter (fun T => p ∈ T)).card ≤ L := by
  let load (p : V) := ((inducedThreePaths G U).filter (fun T => p ∈ T)).card
  let B := U.filter (fun p => L < load p)
  let W := U \ B
  have hWU : W ⊆ U := sdiff_subset
  refine ⟨W, hWU, ?_, ?_⟩
  · have hB : U \ W = B := by
      ext p
      simp only [mem_sdiff, W, B, mem_filter]
      tauto
    rw [hB]
    calc
      _ = ∑ _p ∈ B, (L + 1) := by simp
      _ ≤ ∑ p ∈ B, load p :=
        sum_le_sum (fun p hp => Nat.succ_le_of_lt (mem_filter.mp hp).2)
      _ ≤ ∑ p ∈ U, load p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := induced_path_load_sum G U
  · intro p hp
    have hb : p ∉ B := (mem_sdiff.mp hp).2
    have hl : load p ≤ L := le_of_not_gt (fun hp' => hb (mem_filter.mpr ⟨hWU hp, hp'⟩))
    refine (card_le_card ?_).trans hl
    intro T hT
    obtain ⟨hpath, hpT⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨inducedThreePaths_mono G hWU hpath, hpT⟩

#print axioms capped_pivot_extraction
#print axioms residual_card_mul_gap_le_edits
#print axioms prune_high_path_load

end
end DLP.PaperC
