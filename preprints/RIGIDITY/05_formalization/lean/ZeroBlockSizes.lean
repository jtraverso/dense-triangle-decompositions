import ZeroClassExtraction

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

omit [Fintype V] in
private theorem card_abs_diff_le_changed (A B : Finset V) :
    |(A.card : ℝ) - (B.card : ℝ)| ≤ (((A \ B) ∪ (B \ A)).card : ℝ) := by
  have hd : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have ha := card_sdiff_add_card_inter A B
  have hb := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hb
  have ha' : ((A \ B).card : ℝ) + (A ∩ B).card = A.card := by exact_mod_cast ha
  have hb' : ((B \ A).card : ℝ) + (A ∩ B).card = B.card := by exact_mod_cast hb
  rw [card_union_of_disjoint hd, Nat.cast_add]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (A \ B).card],
    by linarith [Nat.cast_nonneg (α := ℝ) (B \ A).card]⟩

omit [Fintype V] in
private theorem incidence_on_edit_pairs (U : Finset V) (E : Finset (Sym2 V)) :
    (∑ u ∈ U, ((E.filter (fun e => u ∈ e)).card : ℝ)) ≤ 2 * (E.card : ℝ) := by
  calc
    _ = ∑ u ∈ U, ∑ e ∈ E, if u ∈ e then (1 : ℝ) else 0 :=
      sum_congr rfl (fun u _ => (sum_boole (fun e => u ∈ e) E).symm)
    _ = ∑ e ∈ E, ∑ u ∈ U, if u ∈ e then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ _e ∈ E, (2 : ℝ) := by
      apply sum_le_sum
      intro e _
      rw [sum_boole]
      have hsub : U.filter (fun u => u ∈ e) ⊆ e.toFinset :=
        fun _ hu => Sym2.mem_toFinset.mpr (mem_filter.mp hu).2
      have hc : e.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> omega
      exact_mod_cast (card_le_card hsub).trans hc
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

omit [Fintype V] in
/-- Restricting the vertex set changes the closed degree at any retained
vertex by at most the number of discarded vertices. -/
theorem closed_degree_deviation_restrict (G : SimpleGraph V) (U W : Finset V)
    (hWU : W ⊆ U) (r : ℝ) :
    (∑ v ∈ W, |((pivotBlock G W v).card : ℝ) - r|) ≤
      (∑ v ∈ U, |((pivotBlock G U v).card : ℝ) - r|) + (W.card : ℝ) * (U \ W).card := by
  have hlocal (v : V) :
      |((pivotBlock G W v).card : ℝ) - ((pivotBlock G U v).card : ℝ)| ≤
        ((U \ W).card : ℝ) := by
    let A := pivotBlock G U v
    let B := pivotBlock G W v
    have hsub : B ⊆ A := by
      intro x hx
      obtain ⟨hw, hc⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hWU hw, hc⟩
    have hs : A \ B ⊆ U \ W := by
      intro x hx
      obtain ⟨ha, hb⟩ := mem_sdiff.mp hx
      obtain ⟨hu, hc⟩ := mem_filter.mp ha
      exact mem_sdiff.mpr ⟨hu, fun hw => hb (mem_filter.mpr ⟨hw, hc⟩)⟩
    have hc := card_sdiff_add_card_eq_card hsub
    have hcr : ((A \ B).card : ℝ) + (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hc
    have hn : ((B.card : ℝ) - (A.card : ℝ)) ≤ 0 := by
      linarith only [hcr, Nat.cast_nonneg (α := ℝ) (A \ B).card]
    have hr : ((A \ B).card : ℝ) ≤ ((U \ W).card : ℝ) := by exact_mod_cast card_le_card hs
    change |(B.card : ℝ) - (A.card : ℝ)| ≤ _
    rw [abs_of_nonpos hn]
    linarith only [hcr, hr]
  calc
    _ ≤ ∑ v ∈ W, (|((pivotBlock G U v).card : ℝ) - r| + ((U \ W).card : ℝ)) := by
      apply sum_le_sum
      intro v _
      exact (abs_sub_le _ ((pivotBlock G U v).card : ℝ) _).trans
        (by linarith only [hlocal v])
    _ = (∑ v ∈ W, |((pivotBlock G U v).card : ℝ) - r|) + (W.card : ℝ) * (U \ W).card := by
      simp [sum_add_distrib, nsmul_eq_mul]
    _ ≤ _ := add_le_add
      (sum_le_sum_of_subset_of_nonneg hWU (fun _ _ _ => abs_nonneg _)) le_rfl

set_option maxHeartbeats 400000 in
/-- The degree error of a clique block is paid by the original closed-degree
profile and at most two incidences per actual edited pair. -/
theorem extracted_block_size_mul_error_le (G : SimpleGraph V) (W R : Finset V)
    (blocks : Finset (Finset V)) (hdis : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hres : Disjoint (blocks.biUnion id) R) (hcover : blocks.biUnion id ∪ R = W)
    (B : Finset V) (hB : B ∈ blocks) (r : ℝ) :
    (B.card : ℝ) * |(B.card : ℝ) - r| ≤
      (∑ u ∈ W, |((pivotBlock G W u).card : ℝ) - r|) +
        2 * ((extractedBlockEdits G W R blocks).card : ℝ) := by
  let E := extractedBlockEdits G W R blocks
  let target := blocks.biUnion triEdges ∪ presentTripleEdges G R
  have hBW : B ⊆ W := by
    intro u hu
    rw [← hcover]
    exact mem_union_left _ (mem_biUnion.mpr ⟨B, hB, hu⟩)
  have hlocal (u : V) (hu : u ∈ B) :
      |(B.card : ℝ) - ((pivotBlock G W u).card : ℝ)| ≤
        ((E.filter (fun e => u ∈ e)).card : ℝ) := by
    let N := pivotBlock G W u
    have huN : u ∈ N := mem_filter.mpr ⟨hBW hu, Or.inl rfl⟩
    have hold (v : V) (hne : u ≠ v) :
        s(u,v) ∈ presentTripleEdges G W ↔ v ∈ N := by
      simp only [mem_presentTripleEdges, mem_triEdges, mem_edgeFinset, G.mem_edgeSet]
      change _ ↔ v ∈ W.filter (fun w => w = u ∨ G.Adj u w)
      simp [hne.symm, hBW hu, hne]
    have hnew (v : V) (hne : u ≠ v) : s(u,v) ∈ target ↔ v ∈ B := by
      constructor
      · intro ht
        rcases mem_union.mp ht with ht | ht
        · obtain ⟨B', hB', hp⟩ := mem_biUnion.mp ht
          obtain ⟨hu', hv', _⟩ := mem_triEdges.mp hp
          have he : B' = B := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hdis hB' hB hne') hu' hu
          exact he ▸ hv'
        · have huR := (mem_triEdges.mp ((mem_presentTripleEdges G R).mp ht).1).1
          exact False.elim (Finset.disjoint_left.mp hres
            (mem_biUnion.mpr ⟨B, hB, hu⟩) huR)
      · intro hv
        exact mem_union_left _ (mem_biUnion.mpr ⟨B, hB, mem_triEdges.mpr ⟨hu, hv, hne⟩⟩)
    let diff : Finset V := (B \ N) ∪ (N \ B)
    have hm : Set.MapsTo (fun v => s(u,v)) (↑diff : Set V) (E.filter (fun e => u ∈ e)) := by
      intro v hv
      change v ∈ (B \ N) ∪ (N \ B) at hv
      have hne : u ≠ v := by
        intro h
        subst v
        rcases mem_union.mp hv with h | h
        · exact (mem_sdiff.mp h).2 huN
        · exact (mem_sdiff.mp h).2 hu
      refine mem_filter.mpr ⟨?_, Sym2.mem_iff.mpr (Or.inl rfl)⟩
      change s(u,v) ∈ (presentTripleEdges G W \ target) ∪ (target \ presentTripleEdges G W)
      simp only [mem_union, mem_sdiff] at hv ⊢
      rw [hold v hne, hnew v hne]
      tauto
    have hi : Function.Injective (fun v : V => s(u,v)) := by
      intro v w h
      rcases Sym2.eq_iff.mp h with h | h
      · exact h.2
      · exact h.2.trans h.1
    have hc := card_le_card_of_injOn (fun v => s(u,v)) hm hi.injOn
    exact (card_abs_diff_le_changed B N).trans (by exact_mod_cast hc)
  calc
    _ = ∑ _u ∈ B, |(B.card : ℝ) - r| := by simp [nsmul_eq_mul]
    _ ≤ ∑ u ∈ B, (|((pivotBlock G W u).card : ℝ) - r| +
        ((E.filter (fun e => u ∈ e)).card : ℝ)) := by
      apply sum_le_sum
      intro u hu
      exact (abs_sub_le _ ((pivotBlock G W u).card : ℝ) _).trans
        (by linarith only [hlocal u hu])
    _ = _ + _ := sum_add_distrib
    _ ≤ _ := add_le_add (sum_le_sum_of_subset_of_nonneg hBW (fun _ _ _ => abs_nonneg _))
      (incidence_on_edit_pairs B E)

#print axioms closed_degree_deviation_restrict
#print axioms extracted_block_size_mul_error_le

end
end DLP.PaperC
