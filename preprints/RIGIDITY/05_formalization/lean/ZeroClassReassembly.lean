import ZeroClassBlockProfile

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle DLP.S2GraphBridge SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

set_option maxHeartbeats 600000 in
/-- Add the unassigned vertices to one block. Only pairs incident with
those vertices can incur edits beyond the original extraction. -/
theorem reassemble_extracted_blocks (G : SimpleGraph V) (U W R : Finset V)
    (hWU : W ⊆ U) (blocks : Finset (Finset V))
    (hpair : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hres : Disjoint (blocks.biUnion id) R) (hcover : blocks.biUnion id ∪ R = W)
    (hblocks : blocks.Nonempty) (m : ℕ) (hsize : ∀ B ∈ blocks, m ≤ B.card) :
    ∃ final : Finset (Finset V),
      (final : Set (Finset V)).PairwiseDisjoint id ∧ final.biUnion id = U ∧
      final.card = blocks.card ∧ (∀ B ∈ final, m ≤ B.card) ∧
      (extractedBlockEdits G U ∅ final).card ≤
        (extractedBlockEdits G W R blocks).card + U.card * ((U \ W).card + R.card) := by
  obtain ⟨A, hA⟩ := hblocks
  let P := blocks.biUnion id
  let Q := U \ P
  let enlarge (B : Finset V) := if B = A then B ∪ Q else B
  let final := blocks.image enlarge
  have hPW : P ⊆ W := hcover ▸ subset_union_left
  have hRW : R ⊆ W := hcover ▸ subset_union_right
  have hsub (B : Finset V) (hB : B ∈ blocks) : B ⊆ P :=
    fun _ hv => mem_biUnion.mpr ⟨B, hB, hv⟩
  have hold (B : Finset V) : B ⊆ enlarge B := by
    by_cases h : B = A
    · simp [enlarge, h]
    · simp [enlarge, h]
  have hkeep (B : Finset V) (v : V) (hv : v ∉ Q) : v ∈ enlarge B ↔ v ∈ B := by
    by_cases h : B = A <;> simp [enlarge, h, hv]
  have henlarge (B : Finset V) (hB : B ∈ blocks) : enlarge B ⊆ U := by
    have hBU := (hsub B hB).trans (hPW.trans hWU)
    by_cases h : B = A
    · simpa [enlarge, h] using (union_subset hBU (sdiff_subset : Q ⊆ U))
    · simpa [enlarge, h] using hBU
  have honly (B : Finset V) (hB : B ∈ blocks) {v : V}
      (hv : v ∈ Q) (hvB : v ∈ enlarge B) : B = A := by
    by_contra h
    exact (mem_sdiff.mp hv).2 (hsub B hB (by simpa [enlarge, h] using hvB))
  have hfinalpair : (final : Set (Finset V)).PairwiseDisjoint id := by
    intro B hB C hC hne
    obtain ⟨B', hB', rfl⟩ := mem_image.mp (show B ∈ final from hB)
    obtain ⟨C', hC', rfl⟩ := mem_image.mp (show C ∈ final from hC)
    have hne' : B' ≠ C' := fun h => hne (congrArg enlarge h)
    apply Finset.disjoint_left.mpr
    intro v hvB hvC
    by_cases hv : v ∈ Q
    · exact hne' ((honly B' hB' hv hvB).trans (honly C' hC' hv hvC).symm)
    · exact Finset.disjoint_left.mp (hpair hB' hC' hne')
        ((hkeep B' v hv).mp hvB) ((hkeep C' v hv).mp hvC)
  have hfinalcover : final.biUnion id = U := by
    ext v
    constructor
    · intro hv
      obtain ⟨S, hS, hvS⟩ := mem_biUnion.mp hv
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hS
      exact henlarge B hB hvS
    · intro hv
      by_cases h : v ∈ P
      · obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨enlarge B, mem_image.mpr ⟨B, hB, rfl⟩, hold B hvB⟩
      · have hvQ : v ∈ Q := mem_sdiff.mpr ⟨hv, h⟩
        refine mem_biUnion.mpr ⟨enlarge A, mem_image.mpr ⟨A, hA, rfl⟩, ?_⟩
        simpa [enlarge] using (mem_union_right A hvQ)
  have hcount : final.card = blocks.card := by
    apply card_image_of_injOn
    intro B hB C hC he
    ext v
    by_cases hv : v ∈ Q
    · have hvB : v ∉ B := fun hh => (mem_sdiff.mp hv).2 (hsub B hB hh)
      have hvC : v ∉ C := fun hh => (mem_sdiff.mp hv).2 (hsub C hC hh)
      simp [hvB, hvC]
    · rw [← hkeep B v hv, ← hkeep C v hv, he]
  have hQ : Q = (U \ W) ∪ R := by
    ext v
    change v ∈ U \ P ↔ v ∈ (U \ W) ∪ R
    simp only [mem_sdiff, mem_union]
    have hW : v ∈ P ∨ v ∈ R ↔ v ∈ W := by rw [← mem_union, hcover]
    have hn : ¬(v ∈ P ∧ v ∈ R) :=
      fun h => Finset.disjoint_left.mp hres h.1 h.2
    have hU : v ∈ W → v ∈ U := fun h => hWU h
    tauto
  have hdis : Disjoint (U \ W) R :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (hRW h₂)
  have hqcard : Q.card = (U \ W).card + R.card := by rw [hQ, card_union_of_disjoint hdis]
  let incident := (Q ×ˢ U).image fun p => s(p.1,p.2)
  have hincident : incident.card ≤ U.card * Q.card := by
    simpa [incident, card_product, Nat.mul_comm] using
      (card_image_le (s := Q ×ˢ U) (f := fun p => s(p.1,p.2)))
  let E := extractedBlockEdits G W R blocks
  have hedits : extractedBlockEdits G U ∅ final ⊆ E ∪ incident := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      let oldU := presentTripleEdges G U
      let newU := final.biUnion triEdges ∪ presentTripleEdges G ∅
      change s(u,v) ∈ (oldU \ newU) ∪ (newU \ oldU) at he
      have hUold : s(u,v) ∈ oldU → u ∈ U ∧ v ∈ U := fun h =>
        let hp := mem_triEdges.mp ((mem_presentTripleEdges G U).mp h).1
        ⟨hp.1, hp.2.1⟩
      have hUnew : s(u,v) ∈ newU → u ∈ U ∧ v ∈ U := by
        intro h
        rcases mem_union.mp h with h | h
        · obtain ⟨S, hS, hp⟩ := mem_biUnion.mp h
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hS
          obtain ⟨hu, hv, _⟩ := mem_triEdges.mp hp
          exact ⟨henlarge B hB hu, henlarge B hB hv⟩
        · exact False.elim (notMem_empty u (mem_triEdges.mp
            ((mem_presentTripleEdges G ∅).mp h).1).1)
      have hUV : u ∈ U ∧ v ∈ U := by
        rcases mem_union.mp he with h | h
        · exact hUold (mem_sdiff.mp h).1
        · exact hUnew (mem_sdiff.mp h).1
      by_cases hu : u ∈ Q
      · exact mem_union_right _ (mem_image.mpr
          ⟨(u,v), mem_product.mpr ⟨hu, hUV.2⟩, rfl⟩)
      by_cases hv : v ∈ Q
      · exact mem_union_right _ (mem_image.mpr
          ⟨(v,u), mem_product.mpr ⟨hv, hUV.1⟩, Sym2.eq_swap⟩)
      have huP : u ∈ P := by by_contra h; exact hu (mem_sdiff.mpr ⟨hUV.1, h⟩)
      have hvP : v ∈ P := by by_contra h; exact hv (mem_sdiff.mpr ⟨hUV.2, h⟩)
      have hsameOld : s(u,v) ∈ oldU ↔ s(u,v) ∈ presentTripleEdges G W := by
        simp only [oldU, mem_presentTripleEdges, mem_triEdges]
        simp [hUV.1, hUV.2, hPW huP, hPW hvP]
      have hsameBlocks : s(u,v) ∈ final.biUnion triEdges ↔
          s(u,v) ∈ blocks.biUnion triEdges := by
        simp only [mem_biUnion, mem_triEdges]
        constructor
        · rintro ⟨S, hS, huS, hvS, hne⟩
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hS
          exact ⟨B, hB, (hkeep B u hu).mp huS, (hkeep B v hv).mp hvS, hne⟩
        · rintro ⟨B, hB, huB, hvB, hne⟩
          exact ⟨enlarge B, mem_image.mpr ⟨B, hB, rfl⟩, hold B huB, hold B hvB, hne⟩
      have hnil : s(u,v) ∉ presentTripleEdges G ∅ := fun h =>
        notMem_empty u (mem_triEdges.mp ((mem_presentTripleEdges G ∅).mp h).1).1
      have hrem : s(u,v) ∉ presentTripleEdges G R := fun h =>
        Finset.disjoint_left.mp hres huP
          (mem_triEdges.mp ((mem_presentTripleEdges G R).mp h).1).1
      have hsameNew : s(u,v) ∈ newU ↔ s(u,v) ∈ blocks.biUnion triEdges ∪
          presentTripleEdges G R := by simp [newU, hsameBlocks, hnil, hrem]
      apply mem_union_left
      change s(u,v) ∈
        (presentTripleEdges G W \ (blocks.biUnion triEdges ∪ presentTripleEdges G R)) ∪
        ((blocks.biUnion triEdges ∪ presentTripleEdges G R) \ presentTripleEdges G W)
      simpa only [mem_union, mem_sdiff, hsameOld, hsameNew] using he
  refine ⟨final, hfinalpair, hfinalcover, hcount, ?_, ?_⟩
  · intro B hB
    obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
    exact (hsize B' hB').trans (card_le_card (hold B'))
  · rw [← hqcard]
    exact ((card_le_card hedits).trans (card_union_le E incident)).trans
      (Nat.add_le_add_left hincident E.card)

set_option maxHeartbeats 500000 in
/-- With compatible pruning and pivot thresholds, the entire zero class is
partitioned. The real-valued edit budget keeps the threshold choices exact. -/
theorem lee_zero_full_partition (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (t K : ℝ) (ht : 0 < t) (m g L : ℕ) (hm : 0 < m) (hg : 0 < g) :
    let U := zeroColorVertices c
    let a : ℝ := U.card
    let s : ℝ := 2 * (D : ℝ) + 4 * (M : ℝ) - Fintype.card V
    3 * ((inducedThreePaths C.graphᶜ U).card : ℝ) / ((L : ℝ) + 1) + 7 * a * s / t ≤ K →
    K < a → (m : ℝ) + (g : ℝ) + t + K ≤ (D : ℝ) / 4 →
    ∃ final : Finset (Finset V),
      (final : Set (Finset V)).PairwiseDisjoint id ∧ final.biUnion id = U ∧
      (∀ B ∈ final, B.Nonempty ∧ m ≤ B.card) ∧ final.card * m ≤ U.card ∧
      let budget := (final.card : ℝ) * L + a * (K + (final.card : ℝ) * L / g)
      ((extractedBlockEdits C.graphᶜ U ∅ final).card : ℝ) ≤ budget ∧
      ∀ B ∈ final, (B.card : ℝ) * |(B.card : ℝ) - (D : ℝ) / 4| ≤ 7 * a * s + 2 * budget := by
  intro U a s hK hnon hfloor
  have hcard : U.card = Fintype.card (ColourClass c 0) := by
    exact (Fintype.card_of_subtype U (fun u => by simp [U, zeroColorVertices])).symm
  have hprofile := (lee_zero_degree_profile C c hface D M hclass hD hM).2.2
  rw [← hcard] at hprofile
  obtain ⟨W, hWU, hcost, hcap, hdev⟩ := prune_degree_and_paths C.graphᶜ U ((D : ℝ) / 4) t ht L
  have hdiscard : ((U \ W).card : ℝ) ≤ K :=
    (hcost.trans (add_le_add_right (div_le_div_of_nonneg_right hprofile ht.le) _)).trans hK
  have hW : W.Nonempty := by
    by_contra h
    have hempty := not_nonempty_iff_eq_empty.mp h
    have hle : a ≤ K := by simpa [hempty, a] using hdiscard
    exact (not_le_of_gt hnon) hle
  have hdegree (p : V) (hp : p ∈ W) : m + g ≤ (pivotBlock C.graphᶜ W p).card := by
    let N := pivotBlock C.graphᶜ U p
    let NW := pivotBlock C.graphᶜ W p
    have hsub : N ⊆ NW ∪ (U \ W) := by
      intro v hv
      simp only [N, pivotBlock, mem_filter] at hv
      by_cases h : v ∈ W
      · apply mem_union_left
        simpa only [NW, pivotBlock, mem_filter] using (And.intro h hv.2)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hv.1, h⟩)
    have hn : (N.card : ℝ) ≤ (NW.card : ℝ) + (U \ W).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le NW (U \ W))
    have hdevp : |(N.card : ℝ) - (D : ℝ) / 4| ≤ t := hdev p hp
    have hreal : (m : ℝ) + (g : ℝ) ≤ (NW.card : ℝ) := by
      linarith only [hfloor, hdiscard, hn, (abs_le.mp hdevp).1]
    exact_mod_cast hreal
  obtain ⟨blocks, R, hpair, hres, hcover, hsize, hcount, hsmall, hedit⟩ :=
    capped_pivot_extraction C.graphᶜ W m L hcap
  have hblocks : blocks.Nonempty := by
    by_contra h
    have hempty := not_nonempty_iff_eq_empty.mp h
    have hRW : R = W := by simpa [hempty] using hcover
    obtain ⟨p, hp⟩ := hW
    have hsmallp := hsmall p (hRW.symm ▸ hp)
    rw [hRW] at hsmallp
    exact (not_le_of_gt hsmallp) ((Nat.le_add_right m g).trans (hdegree p hp))
  have hrest : (R.card : ℝ) ≤ (blocks.card : ℝ) * L / g := by
    apply (le_div_iff₀ (by exact_mod_cast hg : (0 : ℝ) < g)).2
    have hr := residual_card_mul_gap_le_edits C.graphᶜ W R blocks m g hres hcover hdegree hsmall
    exact_mod_cast hr.trans hedit
  obtain ⟨final, hfdis, hfcover, hfcount, hfsize, hfedit⟩ :=
    reassemble_extracted_blocks C.graphᶜ U W R hWU blocks hpair hres hcover hblocks m hsize
  refine ⟨final, hfdis, hfcover, ?_, ?_, ?_⟩
  · intro B hB
    exact ⟨card_pos.mp (Nat.lt_of_lt_of_le hm (hfsize B hB)), hfsize B hB⟩
  · rw [hfcount]
    exact hcount.trans (card_le_card hWU)
  have hedit' : ((extractedBlockEdits C.graphᶜ U ∅ final).card : ℝ) ≤
      (blocks.card : ℝ) * L + a * (((U \ W).card : ℝ) + R.card) := by
    have h := hfedit.trans (Nat.add_le_add_right hedit _)
    dsimp only [a]
    exact_mod_cast h
  have hfull := hedit'.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add hdiscard hrest) (by positivity : 0 ≤ a)) _)
  refine ⟨by simpa only [hfcount] using hfull, ?_⟩
  intro B hB
  have hBerr := extracted_block_size_mul_error_le C.graphᶜ U ∅ final hfdis
    (by simp) (by simpa using hfcover) B hB ((D : ℝ) / 4)
  simp only [hfcount]
  linarith only [hBerr, hprofile, hfull]

#print axioms reassemble_extracted_blocks
#print axioms lee_zero_full_partition

end
end DLP.PaperC
