import LeeZeroProfile
import ZeroBlockSizes

namespace DLP.PaperC

open Finset SimpleGraph DLP.S2GraphBridge SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

/-- Simultaneous pruning for path load and degree deviation. Degrees
in the cap are measured before pruning. -/
theorem prune_degree_and_paths (G : SimpleGraph V) (U : Finset V) (r t : ℝ)
    (ht : 0 < t) (L : ℕ) :
    ∃ W : Finset V, W ⊆ U ∧
      ((U \ W).card : ℝ) ≤
        3 * ((inducedThreePaths G U).card : ℝ) / ((L : ℝ) + 1) +
          (∑ v ∈ U, |((pivotBlock G U v).card : ℝ) - r|) / t ∧
      (∀ p ∈ W, ((inducedThreePaths G W).filter (fun T => p ∈ T)).card ≤ L) ∧
      ∀ v ∈ W, |((pivotBlock G U v).card : ℝ) - r| ≤ t := by
  obtain ⟨P, hP, hpath, hcap⟩ := prune_high_path_load G U L
  let dev (v : V) := |((pivotBlock G U v).card : ℝ) - r|
  let W := P.filter fun v => dev v ≤ t
  have hWP : W ⊆ P := filter_subset _ _
  have hWU := hWP.trans hP
  have hbad : ((P \ W).card : ℝ) * t ≤ ∑ v ∈ U, dev v := by
    calc
      _ = ∑ _v ∈ P \ W, t := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ P \ W, dev v := by
        apply sum_le_sum
        intro v hv
        obtain ⟨hp, hn⟩ := mem_sdiff.mp hv
        exact (lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hp, h⟩))).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans hP) (fun _ _ _ => abs_nonneg _)
  have hcount : (U \ W).card = (U \ P).card + (P \ W).card := by
    have h₁ := card_sdiff_add_card_eq_card hWU
    have h₂ := card_sdiff_add_card_eq_card hP
    have h₃ := card_sdiff_add_card_eq_card hWP
    omega
  have hpc : ((U \ P).card : ℝ) ≤
      3 * ((inducedThreePaths G U).card : ℝ) / ((L : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)).2
    exact_mod_cast hpath
  refine ⟨W, hWU, ?_, ?_, fun v hv => (mem_filter.mp hv).2⟩
  · rw [hcount, Nat.cast_add]
    exact add_le_add hpc ((le_div_iff₀ ht).2 hbad)
  · intro p hp
    refine (card_le_card ?_).trans (hcap p (hWP hp))
    intro T hT
    obtain ⟨hT, hpT⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨inducedThreePaths_mono G hWP hT, hpT⟩

/-- The Lee zero-class profile controls the size of every actual block
extracted on the retained set. -/
theorem lee_zero_extracted_block_sizes (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (W : Finset V) (hW : W ⊆ zeroColorVertices c) (m L : ℕ)
    (hcap : ∀ p ∈ W, ((inducedThreePaths C.graphᶜ W).filter (fun T => p ∈ T)).card ≤ L) :
    let s : ℝ := 2 * (D : ℝ) + 4 * (M : ℝ) - Fintype.card V
    let a : ℝ := Fintype.card (ColourClass c 0)
    ∃ (blocks : Finset (Finset V)) (R : Finset V),
      (blocks : Set (Finset V)).PairwiseDisjoint id ∧
      Disjoint (blocks.biUnion id) R ∧ blocks.biUnion id ∪ R = W ∧
      (∀ B ∈ blocks, m ≤ B.card) ∧ blocks.card * m ≤ W.card ∧
      (∀ p ∈ R, (pivotBlock C.graphᶜ R p).card < m) ∧
      (extractedBlockEdits C.graphᶜ W R blocks).card ≤ blocks.card * L ∧
      (∀ g : ℕ, (∀ p ∈ W, m + g ≤ (pivotBlock C.graphᶜ W p).card) →
        R.card * g ≤ blocks.card * L) ∧
      ∀ B ∈ blocks, (B.card : ℝ) * |(B.card : ℝ) - (D : ℝ) / 4| ≤
        7 * a * s + (W.card : ℝ) * (zeroColorVertices c \ W).card + 2 * (blocks.card : ℝ) * L := by
  intro s a
  obtain ⟨blocks, R, hpair, hres, hcover, hsize, hcount, hsmall, hedit⟩ :=
    capped_pivot_extraction C.graphᶜ W m L hcap
  refine ⟨blocks, R, hpair, hres, hcover, hsize, hcount, hsmall, hedit, ?_, ?_⟩
  · intro g hdegree
    exact (residual_card_mul_gap_le_edits C.graphᶜ W R blocks m g hres hcover hdegree hsmall).trans hedit
  intro B hB
  have hprofile := (lee_zero_degree_profile C c hface D M hclass hD hM).2.2
  have hrestrict := closed_degree_deviation_restrict C.graphᶜ (zeroColorVertices c) W hW ((D : ℝ) / 4)
  have hbudget : ((extractedBlockEdits C.graphᶜ W R blocks).card : ℝ) ≤
      (blocks.card : ℝ) * L := by exact_mod_cast hedit
  have hh := extracted_block_size_mul_error_le C.graphᶜ W R blocks hpair hres hcover B hB ((D : ℝ) / 4)
  have hscale := mul_le_mul_of_nonneg_left hbudget (by norm_num : (0 : ℝ) ≤ 2)
  change (∑ u ∈ zeroColorVertices c,
      |((pivotBlock C.graphᶜ (zeroColorVertices c) u).card : ℝ) - (D : ℝ) / 4|) ≤ 7 * a * s at hprofile
  linarith only [hh, hrestrict, hprofile, hscale]

#print axioms prune_degree_and_paths
#print axioms lee_zero_extracted_block_sizes

end
end DLP.PaperC
