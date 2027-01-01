module

public import PublishedLimit

@[expose] public section

noncomputable section
namespace DLP.Published
open Finset

/-- The threshold on complexes whose graph is exactly the two-shadow of the faces. -/
def STSShadowBound (ε c : ℝ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
    N ≤ Fintype.card V → (∀ u v, C.graph.Adj u v → (C.link u v).Nonempty) →
    (∀ v, (1 - ε) * (C.order - 1) ≤ C.degree v) →
    (∀ u v, C.graph.Adj u v → c * (C.order - 2) ≤ ((C.link u v).card : ℝ)) → Fractional C

private theorem STSBound.shadow {ε c : ℝ} (h : STSBound ε c) : STSShadowBound ε c := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun C hn _ hd hl => hN C hn hd hl⟩

private theorem STSShadowBound.of_le {ε c d : ℝ} (hcd : c ≤ d)
    (h : STSShadowBound ε c) : STSShadowBound ε d := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max 2 N, ?_⟩
  intro V _ _ C hn hshadow hd hl
  have hn₂ : (2 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_left 2 N).trans hn
  refine hN C ((le_max_right 2 N).trans hn) hshadow hd fun u v huv => ?_
  exact (mul_le_mul_of_nonneg_right hcd (sub_nonneg.mpr hn₂)).trans (hl u v huv)

theorem stsBound_iff_shadow {ε c : ℝ} (hc : 0 < c) : STSBound ε c ↔ STSShadowBound ε c := by
  refine ⟨STSBound.shadow, ?_⟩
  rintro ⟨N, hN⟩
  refine ⟨max 3 N, ?_⟩
  intro V _ _ C hn hd hl
  have hn₃ : (3 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_left 3 N).trans hn
  refine hN C ((le_max_right 3 N).trans hn) (fun u v huv => ?_) hd hl
  have hpos := (mul_pos hc (show 0 < C.order - 2 by linarith)).trans_le (hl u v huv)
  exact card_pos.mp (by exact_mod_cast hpos)

/-- Using actual hypergraph shadows gives precisely the same fractional threshold,
including the infimum at zero. -/
theorem fractionalSTSThreshold_eq_shadow (ε : ℝ) : fractionalSTSThreshold ε =
    sInf {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSShadowBound ε c} := by
  let A := {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSBound ε c}
  let B := {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSShadowBound ε c}
  have hA : A.Nonempty := ⟨1, ⟨⟨by norm_num, le_rfl⟩, stsBound_one ε⟩⟩
  have hB : B.Nonempty := ⟨1, ⟨⟨by norm_num, le_rfl⟩, (stsBound_one ε).shadow⟩⟩
  have hAlow : BddBelow A := ⟨0, fun _ hc => hc.1.1⟩
  have hBlow : BddBelow B := ⟨0, fun _ hc => hc.1.1⟩
  change sInf A = sInf B
  apply le_antisymm
  · apply le_csInf hB
    rintro c ⟨hc, hcb⟩
    rcases hc.1.eq_or_lt with hzero | hpos
    · subst c
      by_contra! hpos
      let a : ℝ := min (sInf A / 2) (1/2)
      have ha : 0 < a := lt_min (by positivity) (by norm_num)
      have hupper : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
      have hmem : a ∈ A := ⟨⟨ha.le, hupper⟩, (stsBound_iff_shadow ha).mpr (hcb.of_le ha.le)⟩
      have := (csInf_le hAlow hmem).trans (min_le_left (sInf A / 2) (1/2))
      linarith
    · exact csInf_le hAlow ⟨hc, (stsBound_iff_shadow hpos).mpr hcb⟩
  · apply le_csInf hA
    intro c hc
    exact csInf_le hBlow ⟨hc.1, hc.2.shadow⟩

end DLP.Published

#print axioms DLP.Published.stsBound_iff_shadow
#print axioms DLP.Published.fractionalSTSThreshold_eq_shadow
