module

public import LeeZeroAverages
public import DenseSignConcentration
public import ZeroClassPaths
public import RecognitionBudgets

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph DLP.Structural DLP.S2GraphBridge SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

private def leeData_of_host (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) :
    LeeData C.graph c where
  D := D
  M := M
  large i := by have h := hclass i; omega
  missing u := by
    change (DLP.S11Density.closedMissing C.graph u).card ≤ D
    rw [closedMissing_card_eq]
    exact hD u
  completion i j u v huv := by
    let k := leeCompletion i j
    let f : ColourClass c k ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let N := univ.filter (fun w : ColourClass c k => C.graph.Adj u.val w.val ∧ C.graph.Adj v.val w.val)
    have hsub : N.map f ⊆ C.missing u.val v.val := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hw
      obtain ⟨hua, hva⟩ := (mem_filter.mp ha).2
      change a.val ∈ C.missing u.val v.val
      refine mem_sdiff.mpr ⟨C.mem_common.mpr ⟨hua, hva⟩, ?_⟩
      intro hl
      have ht := C.mem_link.mp hl
      have hs : color (c u.val) + color (c v.val) + color (c a.val) = 0 :=
        (color_sum_zero_iff_lee_completion _ _ _).mpr (by
          rw [u.property, v.property]
          exact a.property)
      exact (show color (c u.val) + color (c v.val) + color (c a.val) ≠ 0 from by
        simpa [Complex.Tri, sum_insert, huv.ne, hua.ne, hva.ne, add_assoc] using hface _ ht) hs
    have h := card_le_card hsub
    rw [card_map] at h
    exact h.trans (hM _ _ huv)

private theorem zero_missingCount_eq_pivot (C : Complex V) (c : V → Fin 4) (u : V) :
    missingCount C.graph c u 0 = ((pivotBlock C.graphᶜ (zeroColorVertices c) u).card : ℝ) := by
  let f : ColourClass c 0 ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let N := univ.filter (fun v : ColourClass c 0 => ¬C.graph.Adj u v.val)
  have he : N.map f = pivotBlock C.graphᶜ (zeroColorVertices c) u := by
    ext v
    constructor
    · intro h
      obtain ⟨w, hw, rfl⟩ := mem_map.mp h
      change w.val ∈ pivotBlock C.graphᶜ (zeroColorVertices c) u
      simp only [pivotBlock, mem_filter]
      refine ⟨mem_filter.mpr ⟨mem_univ _, w.property⟩, ?_⟩
      by_cases hw' : w.val = u
      · exact Or.inl hw'
      · exact Or.inr ((compl_adj C.graph _ _).mpr ⟨Ne.symm hw', (mem_filter.mp hw).2⟩)
    · intro hv
      simp only [pivotBlock, mem_filter] at hv
      obtain ⟨hv₀, h⟩ := hv
      let w : ColourClass c 0 := ⟨v, (mem_filter.mp hv₀).2⟩
      refine mem_map.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rcases h with heq | h
      · exact fun ha => ha.ne heq.symm
      · exact ((compl_adj C.graph _ _).mp h).2
  rw [missingCount_eq_card, ← he, card_map]

/-- Quantitative zero-class profile on the original host, with the
degree convention used by the finite pivot extraction. -/
theorem lee_zero_degree_profile (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) :
    let s : ℝ := 2 * (D : ℝ) + 4 * (M : ℝ) - Fintype.card V
    let a : ℝ := Fintype.card (ColourClass c 0)
    0 ≤ s ∧ |a - (Fintype.card V : ℝ) / 4| ≤ 6 * s ∧
      (∑ u ∈ zeroColorVertices c,
        |((pivotBlock C.graphᶜ (zeroColorVertices c) u).card : ℝ) - (D : ℝ) / 4|) ≤ 7 * a * s := by
  intro s a
  let h := leeData_of_host C c hface D M hclass hD hM
  let n : ℝ := Fintype.card V
  let x := missingMean C.graph c
  let center := (a - (M : ℝ)) / 2
  have ha : 0 < a := classCount_pos C.graph c h 0
  have h8 : 8 * (D : ℝ) ≤ n := by
    calc
      _ = ∑ _i : Fin 4, 2 * (D : ℝ) := by norm_num [Fin.sum_univ_succ] <;> ring
      _ ≤ ∑ i, classCount c i := by
        apply sum_le_sum
        intro i _
        change 2 * (D : ℝ) ≤ (Fintype.card (ColourClass c i) : ℝ)
        exact_mod_cast (h.large i).le
      _ = _ := sum_classCount c
  obtain ⟨hs, haerr, hc, _, hmean⟩ := lee_zero_average_profile (classCount c) x n D M
    (order_pos C.graph c h) (Nat.cast_nonneg _) h8
    (fun i => (classCount_pos C.graph c h i).le) (sum_classCount c)
    (missingMean_row_budget C.graph c h)
    (fun i => missingMean_reciprocity C.graph c h i 0)
    (completion_mean_bound C.graph c h)
  let R (u v : ColourClass c 0) := C.graph.Adj u.val v.val
  let e (u : ColourClass c 0) := missingCount C.graph c u.val 0 - center
  have hmiss (u : ColourClass c 0) : (univ.filter (fun v => ¬R u v)).card ≤ D := by
    have hh := missingCount_le C.graph c h u.val 0
    rw [missingCount_eq_card] at hh
    exact_mod_cast hh
  have he (u v : ColourClass c 0) (huv : R u v) : 0 ≤ e u + e v := by
    have hh := completion_pair_bound C.graph c h 0 0 u v huv
    change a - (M : ℝ) ≤ missingCount C.graph c u.val 0 + missingCount C.graph c v.val 0 at hh
    dsimp [e, center]
    linarith only [hh]
  have habs := dense_pair_abs_le_two_sum R e D (by have hh := hclass 0; omega) hmiss he
  have hsum : (∑ u : ColourClass c 0, e u) = a * (x 0 0 - center) := by
    calc
      _ = (∑ u : ColourClass c 0, missingCount C.graph c u.val 0) - a * center := by
        simp [e, sum_sub_distrib, nsmul_eq_mul, a]
      _ = _ := by
        dsimp [x, missingMean, finiteMean]
        rw [mul_sub, mul_div_cancel₀ _ ha.ne']
  rw [hsum] at habs
  have habs' : (∑ u : ColourClass c 0, |e u|) ≤ 4 * a * s := by
    have hm : x 0 0 - center ≤ 2 * s := hmean
    have hh := mul_le_mul_of_nonneg_left hm ha.le
    linarith only [habs, hh]
  have hc' : |center - (D : ℝ) / 4| ≤ 3 * s := hc
  refine ⟨hs, haerr, ?_⟩
  rw [sum_subtype (p := fun u => c u = 0) (zeroColorVertices c)
    (fun u => by simp [zeroColorVertices])
    (fun u => |((pivotBlock C.graphᶜ (zeroColorVertices c) u).card : ℝ) - (D : ℝ) / 4|)]
  simp_rw [← zero_missingCount_eq_pivot C c]
  calc
    _ ≤ ∑ u : ColourClass c 0, (|e u| + 3 * s) := by
      apply sum_le_sum
      intro u _
      exact (abs_sub_le _ center _).trans (add_le_add_right hc' _)
    _ = (∑ u : ColourClass c 0, |e u|) + a * (3 * s) := by
      simp [sum_add_distrib, nsmul_eq_mul, a]
    _ ≤ _ := by linarith only [habs']

#print axioms lee_zero_degree_profile

/-- The concrete host budgets give the S2 completion data for this coloring. -/
abbrev leeDataFromHost (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) : LeeData C.graph c :=
  leeData_of_host C c hface D M hclass hD hM

end
end DLP.PaperC
