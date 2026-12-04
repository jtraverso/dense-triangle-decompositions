module

public import LeeMeanProfile
public import DenseMeanConcentration
public import LeeZeroProfile

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph DLP.Structural DLP.S2GraphBridge SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

/-- The S2 degree sum counts the same closed non-neighbors as the
finite set used in the physical defect estimates. -/
theorem missingCount_eq_leeMissingCount (C : Complex V) (c : V → Fin 4) (u : V) (k : Fin 4) :
    missingCount C.graph c u k = (leeMissingCount C c u k : ℝ) := by
  let f : ColourClass c k ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let N := univ.filter fun v : ColourClass c k => ¬C.graph.Adj u v.val
  have he : N.map f = (univ.filter fun v => c v = k) \ C.nbrs u := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,w.property⟩,
        fun h => (mem_filter.mp hw).2 (C.mem_nbrs.mp h)⟩
    · intro hv
      obtain ⟨hk, hn⟩ := mem_sdiff.mp hv
      let w : ColourClass c k := ⟨v,(mem_filter.mp hk).2⟩
      exact mem_map.mpr ⟨w, mem_filter.mpr ⟨mem_univ _,fun h => hn (C.mem_nbrs.mpr h)⟩, rfl⟩
  unfold leeMissingCount
  change missingCount C.graph c u k =
    (((univ.filter fun v => c v = k) \ C.nbrs u).card : ℝ)
  rw [← he, card_map, missingCount_eq_card]

set_option maxHeartbeats 1700000 in
/-- The sixteen class-pair profiles hold simultaneously on the original
host. The degree count includes the vertex itself in its own color. -/
theorem lee_simultaneous_degree_profile (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) :
    let n : ℝ := Fintype.card V
    let s : ℝ := 2 * (D : ℝ) + 4 * (M : ℝ) - n
    0 ≤ s ∧ (∀ i, |classCount c i - n / 4| ≤ 70 * s) ∧
      (∀ i k, (∑ u : ColourClass c i, |(leeMissingCount C c u.val k : ℝ) - (D : ℝ) / 4|) ≤
        284 * classCount c i * s) ∧
      (∑ u : V, ∑ k : Fin 4, |(leeMissingCount C c u k : ℝ) - (D : ℝ) / 4|) ≤ 1136 * n * s := by
  intro n s
  let a := classCount c
  let x := missingMean C.graph c
  let h := leeDataFromHost C c hface D M hclass hD hM
  have ha (i : Fin 4) : 0 < a i := classCount_pos C.graph c h i
  have hsize (i : Fin 4) : 4 * D ≤ Fintype.card (ColourClass c i) := by have hx := hclass i; omega
  have hlarge (i : Fin 4) : 4 * (D : ℝ) ≤ a i := by
    change 4 * (D : ℝ) ≤ (Fintype.card (ColourClass c i) : ℝ)
    exact_mod_cast hsize i
  obtain ⟨hs, hbal, hnear⟩ := lee_simultaneous_mean_profile a x n D M
    (order_pos C.graph c h) (Nat.cast_nonneg _) ha hlarge (sum_classCount c)
    (missingMean_nonneg C.graph c) (missingMean_row_budget C.graph c h)
    (missingMean_reciprocity C.graph c h) (completion_mean_bound C.graph c h)
  obtain ⟨_, _, _, hdef⟩ := lee_mean_deficit_bounds a x n D M
    (sum_classCount c) (missingMean_row_budget C.graph c h) (completion_mean_bound C.graph c h)
  have hmiss (u : V) (k : Fin 4) : (univ.filter fun v : ColourClass c k => ¬C.graph.Adj u v.val).card ≤ D := by
    have hh := missingCount_le C.graph c h u k
    rw [missingCount_eq_card] at hh
    exact_mod_cast hh
  have hper (i k : Fin 4) :
      (∑ u : ColourClass c i, |(leeMissingCount C c u.val k : ℝ) - (D : ℝ) / 4|) ≤ 284 * a i * s := by
    let j := leeCompletion i k
    have hj : leeCompletion i j = k := by
      dsimp [j]
      revert i k
      decide
    let _ : Nonempty (ColourClass c i) := class_nonempty C.graph c h i
    let _ : Nonempty (ColourClass c j) := class_nonempty C.graph c h j
    let R (u : ColourClass c i) (v : ColourClass c j) := C.graph.Adj u.val v.val
    let f (u : ColourClass c i) := missingCount C.graph c u.val k
    let g (v : ColourClass c j) := missingCount C.graph c v.val k
    have hrow (u : ColourClass c i) : (univ.filter fun v => ¬R u v).card ≤ D := hmiss u.val j
    have hcol (v : ColourClass c j) : (univ.filter fun u => ¬R u v).card ≤ D := by
      simpa only [R, C.graph.adj_comm] using hmiss v.val i
    have hcomp (u : ColourClass c i) (v : ColourClass c j) (huv : R u v) :
        0 ≤ f u + g v - (a k - M) := by
      have hh := completion_pair_bound C.graph c h i j u v huv
      rw [hj] at hh
      exact sub_nonneg.mpr hh
    have hdev : (∑ u, |f u - x i k|) ≤ 6 * a i * (x i k + x j k - (a k - M)) :=
      dense_relation_left_deviation R D (hsize i) (hsize j) hrow hcol f g _ hcomp
    have hbudget : x i k + x j k - (a k - M) ≤ 4 * s := by
      have hh := hdef i j
      rw [hj] at hh
      refine hh.trans ?_
      split <;> linarith only [hs]
    have hdev' : (∑ u, |f u - x i k|) ≤ 24 * a i * s := by
      have hh := mul_le_mul_of_nonneg_left hbudget
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (ha i).le)
      linarith only [hdev, hh]
    simp_rw [← missingCount_eq_leeMissingCount C c]
    calc
      _ ≤ ∑ u : ColourClass c i, (|f u - x i k| + 260 * s) := by
        apply sum_le_sum
        intro u _
        exact (abs_sub_le _ (x i k) _).trans (add_le_add_right (hnear i k) _)
      _ = (∑ u, |f u - x i k|) + a i * (260 * s) := by
        simp [sum_add_distrib, nsmul_eq_mul, a, classCount]
      _ ≤ _ := by linarith only [hdev']
  refine ⟨hs, hbal, hper, ?_⟩
  calc
    _ = ∑ i, ∑ u : ColourClass c i, ∑ k : Fin 4,
        |(leeMissingCount C c u.val k : ℝ) - (D : ℝ) / 4| :=
      (Fintype.sum_fiberwise c _).symm
    _ = ∑ i, ∑ k : Fin 4, ∑ u : ColourClass c i,
        |(leeMissingCount C c u.val k : ℝ) - (D : ℝ) / 4| :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ i : Fin 4, ∑ _k : Fin 4, 284 * a i * s :=
      sum_le_sum (fun i _ => sum_le_sum (fun k _ => hper i k))
    _ = ∑ i : Fin 4, 1136 * a i * s := by
      apply sum_congr rfl
      intro i _
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = _ := by
      rw [← sum_mul, ← mul_sum]
      exact congrArg (fun t : ℝ => 1136 * t * s) (sum_classCount c)

/-- A single discarded set suffices to impose the same deviation cap in
all four colors. -/
theorem lee_prune_degree_profile (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (t : ℝ) (ht : 0 < t) :
    let n : ℝ := Fintype.card V
    let s : ℝ := 2 * (D : ℝ) + 4 * (M : ℝ) - n
    ∃ W : Finset V, (((univ : Finset V) \ W).card : ℝ) ≤ 1136 * n * s / t ∧
      ∀ u ∈ W, ∀ k, |(leeMissingCount C c u k : ℝ) - (D : ℝ) / 4| ≤ t := by
  intro n s
  let e (u : V) (k : Fin 4) := |(leeMissingCount C c u k : ℝ) - (D : ℝ) / 4|
  let W := univ.filter fun u => ∀ k, e u k ≤ t
  refine ⟨W, ?_, fun u hu => (mem_filter.mp hu).2⟩
  apply (le_div_iff₀ ht).2
  calc
    _ = ∑ _u ∈ univ \ W, t := by simp [nsmul_eq_mul]
    _ ≤ ∑ u ∈ univ \ W, ∑ k, e u k := by
      apply sum_le_sum
      intro u hu
      have hn := (mem_sdiff.mp hu).2
      have he : ¬∀ k, e u k ≤ t := fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨k, hk⟩ : ∃ k, t < e u k := by
        by_contra h
        exact he (fun k => le_of_not_gt (fun hk => h ⟨k, hk⟩))
      exact hk.le.trans (single_le_sum (fun j _ => abs_nonneg _) (mem_univ k))
    _ ≤ ∑ u : V, ∑ k, e u k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _
    _ ≤ _ := (lee_simultaneous_degree_profile C c hface D M hclass hD hM).2.2.2

#print axioms missingCount_eq_leeMissingCount
#print axioms lee_simultaneous_degree_profile
#print axioms lee_prune_degree_profile

end
end DLP.PaperC
