module

public import S2EqualityAverages

@[expose] public section


namespace DLP.PaperC

open Finset
open scoped Classical BigOperators

variable {A : Type*} [Fintype A]

/-- On a dense relation with nonnegative sums on present pairs, the
negative part of the vertex values is controlled by the positive part. -/
theorem dense_pair_abs_le_two_sum (R : A → A → Prop) (e : A → ℝ) (D : ℕ)
    (hlarge : 4 * D < Fintype.card A)
    (hmissing : ∀ u, (univ.filter (fun v => ¬R u v)).card ≤ D)
    (hpair : ∀ u v, R u v → 0 ≤ e u + e v) :
    (∑ u, |e u|) ≤ 2 * ∑ u, e u := by
  let negative := univ.filter (fun u => e u < 0)
  let positive := univ.filter (fun u => ¬e u < 0)
  let loss := ∑ u ∈ negative, -e u
  let gain := ∑ u ∈ positive, e u
  let n : ℝ := Fintype.card A
  have hgain : 0 ≤ gain := sum_nonneg (fun u hu => le_of_not_gt (mem_filter.mp hu).2)
  have hN : negative.card ≤ D := by
    by_cases h : negative.Nonempty
    · obtain ⟨u, hu⟩ := h
      have hsub : negative ⊆ univ.filter (fun v => ¬R u v) := by
        intro v hv
        refine mem_filter.mpr ⟨mem_univ _, fun huv => ?_⟩
        exact (add_neg (mem_filter.mp hu).2 (mem_filter.mp hv).2).not_ge (hpair u v huv)
      exact (card_le_card hsub).trans (hmissing u)
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hper (u : A) (hu : u ∈ negative) : (n - D) * (-e u) ≤ gain := by
    let N := univ.filter (R u)
    have he : e u < 0 := (mem_filter.mp hu).2
    have hNcard : n - D ≤ (N.card : ℝ) := by
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset A)) (R u)
      rw [card_univ] at hpart
      have h : Fintype.card A ≤ N.card + D := by
        exact hpart.ge.trans (Nat.add_le_add_left (hmissing u) _)
      have hr : n ≤ (N.card : ℝ) + D := by
        dsimp [n]
        exact_mod_cast h
      linarith only [hr]
    have hNP : N ⊆ positive := by
      intro v hv
      refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
      exact (add_neg he h).not_ge (hpair u v (mem_filter.mp hv).2)
    calc
      _ ≤ (N.card : ℝ) * (-e u) := mul_le_mul_of_nonneg_right hNcard (neg_nonneg.mpr he.le)
      _ = ∑ _v ∈ N, -e u := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ N, e v := by
        apply sum_le_sum
        intro v hv
        linarith only [hpair u v (mem_filter.mp hv).2]
      _ ≤ gain := sum_le_sum_of_subset_of_nonneg hNP (fun v hv _ => le_of_not_gt (mem_filter.mp hv).2)
  have htotal : (n - D) * loss ≤ (D : ℝ) * gain := by
    calc
      _ = ∑ u ∈ negative, (n - D) * (-e u) := mul_sum _ _ _
      _ ≤ ∑ _u ∈ negative, gain := sum_le_sum hper
      _ = (negative.card : ℝ) * gain := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hgain
  have hlarge' : 4 * (D : ℝ) < n := by
    dsimp [n]
    exact_mod_cast hlarge
  have hp : 0 < n - (D : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) D]
  have hratio : 3 * loss ≤ gain := by
    apply le_of_mul_le_mul_left _ hp
    have hh := mul_le_mul_of_nonneg_right (show 3 * (D : ℝ) ≤ n - D by linarith) hgain
    linarith only [htotal, hh]
  have hsum : (∑ u, e u) = gain - loss := by
    calc
      _ = ∑ u, ((if ¬e u < 0 then e u else 0) - (if e u < 0 then -e u else 0)) := by
        apply sum_congr rfl
        intro u _
        by_cases hu : e u < 0 <;> simp [hu]
      _ = _ := by simp only [sum_sub_distrib, ← sum_filter, gain, loss, positive, negative]
  have habs : (∑ u, |e u|) = gain + loss := by
    calc
      _ = ∑ u, ((if ¬e u < 0 then e u else 0) + (if e u < 0 then -e u else 0)) := by
        apply sum_congr rfl
        intro u _
        by_cases hu : e u < 0
        · simp [hu, abs_of_neg hu]
        · simp [hu, abs_of_nonneg (le_of_not_gt hu)]
      _ = _ := by simp only [sum_add_distrib, ← sum_filter, gain, loss, positive, negative]
  rw [habs, hsum]
  linarith only [hratio]

#print axioms dense_pair_abs_le_two_sum

end DLP.PaperC
