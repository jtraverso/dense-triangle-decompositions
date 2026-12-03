module

public import RequestProject.TypedTriangle.UniformSampleTail

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical S07V24

variable {X J : Type*} [Fintype X]

/-- The number of bit patterns entirely contained in the selected set. -/
def countPattern (F : Finset (Finset X)) (W : Finset X) : ℝ :=
  ccount F id W

private theorem pattern_mean (q : ℝ) (F : Finset (Finset X)) :
    bexp q univ (countPattern F) = ∑ e ∈ F, q ^ e.card := by
  have hf : countPattern F = fun W => ∑ e ∈ F, if e ⊆ W then (1 : ℝ) else 0 := by
    ext W
    simp only [countPattern, ccount, id_eq, sum_boole]
  rw [hf, bexp_sum]
  exact sum_congr rfl fun e _ => bexp_subset_ind univ e (subset_univ _)

private theorem pattern_variation (F : Finset (Finset X)) {N : ℕ}
    (hsize : F.card ≤ N) (hedge : ∀ e ∈ F, e.card ≤ 2)
    (hdis : (F : Set (Finset X)).PairwiseDisjoint id) :
    ∃ c : X → ℝ, (∀ a, 0 ≤ c a ∧ c a ≤ 1) ∧
      (∀ W a, |countPattern F (insert a W) - countPattern F W| ≤ c a) ∧
      ∑ a, c a ^ 2 ≤ 2 * (N : ℝ) := by
  let c (a : X) : ℝ := (F.filter fun e => a ∈ e).card
  have hc (a : X) : 0 ≤ c a ∧ c a ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    apply Nat.cast_le_one.mpr
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨heF,hea⟩ := mem_filter.mp he
    obtain ⟨hfF,hfa⟩ := mem_filter.mp hf
    by_contra hne
    exact disjoint_left.mp (hdis heF hfF hne) hea hfa
  refine ⟨c,hc,fun W a => by simpa only [countPattern, c, id_eq] using ccount_diff F id W a, ?_⟩
  have hs : (∑ a : X, c a) = ∑ e ∈ F, (e.card : ℝ) := by
    simp only [c]
    have hd := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset X)) (t := F) (r := fun a e => a ∈ e)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hd
    have hn : (∑ a : X, (F.filter fun e => a ∈ e).card) = ∑ e ∈ F, e.card := by
      exact hd.trans (Finset.sum_congr rfl fun e _ => by simp)
    exact_mod_cast hn
  calc
    _ ≤ ∑ a : X, c a := sum_le_sum fun a _ => by
      rw [sq]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc a).2 (hc a).1
    _ = _ := hs
    _ ≤ ∑ _e ∈ F, (2 : ℝ) := sum_le_sum fun e he => by exact_mod_cast hedge e he
    _ ≤ 2 * N := by
      simp only [sum_const, nsmul_eq_mul]
      have hn : (F.card : ℝ) ≤ N := by exact_mod_cast hsize
      linarith

private theorem pattern_tail (q θ : ℝ) {N : ℕ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (F : Finset (Finset X))
    (hsize : F.card ≤ N) (hedge : ∀ e ∈ F, e.card ≤ 2)
    (hdis : (F : Set (Finset X)).PairwiseDisjoint id) :
    let μ := ∑ e ∈ F, q ^ e.card
    bprob q univ (fun W => countPattern F W ≤ μ - θ*N) ≤ Real.exp (-(θ^2*N/8)) ∧
    bprob q univ (fun W => μ + θ*N ≤ countPattern F W) ≤ Real.exp (-(θ^2*N/8)) := by
  obtain ⟨c,hc,hchange,hv⟩ := pattern_variation F hsize hedge hdis
  let l := θ/4
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hinc (a : X) (_ : a ∈ (univ : Finset X)) : l * c a ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hc a).2 hl
    exact h.trans (by dsimp [l]; linarith)
  have hdiff (W : Finset X) (_ : W ⊆ univ) (a : X) (_ : a ∈ (univ : Finset X)) (_ : a ∉ W) :
      |countPattern F (insert a W) - countPattern F W| ≤ c a := hchange W a
  have hlow := tail_lower hq hq1 c hl univ (countPattern F) hdiff hinc (θ*N)
  have hhigh := tail_upper hq hq1 c hl univ (countPattern F) hdiff hinc (θ*N)
  rw [pattern_mean] at hlow hhigh
  have hscale := mul_le_mul_of_nonneg_left hv (sq_nonneg l)
  have hexp : - (l*(θ*N)) + l^2 * ∑ a : X, c a^2 ≤ -(θ^2*N/8) := by
    calc
      _ ≤ -(l*(θ*N)) + l^2*(2*N) := by linarith only [hscale]
      _ = _ := by dsimp [l]; ring
  exact ⟨hlow.trans (Real.exp_le_exp.mpr hexp), hhigh.trans (Real.exp_le_exp.mpr hexp)⟩

/-- Choose one Bernoulli sample that controls all disjoint singleton and
two-element patterns simultaneously. Tests may share bits with one another. -/
theorem sample_reserve_patterns (q θ : ℝ) {N : ℕ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (tests : Finset J) (F : J → Finset (Finset X))
    (hsize : ∀ j ∈ tests, (F j).card ≤ N) (hedge : ∀ j ∈ tests, ∀ e ∈ F j, e.card ≤ 2)
    (hdis : ∀ j ∈ tests, (F j : Set (Finset X)).PairwiseDisjoint id)
    (hbudget : (2 * (tests.card : ℝ)) * Real.exp (-(θ^2*N/8)) < 1) :
    ∃ W : Finset X, ∀ j ∈ tests, |countPattern (F j) W - ∑ e ∈ F j, q^e.card| ≤ θ*N := by
  let indices := tests ×ˢ (univ : Finset Bool)
  let μ (j : J) := ∑ e ∈ F j, q^e.card
  let bad (i : J × Bool) (W : Finset X) := if i.2 then
    countPattern (F i.1) W ≤ μ i.1 - θ*N else μ i.1 + θ*N ≤ countPattern (F i.1) W
  have htail (i : J × Bool) (hi : i ∈ indices) :
      bprob q univ (bad i) ≤ Real.exp (-(θ^2*N/8)) := by
    obtain ⟨j,b⟩ := i
    have hj := (mem_product.mp hi).1
    have h := pattern_tail q θ hθ hθ1 hq hq1 (F j) (hsize j hj) (hedge j hj) (hdis j hj)
    cases b
    · exact h.2
    · exact h.1
  have hsum : ∑ i ∈ indices, bprob q univ (bad i) < 1 := by
    apply (sum_le_sum htail).trans_lt
    simpa [indices, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hbudget
  obtain ⟨W,_,hgood⟩ := exists_good hq hq1 univ indices bad hsum
  refine ⟨W,fun j hj => abs_le.mpr ⟨?_,?_⟩⟩
  · have h : ¬ countPattern (F j) W ≤ μ j - θ*N := hgood (j,true) (mem_product.mpr ⟨hj, mem_univ _⟩)
    linarith [lt_of_not_ge h]
  · have h : ¬ μ j + θ*N ≤ countPattern (F j) W := hgood (j,false) (mem_product.mpr ⟨hj, mem_univ _⟩)
    linarith [lt_of_not_ge h]

end DLP.Published.Lee

#print axioms DLP.Published.Lee.sample_reserve_patterns
