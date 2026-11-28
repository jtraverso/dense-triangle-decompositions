module

public import R10GibbsKL
public import DLP.LocalCounts

@[expose] public section

namespace DLP.R10
open Finset

private theorem large_coordinates_card {T : Type*} [DecidableEq T]
    (F : Finset T) (w : T → ℝ) {n s : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s)
    (hbudget : ∑ t ∈ F, |w t| ≤ n*s) :
    ((F.filter fun t => 8*s < |w t|).card : ℝ) ≤ n/8 := by
  classical
  let B := F.filter fun t => 8*s < |w t|
  have sub : B ⊆ F := filter_subset _ _
  rcases eq_or_lt_of_le hs with hs0 | hsp
  · subst s
    have hB : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hlarge := (mem_filter.mp ht).2
      have hsmall := (single_le_sum (f := fun t => |w t|)
        (fun j _ => abs_nonneg (w j)) (sub ht)).trans hbudget
      linarith only [hlarge,hsmall]
    change (B.card : ℝ) ≤ n/8
    rw [hB, card_empty, Nat.cast_zero]
    linarith
  · have hc : (B.card : ℝ)*(8*s) ≤ n*s := calc
      _ = ∑ _t ∈ B, 8*s := by simp
      _ ≤ ∑ t ∈ B, |w t| := sum_le_sum fun _ ht => (mem_filter.mp ht).2.le
      _ ≤ ∑ t ∈ F, |w t| := sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => abs_nonneg (w t))
      _ ≤ _ := hbudget
    change (B.card : ℝ) ≤ n/8
    apply (mul_le_mul_iff_of_pos_right hsp).mp
    nlinarith only [hc]

/-- The first local potential bound of R10. Among the allowed extensions,
at most one eighth of the order violates each of the endpoint budgets.
The remaining extensions give an explicit lower bound on the row load. -/
theorem potential_le_log_four_of_endpoint_budgets {T : Type*} [Fintype T] [DecidableEq T]
    (F : Finset T) (u v : T → ℝ) (potential : ℝ) {n s₁ s₂ : ℝ}
    (hn : 0 < n) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hF : (11/20 : ℝ)*n ≤ F.card)
    (h₁ : ∑ t ∈ F, |u t| ≤ n*s₁) (h₂ : ∑ t ∈ F, |v t| ≤ n*s₂)
    (hload : ∑ t ∈ F, Real.exp (potential+u t+v t) ≤ n) :
    potential ≤ Real.log 4 + 8*(s₁+s₂) := by
  classical
  let B₁ := F.filter fun t => 8*s₁ < |u t|
  let B₂ := F.filter fun t => 8*s₂ < |v t|
  let Q := F \ (B₁ ∪ B₂)
  have hB₁ : (B₁.card : ℝ) ≤ n/8 := large_coordinates_card F u hn.le hs₁ h₁
  have hB₂ : (B₂.card : ℝ) ≤ n/8 := large_coordinates_card F v hn.le hs₂ h₂
  have hbad : (((B₁ ∪ B₂).card : ℕ) : ℝ) ≤ B₁.card + B₂.card := by
    exact_mod_cast card_union_le B₁ B₂
  have hQ : n/4 ≤ (Q.card : ℝ) := by
    have h := card_sdiff_lower F (B₁ ∪ B₂)
    change (F.card : ℝ) - (B₁ ∪ B₂).card ≤ Q.card at h
    linarith only [h,hF,hbad,hB₁,hB₂,hn.le]
  have hterm (t : T) (ht : t ∈ Q) :
      Real.exp (potential-8*(s₁+s₂)) ≤ Real.exp (potential+u t+v t) := by
    obtain ⟨htF,htbad⟩ := mem_sdiff.mp ht
    have hu : ¬ 8*s₁ < |u t| := fun h => htbad (mem_union_left _ (mem_filter.mpr ⟨htF,h⟩))
    have hv : ¬ 8*s₂ < |v t| := fun h => htbad (mem_union_right _ (mem_filter.mpr ⟨htF,h⟩))
    apply Real.exp_le_exp.mpr
    linarith only [(abs_le.mp (le_of_not_gt hu)).1, (abs_le.mp (le_of_not_gt hv)).1]
  have he : n/4*Real.exp (potential-8*(s₁+s₂)) ≤ n := calc
    _ ≤ (Q.card : ℝ)*Real.exp (potential-8*(s₁+s₂)) :=
      mul_le_mul_of_nonneg_right hQ (Real.exp_pos _).le
    _ = ∑ _t ∈ Q, Real.exp (potential-8*(s₁+s₂)) := by simp
    _ ≤ ∑ t ∈ Q, Real.exp (potential+u t+v t) := sum_le_sum hterm
    _ ≤ ∑ t ∈ F, Real.exp (potential+u t+v t) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun t _ _ => (Real.exp_pos _).le)
    _ ≤ _ := hload
  have hexp : Real.exp (potential-8*(s₁+s₂)) ≤ 4 := by
    apply (mul_le_mul_iff_of_pos_left hn).mp
    nlinarith only [he]
  have hlog := Real.exp_le_exp.mp (hexp.trans_eq (Real.exp_log (by norm_num : (0:ℝ)<4)).symm)
  linarith only [hlog]

end DLP.R10

#print axioms DLP.R10.potential_le_log_four_of_endpoint_budgets
