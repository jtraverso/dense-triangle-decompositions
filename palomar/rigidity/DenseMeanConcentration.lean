module

public import S2EqualityLocal
public import WeightedCoupling

@[expose] public section


namespace DLP.PaperC

open Finset DLP.Structural
open scoped Classical BigOperators

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

set_option maxHeartbeats 900000 in
private theorem dense_left_deviation_of_pair_sum
    (R : A → B → Prop) [DecidableRel R] (D : ℕ)
    (hB : 4 * D ≤ Fintype.card B)
    (hmiss : ∀ a : A, (univ.filter fun b : B => ¬R a b).card ≤ D)
    (x : A → ℝ) (y : B → ℝ) (t : ℝ)
    (hdef : ∀ a b, R a b → 0 ≤ x a + y b - t) :
    (Fintype.card B : ℝ) * (∑ u, |x u - finiteMean x|) ≤
      4 * (∑ u, ∑ v, if R u v then x u + y v - t else 0) := by
  let a : ℝ := Fintype.card A
  let b : ℝ := Fintype.card B
  let slack (u : A) (v : B) := if R u v then x u + y v - t else 0
  let row (u : A) := ∑ v, slack u v
  have ha : 0 < a := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr Fintype.card_pos
  have hslack (u : A) (v : B) : 0 ≤ slack u v := by
    by_cases h : R u v <;> simp [slack, h, hdef]
  have hpairs (u u' : A) : (b / 2) * |x u - x u'| ≤ row u + row u' := by
    let P := univ.filter fun v : B => ¬R u v
    let Q := univ.filter fun v : B => ¬R u' v
    let W := univ \ (P ∪ Q)
    have hc : Fintype.card B ≤ 2 * W.card := by
      have hp : P.card ≤ D := hmiss u
      have hq : Q.card ≤ D := hmiss u'
      have hpq := card_union_le P Q
      have h := card_sdiff_add_card_eq_card (s := P ∪ Q) (subset_univ (P ∪ Q))
      rw [card_univ] at h
      change W.card + (P ∪ Q).card = Fintype.card B at h
      omega
    have hc' : b / 2 ≤ (W.card : ℝ) := by
      have hh : b ≤ 2 * (W.card : ℝ) := by dsimp [b]; exact_mod_cast hc
      linarith only [hh]
    calc
      _ ≤ (W.card : ℝ) * |x u - x u'| := mul_le_mul_of_nonneg_right hc' (abs_nonneg _)
      _ = ∑ _v ∈ W, |x u - x u'| := by simp [nsmul_eq_mul]
      _ ≤ ∑ v ∈ W, (slack u v + slack u' v) := by
        apply sum_le_sum
        intro v hv
        have hn := (mem_sdiff.mp hv).2
        have h₁ : R u v := by
          by_contra h
          exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        have h₂ : R u' v := by
          by_contra h
          exact hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        simp only [slack, ite_eq_left h₁, ite_eq_left h₂]
        exact abs_le.mpr ⟨by linarith only [hdef u v h₁], by linarith only [hdef u' v h₂]⟩
      _ ≤ ∑ v : B, (slack u v + slack u' v) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => add_nonneg (hslack u v) (hslack u' v)
      _ = _ := sum_add_distrib
  have hcenter (u : A) : (b / 2) * (a * |x u - finiteMean x|) ≤ a * row u + ∑ u', row u' := by
    have he : (∑ u', (x u - x u')) = a * (x u - finiteMean x) := by
      rw [sum_sub_distrib, mul_sub]
      change _ = a * x u - a * ((∑ u', x u') / a)
      rw [mul_div_cancel₀ _ ha.ne']
      simp [nsmul_eq_mul, a]
    have htri := abs_sum_le_sum_abs (fun u' => x u - x u') (univ : Finset A)
    rw [he, abs_mul, abs_of_nonneg ha.le] at htri
    calc
      _ ≤ (b / 2) * (∑ u', |x u - x u'|) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ∑ u', (b / 2) * |x u - x u'| := mul_sum _ _ _
      _ ≤ ∑ u', (row u + row u') := sum_le_sum (fun u' _ => hpairs u u')
      _ = _ := by simp [sum_add_distrib, nsmul_eq_mul, a]
  have htotal : a * ((b / 2) * (∑ u, |x u - finiteMean x|)) ≤ a * (2 * (∑ u, row u)) := by
    calc
      _ = (b / 2) * (a * (∑ u, |x u - finiteMean x|)) := by ring
      _ = ∑ u, (b / 2) * (a * |x u - finiteMean x|) := by simp [mul_sum]
      _ ≤ ∑ u, (a * row u + ∑ u', row u') := sum_le_sum (fun u _ => hcenter u)
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum]
        simp only [sum_const, card_univ, nsmul_eq_mul]
        change a * (∑ u, row u) + a * (∑ u, row u) = _
        ring
  have h := le_of_mul_le_mul_left htotal ha
  change b * (∑ u, |x u - finiteMean x|) ≤ 4 * (∑ u, row u)
  linarith only [h]

set_option maxHeartbeats 950000 in
/-- A lower-bounded uniform transport and common partners turn mean
completion slack into a total absolute deviation on the left class. -/
theorem dense_relation_left_deviation
    (R : A → B → Prop) [DecidableRel R] (D : ℕ)
    (hA : 4 * D ≤ Fintype.card A) (hB : 4 * D ≤ Fintype.card B)
    (hmissRow : ∀ a : A, (univ.filter fun b : B => ¬R a b).card ≤ D)
    (hmissCol : ∀ b : B, (univ.filter fun a : A => ¬R a b).card ≤ D)
    (x : A → ℝ) (y : B → ℝ) (t : ℝ)
    (hdef : ∀ u v, R u v → 0 ≤ x u + y v - t) :
    (∑ u, |x u - finiteMean x|) ≤
      6 * (Fintype.card A : ℝ) * (finiteMean x + finiteMean y - t) := by
  obtain ⟨m, hlo, hoff, hrow, hcol⟩ :=
    lower_bounded_uniform_transport R D hA hB hmissRow hmissCol
  let a : ℝ := Fintype.card A
  let b : ℝ := Fintype.card B
  let p := 3 * a * b
  have ha : 0 < a := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 < p := mul_pos (mul_pos (by norm_num) ha) hb
  let q : FullSupportUniformCoupling R :=
    { weight := fun u v => (m u v : ℝ) / p
      nonneg := fun u v => div_nonneg (Nat.cast_nonneg _) hp.le
      positive := fun u v huv => div_pos (by exact_mod_cast (by decide : 0 < 2).trans_le (hlo u v huv)) hp
      zero_off := fun u v huv => by simp [hoff u v huv]
      left_marginal := fun u => by
        change (∑ v, (m u v : ℝ) / p) = 1 / a
        rw [← sum_div, ← Nat.cast_sum, hrow]
        push_cast
        change 3 * b / (3 * a * b) = 1 / a
        field_simp [ha.ne', hb.ne']
      right_marginal := fun v => by
        change (∑ u, (m u v : ℝ) / p) = 1 / b
        rw [← sum_div, ← Nat.cast_sum, hcol]
        push_cast
        change 3 * a / (3 * a * b) = 1 / b
        field_simp [ha.ne', hb.ne'] }
  let z := ∑ u, ∑ v, if R u v then x u + y v - t else 0
  have hpoint (u : A) (v : B) :
      2 * (if R u v then x u + y v - t else 0) ≤ p * (q.weight u v * (x u + y v - t)) := by
    change _ ≤ p * (((m u v : ℝ) / p) * (x u + y v - t))
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
    by_cases h : R u v
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo u v h) (hdef _ _ h)
    · simp [h, hoff u v h]
  have hupper : 2 * z ≤ p * (finiteMean x + finiteMean y - t) := by
    calc
      _ = ∑ u, ∑ v, 2 * (if R u v then x u + y v - t else 0) := by simp [z, mul_sum]
      _ ≤ ∑ u, ∑ v, p * (q.weight u v * (x u + y v - t)) :=
        sum_le_sum (fun u _ => sum_le_sum (fun v _ => hpoint u v))
      _ = p * (∑ u, ∑ v, q.weight u v * (x u + y v - t)) := by simp [mul_sum]
      _ = _ := by rw [q.weighted_slack]
  have hbase := dense_left_deviation_of_pair_sum R D hB hmissRow x y t hdef
  change b * (∑ u, |x u - finiteMean x|) ≤ 4 * z at hbase
  apply le_of_mul_le_mul_left _ hb
  dsimp [p] at hupper
  change b * (∑ u, |x u - finiteMean x|) ≤ b * (6 * a * (finiteMean x + finiteMean y - t))
  linarith only [hbase, hupper]

#print axioms dense_relation_left_deviation

end DLP.PaperC
