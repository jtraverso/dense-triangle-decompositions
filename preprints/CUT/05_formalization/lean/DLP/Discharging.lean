module

public import DLP.Complex

@[expose] public section

/-!
# Proportional first-order discharging

This is Definition 3.1 and the sender estimate of Proposition 3.2 of
Delcourt--Lesgourgues--Postle, for an arbitrary prescribed triangle family.
Zero edge weights are permitted.  The last theorem keeps a quantitative
receipt surplus, which is needed for the robust Farkas argument.
-/

open Finset
open scoped Classical

noncomputable section

namespace DLP.FirstOrder

/-- Charge from a blue edge of weight `p` to a red edge of weight `q`.
The third edge has weight `r`; `d,e` are the red degrees of the blue edge's
endpoints, with `d` at the common endpoint of the sender and receiver. -/
def amount (p q r d e : ℝ) : ℝ :=
  if 0 ≤ p ∧ q < 0 then
    if r < 0 then (-q) * (1 / (2 * d) + 1 / (2 * e))
    else p * (1 / (2 * d))
  else 0

lemma amount_nonneg {p q r d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ amount p q r d e := by
  unfold amount
  split_ifs with hpq hr
  · exact mul_nonneg (neg_nonneg.mpr hpq.2.le)
      (add_nonneg (div_nonneg zero_le_one (by positivity))
        (div_nonneg zero_le_one (by positivity)))
  · exact mul_nonneg hpq.1 (div_nonneg zero_le_one (by positivity))
  · exact le_rfl

lemma amount_zero_sender {p q r d e : ℝ} (hp : p < 0) :
    amount p q r d e = 0 := by simp [amount, not_le.mpr hp]

lemma amount_zero_receiver {p q r d e : ℝ} (hq : 0 ≤ q) :
    amount p q r d e = 0 := by simp [amount, not_lt.mpr hq]

lemma amount_pair_le {p q r d e : ℝ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) (he : 0 ≤ e) (hc : 0 ≤ p + q + r) :
    amount p q r d e + amount p r q e d ≤
      p * ((if q < 0 then 1 / (2 * d) else 0) +
        (if r < 0 then 1 / (2 * e) else 0)) := by
  by_cases hq : q < 0 <;> by_cases hr : r < 0
  · simp only [amount, hp, hq, hr, and_self, ite_true]
    have hcoef : 0 ≤ 1 / (2 * d) + 1 / (2 * e) := by positivity
    have hm := mul_le_mul_of_nonneg_right (by linarith : -q - r ≤ p) hcoef
    nlinarith
  · simp [amount, hp, hq, hr]
  · simp [amount, hp, hq, hr]
  · simp [amount, hp, hq, hr]

lemma half_budget {d : ℝ} (hd : 0 ≤ d) : d * (1 / (2 * d)) ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hd with hd | hd
  · subst d; norm_num
  · have hne : d ≠ 0 := ne_of_gt hd
    have he : d * (1 / (2 * d)) = 1 / 2 := by field_simp
    rw [he]

variable {V : Type*} [Fintype V] [DecidableEq V]

def trans (C : Complex V) (φ : Sym2 V → ℝ) (a b c : V) : ℝ :=
  if C.Tri a b c then
    amount (φ s(a, b)) (φ s(a, c)) (φ s(b, c))
      (C.redDegree φ a) (C.redDegree φ b)
  else 0

def share (C : Complex V) (φ : Sym2 V → ℝ) (a c : V) : ℝ :=
  if c ∈ C.redNbrs φ a then 1 / (2 * C.redDegree φ a) else 0

def sent (C : Complex V) (φ : Sym2 V → ℝ) (a b : V) : ℝ :=
  ∑ c, (trans C φ a b c + trans C φ b a c)

def receipt (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) : ℝ :=
  ∑ w, (trans C φ u w v + trans C φ v w u)

def posPart (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) : ℝ :=
  if C.graph.Adj u v then max (φ s(u, v)) 0 else 0

def negPart (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) : ℝ :=
  if C.graph.Adj u v then max (-φ s(u, v)) 0 else 0

lemma trans_nonneg (C : Complex V) (φ : Sym2 V → ℝ) (a b c : V) :
    0 ≤ trans C φ a b c := by
  unfold trans
  split_ifs
  · exact amount_nonneg (C.redDegree_nonneg φ a) (C.redDegree_nonneg φ b)
  · exact le_rfl

lemma share_nonneg (C : Complex V) (φ : Sym2 V → ℝ) (a c : V) :
    0 ≤ share C φ a c := by
  unfold share
  split_ifs
  · exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (C.redDegree_nonneg φ a))
  · exact le_rfl

lemma receipt_nonneg (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) :
    0 ≤ receipt C φ u v := by
  exact sum_nonneg fun w _ => add_nonneg (trans_nonneg C φ u w v)
    (trans_nonneg C φ v w u)

lemma sum_share_le_half (C : Complex V) (φ : Sym2 V → ℝ) (a : V) :
    ∑ c, share C φ a c ≤ 1 / 2 := by
  classical
  have he : ∑ c, share C φ a c =
      C.redDegree φ a * (1 / (2 * C.redDegree φ a)) := by
    simp only [share, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, Complex.redDegree]
  rw [he]
  exact half_budget (C.redDegree_nonneg φ a)

lemma trans_pair_le (C : Complex V) (φ : Sym2 V → ℝ) (hc : C.Covered φ)
    {a b : V} (hp : 0 ≤ φ s(a, b)) (c : V) :
    trans C φ a b c + trans C φ b a c ≤
      φ s(a, b) * (share C φ a c + share C φ b c) := by
  classical
  have hswap : φ s(b, a) = φ s(a, b) := congrArg φ Sym2.eq_swap
  by_cases ht : C.Tri a b c
  · have ht' := (C.tri_swap_left a b c).mp ht
    have ha := (C.tri_adj ht).2.1
    have hb := (C.tri_adj ht).2.2
    simpa only [trans, ht, ht', ite_true, hswap, share, Complex.mem_redNbrs,
      ha, hb, true_and] using
      amount_pair_le hp (C.redDegree_nonneg φ a) (C.redDegree_nonneg φ b)
        (hc a b c ht)
  · have ht' : ¬C.Tri b a c := fun h => ht ((C.tri_swap_left a b c).mpr h)
    simp only [trans, ht, ht', ite_false, zero_add]
    exact mul_nonneg hp (add_nonneg (share_nonneg C φ a c) (share_nonneg C φ b c))

lemma trans_zero_sender (C : Complex V) (φ : Sym2 V → ℝ)
    {a b : V} (hp : φ s(a, b) < 0) (c : V) : trans C φ a b c = 0 := by
  simp [trans, amount_zero_sender hp]

lemma trans_zero_nonedge (C : Complex V) (φ : Sym2 V → ℝ)
    {a b : V} (hab : ¬C.graph.Adj a b) (c : V) : trans C φ a b c = 0 := by
  have ht : ¬C.Tri a b c := fun h => hab (C.tri_adj h).1
  simp [trans, ht]

/-- Proposition 3.2, including edges of weight zero. -/
lemma sent_le_posPart (C : Complex V) (φ : Sym2 V → ℝ) (hc : C.Covered φ)
    (a b : V) : sent C φ a b ≤ posPart C φ a b := by
  classical
  by_cases hab : C.graph.Adj a b
  · rcases le_or_gt 0 (φ s(a, b)) with hp | hp
    · calc
        sent C φ a b ≤ ∑ c, φ s(a, b) * (share C φ a c + share C φ b c) :=
          sum_le_sum fun c _ => trans_pair_le C φ hc hp c
        _ = φ s(a, b) * ((∑ c, share C φ a c) + ∑ c, share C φ b c) := by
          rw [← mul_sum, sum_add_distrib]
        _ ≤ φ s(a, b) * (1 / 2 + 1 / 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (sum_share_le_half C φ a) (sum_share_le_half C φ b)) hp
        _ = posPart C φ a b := by norm_num [posPart, hab, max_eq_left hp]
    · have hp' : φ s(b, a) < 0 := by simpa only [Sym2.eq_swap] using hp
      simp [sent, trans_zero_sender C φ hp, trans_zero_sender C φ hp',
        posPart, hab, max_eq_right hp.le]
  · have hab' : ¬C.graph.Adj b a := fun h => hab h.symm
    simp [sent, trans_zero_nonedge C φ hab, trans_zero_nonedge C φ hab', posPart, hab]

lemma total_receipt_eq_total_sent (C : Complex V) (φ : Sym2 V → ℝ) :
    (∑ u, ∑ v, receipt C φ u v) = ∑ a, ∑ b, sent C φ a b := by
  unfold receipt sent
  simp only [sum_add_distrib]
  congr 1
  · rw [sum_congr rfl fun u _ => sum_comm]
  · rw [sum_comm]
    rw [sum_congr rfl fun u _ => sum_comm]
    exact sum_comm

lemma posPart_sub_negPart (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) :
    posPart C φ u v - negPart C φ u v =
      if C.graph.Adj u v then φ s(u, v) else 0 := by
  classical
  unfold posPart negPart
  split_ifs with hadj
  · rcases le_or_gt 0 (φ s(u, v)) with hp | hp
    · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]; ring
    · rw [max_eq_right hp.le, max_eq_left (neg_nonneg.mpr hp.le)]; ring
  · ring

/-- Quantitative conservation: a receipt surplus `h` on every red edge
forces the signed edge sum to dominate `h` times the total negative mass.
Both sums use ordered vertex pairs, so each undirected edge is counted twice. -/
theorem quantitative_dual (C : Complex V) (φ : Sym2 V → ℝ) (hc : C.Covered φ)
    {h : ℝ}
    (hr : ∀ u v, C.graph.Adj u v → φ s(u, v) < 0 →
      (1 + h) * (-φ s(u, v)) ≤ receipt C φ u v) :
    h * (∑ u, ∑ v, if C.graph.Adj u v then max (-φ s(u, v)) 0 else 0) ≤
      ∑ u, ∑ v, if C.graph.Adj u v then φ s(u, v) else 0 := by
  classical
  have hreceipt : ∀ u v, (1 + h) * negPart C φ u v ≤ receipt C φ u v := by
    intro u v
    by_cases hadj : C.graph.Adj u v
    · rcases lt_or_ge (φ s(u, v)) 0 with hn | hn
      · simpa [negPart, hadj, max_eq_left (neg_nonneg.mpr hn.le)] using hr u v hadj hn
      · simpa [negPart, hadj, max_eq_right (neg_nonpos.mpr hn)] using receipt_nonneg C φ u v
    · simpa [negPart, hadj] using receipt_nonneg C φ u v
  have htotal : (1 + h) * (∑ u, ∑ v, negPart C φ u v) ≤
      ∑ u, ∑ v, posPart C φ u v := by
    calc
      (1 + h) * (∑ u, ∑ v, negPart C φ u v) =
          ∑ u, ∑ v, (1 + h) * negPart C φ u v := by simp only [mul_sum]
      _ ≤ ∑ u, ∑ v, receipt C φ u v :=
          sum_le_sum fun u _ => sum_le_sum fun v _ => hreceipt u v
      _ = ∑ u, ∑ v, sent C φ u v := total_receipt_eq_total_sent C φ
      _ ≤ ∑ u, ∑ v, posPart C φ u v :=
          sum_le_sum fun u _ => sum_le_sum fun v _ => sent_le_posPart C φ hc u v
  have hdiff : (∑ u, ∑ v, posPart C φ u v) - (∑ u, ∑ v, negPart C φ u v) =
      ∑ u, ∑ v, if C.graph.Adj u v then φ s(u, v) else 0 := by
    simp only [← sum_sub_distrib, posPart_sub_negPart]
  change h * (∑ u, ∑ v, negPart C φ u v) ≤ _
  linarith

end DLP.FirstOrder
