/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.

The ordered-pair Farkas adapter follows RequestProject/Fractional/Final.lean
in nash-williams-lean@2603197abdbf0a600ec663f6f046f70fbd209d4a,
modified here for arbitrary face families and nonconstant demands.
-/
module

public import DLP.Complex
public import DLP.Robust

@[expose] public section

open Finset Classical

noncomputable section

namespace DLP.Complex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every undirected graph edge contributes twice to this sum. -/
def edgeSum (C : DLP.Complex V) (φ : Sym2 V → ℝ) : ℝ := by
  classical
  exact ∑ u, ∑ v, if C.graph.Adj u v then φ s(u, v) else 0

lemma edgeSum_add (C : DLP.Complex V) (φ ψ : Sym2 V → ℝ) :
    C.edgeSum (fun e => φ e + ψ e) = C.edgeSum φ + C.edgeSum ψ := by
  classical
  simp only [edgeSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : C.graph.Adj u v <;> simp [huv]

lemma edgeSum_sub (C : DLP.Complex V) (φ ψ : Sym2 V → ℝ) :
    C.edgeSum (fun e => φ e - ψ e) = C.edgeSum φ - C.edgeSum ψ := by
  classical
  simp only [edgeSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : C.graph.Adj u v <;> simp [huv]

lemma edgeSum_mul (C : DLP.Complex V) (a : ℝ) (φ : Sym2 V → ℝ) :
    C.edgeSum (fun e => a * φ e) = a * C.edgeSum φ := by
  classical
  simp only [edgeSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : C.graph.Adj u v <;> simp [huv]

lemma edgeSum_mono (C : DLP.Complex V) (φ ψ : Sym2 V → ℝ)
    (h : ∀ u v, C.graph.Adj u v → φ s(u, v) ≤ ψ s(u, v)) :
    C.edgeSum φ ≤ C.edgeSum ψ := by
  classical
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  by_cases huv : C.graph.Adj u v <;> simp [edgeSum, huv, h u v]

lemma absolute_edgeSum (C : DLP.Complex V) (φ : Sym2 V → ℝ) :
    C.edgeSum (fun e => |φ e|) =
      C.edgeSum φ + 2 * C.edgeSum (fun e => max (-φ e) 0) := by
  simp only [Robust.abs_eq_self_add_twice_negative, edgeSum_add, edgeSum_mul]

/-- Quantitative form of the graph dual inequality. -/
lemma absolute_margin_of_negative (C : DLP.Complex V) (h : ℝ) (hh : 0 ≤ h)
    (φ : Sym2 V → ℝ)
    (hm : h * C.edgeSum (fun e => max (-φ e) 0) ≤ C.edgeSum φ) :
    (h / (2 + h)) * C.edgeSum (fun e => |φ e|) ≤ C.edgeSum φ := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2 + h), absolute_edgeSum]
  nlinarith

private lemma triangle_ordered_sum (G : SimpleGraph V) (y : V × V → ℝ)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ∑ p : V × V, (if G.Adj p.1 p.2 ∧ p.1 ∈ ({a, b, c} : Finset V) ∧
      p.2 ∈ ({a, b, c} : Finset V) then (1 : ℝ) else 0) * y p =
      (y (a, b) + y (b, a)) + (y (a, c) + y (c, a)) +
        (y (b, c) + y (c, b)) := by
  classical
  have h1 := hab.ne
  have h2 := hac.ne
  have h3 := hbc.ne
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul]
  have hsum : ∀ u, ∑ v, (if G.Adj u v ∧ u ∈ ({a, b, c} : Finset V) ∧
      v ∈ ({a, b, c} : Finset V) then y (u, v) else 0) =
      if u ∈ ({a, b, c} : Finset V) then
        ∑ v ∈ ({a, b, c} : Finset V), (if G.Adj u v then y (u, v) else 0) else 0 := by
    intro u
    split_ifs with hu
    · rw [← sum_filter, ← sum_filter]
      congr 1
      ext v
      simp [hu, and_comm]
    · simp [hu]
  simp only [hsum]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have ha : a ∉ ({b, c} : Finset V) := by simp [h1, h2]
  have hb : b ∉ ({c} : Finset V) := by simp [h3]
  simp only [sum_insert ha, sum_insert hb, sum_singleton]
  simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  ring

/-- The quantitative dual implies robust fractional decomposition on the prescribed faces. -/
theorem weights_of_absolute_dual (C : DLP.Complex V) (θ : ℝ)
    (hdual : ∀ φ : Sym2 V → ℝ, C.Covered φ →
      θ * C.edgeSum (fun e => |φ e|) ≤ C.edgeSum φ)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v → |b s(u, v) - 1| ≤ θ) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u, v) := by
  classical
  let A : {t // t ∈ C.faces} → V × V → ℝ :=
    fun t p => if C.graph.Adj p.1 p.2 ∧ p.1 ∈ t.1 ∧ p.2 ∈ t.1 then 1 else 0
  let b' : V × V → ℝ := fun p => if C.graph.Adj p.1 p.2 then b s(p.1, p.2) else 0
  obtain ⟨x, hx, hxb⟩ := NashWilliams.Frac.farkas A b' (by
    intro y hy
    let φ : Sym2 V → ℝ := Sym2.lift
      ⟨fun a b => y (a, b) + y (b, a), fun a b => add_comm _ _⟩
    have hcov : C.Covered φ := by
      intro a b c htri
      have hadj := C.tri_adj htri
      have ht := hy ⟨{a, b, c}, htri⟩
      simp only [A] at ht
      rw [triangle_ordered_sum C.graph y hadj.1 hadj.2.1 hadj.2.2] at ht
      simpa [φ] using ht
    have hlow : 0 ≤ C.edgeSum (fun e => b e * φ e) := by
      have hm := hdual φ hcov
      calc
        0 ≤ C.edgeSum φ - θ * C.edgeSum (fun e => |φ e|) := sub_nonneg.mpr hm
        _ = C.edgeSum (fun e => φ e - θ * |φ e|) := by
          rw [edgeSum_sub, edgeSum_mul]
        _ ≤ C.edgeSum (fun e => b e * φ e) := by
          apply edgeSum_mono
          intro u v huv
          exact Robust.demand_mul_lower_bound θ _ _ (hb u v huv)
    have hsym : (∑ a, ∑ c, if C.graph.Adj a c then b s(a, c) * y (c, a) else 0) =
        ∑ a, ∑ c, if C.graph.Adj a c then b s(a, c) * y (a, c) else 0 := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro c _
      rw [show s(c, a) = s(a, c) from Sym2.eq_swap]
      simp only [C.graph.adj_comm]
    have hsplit : C.edgeSum (fun e => b e * φ e) =
        (∑ a, ∑ c, if C.graph.Adj a c then b s(a, c) * y (a, c) else 0) +
        (∑ a, ∑ c, if C.graph.Adj a c then b s(a, c) * y (c, a) else 0) := by
      simp only [edgeSum, ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro c _
      split_ifs <;> simp [φ, mul_add]
    have hgoal : ∑ k, b' k * y k =
        ∑ a, ∑ c, if C.graph.Adj a c then b s(a, c) * y (a, c) else 0 := by
      rw [Fintype.sum_prod_type]
      simp [b', ite_mul]
    rw [hgoal]
    rw [hsplit, hsym] at hlow
    linarith)
  refine ⟨fun t => if h : t ∈ C.faces then x ⟨t, h⟩ else 0, ?_, ?_, ?_⟩
  · intro t
    dsimp only
    split_ifs <;> simp [hx]
  · intro t ht
    simp [ht]
  · intro u v huv
    have hev := congrFun hxb (u, v)
    simp only [A, b', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, huv,
      true_and, if_true] at hev
    rw [← hev, sum_filter, ← sum_coe_sort C.faces]
    apply sum_congr rfl
    intro t _
    simp only [t.2, dite_true]
    split_ifs <;> simp

theorem weights_of_negative_dual (C : DLP.Complex V) (h : ℝ) (hh : 0 ≤ h)
    (hdual : ∀ φ : Sym2 V → ℝ, C.Covered φ →
      h * C.edgeSum (fun e => max (-φ e) 0) ≤ C.edgeSum φ)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v → |b s(u, v) - 1| ≤ h / (2 + h)) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
      (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u, v) := by
  apply weights_of_absolute_dual C (h / (2 + h)) _ b hb
  intro φ hφ
  exact absolute_margin_of_negative C h hh φ (hdual φ hφ)

end DLP.Complex
