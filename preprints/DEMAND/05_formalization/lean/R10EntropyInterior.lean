module

public import R10EntropyExistence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace DLP.R10
open Finset

private theorem mix_load {E T : Type*} [Fintype T] (A : E → T → ℝ)
    (x y : T → ℝ) (a b : ℝ) (hab : a+b=1)
    (hx : ∀ e, ∑ t, A e t * x t = 1) (hy : ∀ e, ∑ t, A e t * y t = 1) (e : E) :
    ∑ t, A e t * (a*x t+b*y t) = 1 := by
  calc
    _ = ∑ t, (a*(A e t*x t)+b*(A e t*y t)) := by
      apply sum_congr rfl
      intro t _
      ring
    _ = 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hx e, hy e, mul_one, mul_one, hab]

private theorem entropy_mix {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a * Real.negMulLog x + b * Real.negMulLog y ≤ Real.negMulLog (a*x+b*y) := by
  simpa only [smul_eq_mul] using
    Real.strictConcaveOn_negMulLog.concaveOn.2 hx hy ha hb hab

/-- A positive feasible seed forces every entropy maximizer into the
positive orthant. Mixing toward the seed gains an arbitrarily large
first-order contribution at any coordinate that was zero. -/
theorem entropy_maximizer_pos {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (x seed : T → ℝ)
    (hx : ∀ t, 0 ≤ x t) (hseed : ∀ t, 0 < seed t)
    (hxload : ∀ e, ∑ t, A e t * x t = 1) (hsload : ∀ e, ∑ t, A e t * seed t = 1)
    (hmax : ∀ y : T → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, A e t * y t = 1) →
      (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) :
    ∀ i, 0 < x i := by
  classical
  intro i
  by_contra! hi
  have hxi : x i = 0 := le_antisymm hi (hx i)
  let X := ∑ t, Real.negMulLog (x t)
  let Y := ∑ t, Real.negMulLog (seed t)
  let C := |X-Y| + 1
  let b := Real.exp (-(C/seed i))
  let a := 1-b
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : 0 < b := Real.exp_pos _
  have hb1 : b < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hC (hseed i)))
  have ha : 0 ≤ a := sub_nonneg.mpr hb1.le
  have hab : a+b=1 := by dsimp [a]; ring
  let y (t : T) := a*x t+b*seed t
  let f (t : T) := a * Real.negMulLog (x t)+b * Real.negMulLog (seed t)
  let g (t : T) := if t = i then b*C else 0
  have hterm (t : T) : f t + g t ≤ Real.negMulLog (y t) := by
    by_cases ht : t = i
    · subst t
      have hlog : Real.log b = -(C/seed i) := Real.log_exp _
      have hcancel : seed i * (C/seed i) = C := by field_simp [(hseed i).ne']
      have hmul : Real.negMulLog b * seed i = b*C := by
        change -b * Real.log b * seed i = b*C
        rw [hlog]
        calc
          _ = b * (seed i * (C/seed i)) := by ring
          _ = _ := by rw [hcancel]
      simp only [f, g, y, hxi, Real.negMulLog_zero, mul_zero, zero_add, if_true,
        Real.negMulLog_mul]
      rw [mul_comm (seed i), hmul]
      exact add_comm _ _ |>.le
    · simpa only [f, g, y, if_neg ht, add_zero] using
        entropy_mix (hx t) (hseed t).le ha hb.le hab
  have hsum : a*X+b*Y+b*C ≤ ∑ t, Real.negMulLog (y t) := by
    have h := sum_le_sum (s := univ) (fun t _ => hterm t)
    simpa only [f,g,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true,X,Y] using h
  have hupper : (∑ t, Real.negMulLog (y t)) ≤ X := hmax y
    (fun t => add_nonneg (mul_nonneg ha (hx t)) (mul_nonneg hb.le (hseed t).le))
    (mix_load A x seed a b hab hxload hsload)
  have hgap : 0 < C-(X-Y) := by
    dsimp only [C]
    linarith only [le_abs_self (X-Y)]
  nlinarith only [hsum,hupper,mul_pos hb hgap,congrArg (fun k : ℝ => k*X) hab]

/-- Strict concavity makes the entropy optimum unique on each feasible
nonnegative load fibre. -/
theorem entropy_maximizer_unique {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (x y : T → ℝ) (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t)
    (hxload : ∀ e, ∑ t, A e t * x t = 1) (hyload : ∀ e, ∑ t, A e t * y t = 1)
    (hxy : (∑ t, Real.negMulLog (x t)) ≤ ∑ t, Real.negMulLog (y t))
    (hyx : (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t))
    (hmax : ∀ z : T → ℝ, (∀ t, 0 ≤ z t) → (∀ e, ∑ t, A e t * z t = 1) →
      (∑ t, Real.negMulLog (z t)) ≤ ∑ t, Real.negMulLog (x t)) : x = y := by
  classical
  by_contra hne
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by simpa [funext_iff] using hne
  let a : ℝ := 1/2
  have ha : 0 < a := by dsimp [a]; norm_num
  have haa : a+a=1 := by dsimp [a]; norm_num
  let z (t : T) := a*x t+a*y t
  have hstrict : a * (∑ t, Real.negMulLog (x t)) + a * (∑ t, Real.negMulLog (y t)) <
      ∑ t, Real.negMulLog (z t) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_lt_sum (fun t _ => entropy_mix (hx t) (hy t) ha.le ha.le haa)
      ⟨i, mem_univ _, by simpa only [smul_eq_mul] using
        Real.strictConcaveOn_negMulLog.2 (hx i) (hy i) hi ha ha haa⟩
  have hup := hmax z (fun t => add_nonneg (mul_nonneg ha.le (hx t)) (mul_nonneg ha.le (hy t)))
    (mix_load A x y a a haa hxload hyload)
  rw [le_antisymm hxy hyx] at hup hstrict
  dsimp only [a] at hstrict
  linarith only [hup,hstrict]

end DLP.R10

#print axioms DLP.R10.entropy_maximizer_pos
#print axioms DLP.R10.entropy_maximizer_unique
