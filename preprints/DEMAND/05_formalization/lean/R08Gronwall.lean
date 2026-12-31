module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DLP.Round8
open Finset

/-- Deterministic comparison for the uniform error on all prefixes. -/
theorem discrete_gronwall (u g : ℕ → ℝ) (n : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hg : ∀ i < n, 0 ≤ g i)
    (hu : ∀ i ≤ n, u i ≤ a+∑ q ∈ range i, g q*u q) :
    u n ≤ a*Real.exp (∑ q ∈ range n, g q) := by
  let v (i : ℕ) := a+∑ q ∈ range i, g q*u q
  have hv (i : ℕ) (hi : i ≤ n) : v i ≤ a*∏ q ∈ range i, (1+g q) := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      have hin : i < n := by omega
      have hgi := hg i hin
      have h := mul_le_mul_of_nonneg_left (hu i hin.le) hgi
      have hrec : v (i+1) ≤ v i*(1+g i) := by
        simp only [v,sum_range_succ]
        linarith only [h]
      calc
        _ ≤ v i*(1+g i) := hrec
        _ ≤ (a*∏ q ∈ range i, (1+g q))*(1+g i) :=
          mul_le_mul_of_nonneg_right (ih hin.le) (by positivity)
        _ = _ := by rw [prod_range_succ,mul_assoc]
  have hp : (∏ i ∈ range n, (1+g i)) ≤ ∏ i ∈ range n, Real.exp (g i) :=
    prod_le_prod₀ (fun i hi => by have := hg i (mem_range.mp hi); positivity)
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (g i))
  calc
    _ ≤ v n := hu n le_rfl
    _ ≤ a*∏ i ∈ range n, (1+g i) := hv n le_rfl
    _ ≤ a*∏ i ∈ range n, Real.exp (g i) := mul_le_mul_of_nonneg_left hp ha
    _ = _ := by rw [Real.exp_sum]

/-- Compare the discrete inverse remaining-mass sum to its logarithmic
integral without adding an error at either endpoint. -/
theorem sum_inverse_remaining_mass (b : ℝ) (j : ℕ) (hb : 0 < b-j) :
    (∑ i ∈ range j, (1 : ℝ)/(b-i)) ≤ Real.log b-Real.log (b-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : 0 < b-j := by push_cast at hb; linarith
    have hnext : 0 < b-(j+1 : ℝ) := by simpa only [Nat.cast_add,Nat.cast_one] using hb
    have hl := Real.log_le_sub_one_of_pos (div_pos hnext hj)
    rw [Real.log_div hnext.ne' hj.ne'] at hl
    have hquot : (b-(j+1 : ℝ))/(b-j)-1 = -(1/(b-j)) := by
      field_simp [hj.ne'] <;> ring
    rw [hquot] at hl
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one]
    linarith only [ih hj,hl]

theorem relative_gronwall_horizon (u : ℕ → ℝ) (b : ℝ) (j : ℕ) {a c : ℝ}
    (hb : 0 < b-j) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : ∀ i ≤ j, u i ≤ a+∑ q ∈ range i, (c/(b-q))*u q) :
    u j ≤ a*Real.exp (c*(Real.log b-Real.log (b-j))) := by
  have hnon (i : ℕ) (hi : i < j) : 0 ≤ c/(b-i) := by
    have hcast : (i : ℝ) ≤ j := by exact_mod_cast hi.le
    exact div_nonneg hc (by linarith)
  have hG := discrete_gronwall u (fun q => c/(b-q)) j ha hnon hu
  have hs : (∑ q ∈ range j, c/(b-q)) ≤ c*(Real.log b-Real.log (b-j)) := by
    have he : (∑ q ∈ range j, c/(b-q)) = c*(∑ q ∈ range j, (1 : ℝ)/(b-q)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by simp [div_eq_mul_inv])
    rw [he]
    exact mul_le_mul_of_nonneg_left (sum_inverse_remaining_mass b j hb) hc
  exact hG.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) ha)

end DLP.Round8

#print axioms DLP.Round8.discrete_gronwall
#print axioms DLP.Round8.sum_inverse_remaining_mass
#print axioms DLP.Round8.relative_gronwall_horizon
