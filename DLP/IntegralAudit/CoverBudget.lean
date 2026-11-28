module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! R16 candidate: scalar budget for an entirely deterministic fixed-tolerance
cover-down.  The selection induction (sets of candidates and used edges) is
separate from this arithmetic lemma.  R11's LLL is still needed for the
stronger entropy error in the current proof. -/
namespace DLP.IntegralAudit

/-- A cap T near K/8, D <= K^2/(64 n), and at most nD/2 residual edges
make the union of saturated auxiliaries and used-neighbour exclusions
strictly smaller than K. -/
theorem cover_exclusions (n K D T C : ℝ)
    (hn : 0 < n) (hK : 0 < K) (hKn : K ≤ n) (hD : 0 ≤ D)
    (hTlo : K / 16 ≤ T) (hThi : T ≤ K / 8)
    (hsmall : 64 * n * D ≤ K^2)
    (hC : 0 ≤ C) (hcap : C * T ≤ n * D / 2) :
    C + 2 * D + 4 * T < K := by
  have hnk : K * D ≤ n * D := mul_le_mul_of_nonneg_right hKn hD
  have hD' : D ≤ K / 64 := by
    have hh : K * (64 * D) ≤ K * K := by nlinarith
    by_contra! hbad
    have hp := mul_pos hK (sub_pos.mpr hbad)
    nlinarith
  have hc₀ : C * (K / 16) ≤ C * T := mul_le_mul_of_nonneg_left hTlo hC
  have hc₁ : K * C ≤ K * (K / 8) := by nlinarith
  have hc₂ : C ≤ K / 8 := by
    by_contra! hbad
    have hp := mul_pos hK (sub_pos.mpr hbad)
    nlinarith
  linarith

/-- Exact integer cap satisfies the required interval for K >= 16. -/
theorem cover_cap (K : ℕ) (hK : 16 ≤ K) :
    K ≤ 16 * (K / 8) ∧ 8 * (K / 8) ≤ K := by omega

end DLP.IntegralAudit
