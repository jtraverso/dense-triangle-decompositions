module

public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace DLP.PaperC

/-- After clearing denominators, the forcing bound leaves slack at least 1/25. -/
theorem complete_forcing_order_arithmetic (n M : Nat) (hn : 74 ≤ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 3) (hM : M ≤ (n - 1) / 4) :
    25 * (637 + 500 * M) ≤ 24 * 137 * n ∧ 3 * M + 6 < n := by
  have hbound : 4 * M + 1 ≤ n := by omega
  by_cases hn79 : 79 ≤ n
  · omega
  · have hsmall : n = 75 := by omega
    subst n
    omega

/-- The entire M ≤ 51n/200 band leaves the same slack from order 154. -/
theorem complete_stability_order_arithmetic (n M : Nat) (hn : 154 ≤ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 3) (hM : 200 * M ≤ 51 * n) :
    25 * (637 + 500 * M) ≤ 24 * 137 * n ∧ 3 * M + 6 < n := by
  by_cases hn159 : 159 ≤ n
  · omega
  · have hsmall : n = 157 := by omega
    subst n
    omega

-- The preceding admissible orders violate the respective fixed-slack tests.
example : ¬ 25 * (637 + 500 * ((73 - 1) / 4 : Nat)) ≤ 24 * 137 * 73 := by decide
example : ¬ 25 * (637 + 500 * ((51 * 153) / 200 : Nat)) ≤ 24 * 137 * 153 := by decide

#print axioms complete_forcing_order_arithmetic
#print axioms complete_stability_order_arithmetic

end DLP.PaperC
