module

public import R16PowerReserveSelection
public import R08GoodPhysicalHistories

@[expose] public section

namespace DLP.Round8
open Filter Round16
open scoped Topology

noncomputable section

/-- A positive gap between the squared-deviation exponent and the
denominator exponent gives the one-quarter Freedman budget after the
union bound over edge (or vertex) and time. -/
theorem eventually_power_freedman_budget {l c u M S W : ℝ}
    (hgap : 0 < 2*l-c-u) (hM : 0 < M) (hS : 0 < S) (hW : 0 ≤ W) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ lam J V pref : ℝ,
      (n : ℝ)^l ≤ lam → 0 < J → J ≤ M*(n : ℝ)^c →
      0 < lam+V → lam+V ≤ S*(n : ℝ)^u →
      pref ≤ W*(n : ℝ)^4 →
      pref*(2*Real.exp (-(lam^2/(2*J*(lam+V))))) ≤ 1/4 := by
  let a := 2*l-c-u
  let b := 1/(2*M*S)
  have hb : 0 < b := by dsimp [b]; positivity
  have hTail := eventually_polynomial_exp_rpow_lt hgap hb (ε := 1/4) (by norm_num) 4 (2*W)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hTail.natCast_atTop
  refine ⟨max N₀ 1,?_⟩
  intro n hn lam J V pref hLam hJ₀ hJ hVar₀ hVar hPref
  have hn₀ : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from (le_max_right N₀ 1).trans hn)
  have hpow : ((n : ℝ)^l)^2 = (n : ℝ)^a*((n : ℝ)^c*(n : ℝ)^u) := by
    rw [← Real.rpow_add hn₀,← Real.rpow_add hn₀,← Real.rpow_natCast,← Real.rpow_mul hn₀.le]
    congr 1
    dsimp [a]
    norm_num <;> ring
  have hB : b*(n : ℝ)^a ≤ lam^2/(2*J*(lam+V)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hDen : 2*J*(lam+V) ≤ 2*(M*(n : ℝ)^c)*(S*(n : ℝ)^u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) hVar hVar₀.le (by positivity)
    calc
      _ ≤ (b*(n : ℝ)^a)*(2*(M*(n : ℝ)^c)*(S*(n : ℝ)^u)) :=
        mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = ((n : ℝ)^l)^2 := by rw [hpow]; dsimp [b]; field_simp [hM.ne',hS.ne'] <;> ring
      _ ≤ _ := by
        have h₀ : (0 : ℝ) ≤ (n : ℝ)^l := Real.rpow_nonneg hn₀.le _
        exact pow_le_pow_left₀ h₀ hLam 2
  have hExp := Real.exp_le_exp.mpr (neg_le_neg hB)
  refine le_of_lt ?_
  calc
    _ ≤ (W*(n : ℝ)^4)*(2*Real.exp (-(lam^2/(2*J*(lam+V))))) :=
      mul_le_mul_of_nonneg_right hPref (by positivity)
    _ ≤ (W*(n : ℝ)^4)*(2*Real.exp (-(b*(n : ℝ)^a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by norm_num)) (by positivity)
    _ = (2*W)*(n : ℝ)^4*Real.exp (-(b*(n : ℝ)^a)) := by ring
    _ < _ := hN₀ _ ((le_max_left _ _).trans hn)

/-- The load and degree tails in R8 use positive gaps β and 1/4,
respectively, with the degree-monitoring threshold n^(3/4). -/
theorem power_freedman_exponent_gaps (a β : ℝ) (hβ : 0 < β) :
    0 < 2*(-1/2+a+β)-(-1+2*a)-β ∧
      (0 : ℝ) < 2*(3/4)-0-5/4 := by
  constructor
  · linarith
  · norm_num

end
end DLP.Round8

#print axioms DLP.Round8.eventually_power_freedman_budget
#print axioms DLP.Round8.power_freedman_exponent_gaps
