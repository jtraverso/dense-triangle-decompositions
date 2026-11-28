module

public import R10GibbsDual
public import R10EntropyInterior
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace DLP.R10
open Finset Filter
open scoped Topology

/-- A positive optimum on the unit-load fibre has edge potentials for its
entropy gradient. The perturbations used here stay in the same fibre. -/
theorem entropy_maximizer_gibbs {E T : Type*} [Fintype E] [Fintype T]
    (A : Matrix E T ℝ) (x : T → ℝ) (hx : ∀ t, 0 < x t)
    (hload : ∀ e, ∑ t, A e t * x t = 1)
    (hmax : ∀ y : T → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, A e t * y t = 1) →
      (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) :
    ∃ potential : E → ℝ, ∀ t, Real.log (x t) + 1 = ∑ e, A e t * potential e := by
  apply exists_edge_potential A
  intro d hd
  let y (s : ℝ) (t : T) := x t+s*d t
  let score (s : ℝ) := ∑ t, Real.negMulLog (y s t)
  have hpos : ∀ᶠ s : ℝ in 𝓝 0, ∀ t, 0 < y s t := by
    have h (t : T) : ∀ᶠ s : ℝ in 𝓝 0, 0 < y s t := by
      have hc : Continuous (fun s : ℝ => y s t) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact (continuous_const.continuousAt.eventually_lt hc.continuousAt
        (by simpa [y] using hx t))
    simpa only [Set.mem_univ, true_implies] using
      (Filter.eventually_all_finite (Set.finite_univ (α := T))).mpr (fun t _ => h t)
  have hyl (s : ℝ) (e : E) : ∑ t, A e t * y s t = 1 := by
    have hd' : ∑ t, A e t*d t = 0 := congrFun hd e
    calc
      _ = ∑ t, (A e t*x t+s*(A e t*d t)) := by
        apply sum_congr rfl
        intro t _
        dsimp [y]
        ring
      _ = 1 := by rw [sum_add_distrib, ← mul_sum, hd', mul_zero, add_zero, hload e]
  have hlocal : IsLocalMax score 0 := by
    filter_upwards [hpos] with s hs
    simpa [score,y] using hmax (y s) (fun t => (hs t).le) (hyl s)
  have hder : HasDerivAt score (∑ t, (-Real.log (x t)-1)*d t) 0 := by
    apply HasDerivAt.fun_sum
    intro t _
    have hline : HasDerivAt (fun s => y s t) (d t) 0 := by
      simpa only [y, id_eq, one_mul] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (d t)).const_add (x t))
    have hfun : HasDerivAt Real.negMulLog (-Real.log (x t)-1) (y 0 t) := by
      simpa [y] using Real.hasDerivAt_negMulLog (hx t).ne'
    exact hfun.comp 0 hline
  have hz := hlocal.hasDerivAt_eq_zero hder
  rw [← neg_eq_zero] at hz
  rw [← sum_neg_distrib] at hz
  convert hz using 1
  apply sum_congr rfl
  intro t _
  ring

end DLP.R10

#print axioms DLP.R10.entropy_maximizer_gibbs
