import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset
namespace FixedPacking
open Finset
open scoped BigOperators

variable {E T : Type*}

/-- Exact cancellation in the entropy response, once the cross-entropy
identity (stationarity against a feasible extension) and masses are given. -/
theorem entropy_response (I : Finset T) (p u : T → ℝ) (S L b m lost : ℝ)
    (hp : ∀ t ∈ I, 0 < p t) (hu : ∀ t ∈ I, 0 < u t)
    (massP : ∑ t ∈ I, p t = b-m) (massU : ∑ t ∈ I, u t = b-lost)
    (stat : -(∑ t ∈ I, p t * Real.log (u t)) = S+L) :
    (-(∑ t ∈ I, p t * Real.log (p t)) - 2*(b-m)) - (S-2*b) - L =
      (3*m-lost) - ∑ t ∈ I, (p t * Real.log (p t/u t)-p t+u t) := by
  have ratio : (∑ t ∈ I, p t * Real.log (p t/u t)) =
      (∑ t ∈ I, p t * Real.log (p t)) - ∑ t ∈ I, p t * Real.log (u t) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Real.log_div (hp t ht).ne' (hu t ht).ne', mul_sub]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,ratio,massP,massU]
  linarith


end FixedPacking
