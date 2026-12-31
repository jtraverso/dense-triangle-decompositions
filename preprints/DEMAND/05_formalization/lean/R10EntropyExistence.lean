module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace DLP.R10
open Finset

/-- The entropy maximum is attained on a nonempty unit-load polytope.
Each column must have a unit entry, which bounds its feasible weights by one. -/
theorem exists_entropy_maximizer {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (hA : ∀ e t, 0 ≤ A e t)
    (hunit : ∀ t, ∃ e, A e t = 1)
    (seed : T → ℝ) (hseed : ∀ t, 0 ≤ seed t)
    (hload : ∀ e, ∑ t, A e t * seed t = 1) :
    ∃ x : T → ℝ, (∀ t, 0 ≤ x t) ∧ (∀ e, ∑ t, A e t * x t = 1) ∧
      ∀ y : T → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, A e t * y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t) := by
  classical
  let P : Set (T → ℝ) := {x | (∀ t, 0 ≤ x t) ∧ ∀ e, ∑ t, A e t * x t = 1}
  have hclosed : IsClosed P := by
    have heq : P = (⋂ t : T, {x : T → ℝ | 0 ≤ x t}) ∩
        (⋂ e : E, {x : T → ℝ | ∑ t, A e t * x t = 1}) := by
      ext x
      simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [heq]
    apply IsClosed.inter <;> apply isClosed_iInter
    · intro t
      exact isClosed_le continuous_const (continuous_apply t)
    · intro e
      exact isClosed_eq (continuous_finsetSum _ fun t _ =>
        continuous_const.mul (continuous_apply t)) continuous_const
  have hbox : P ⊆ Set.Icc (0 : T → ℝ) 1 := by
    intro x hx
    refine ⟨hx.1, fun t => ?_⟩
    change x t ≤ (1 : ℝ)
    obtain ⟨e,he⟩ := hunit t
    have h := single_le_sum (f := fun s => A e s * x s)
      (fun s _ => mul_nonneg (hA e s) (hx.1 s)) (mem_univ t)
    simpa only [he, one_mul, hx.2 e] using h
  have hcompact : IsCompact P := isCompact_Icc.of_isClosed_subset hclosed hbox
  have hcont : Continuous (fun x : T → ℝ => ∑ t, Real.negMulLog (x t)) :=
    continuous_finsetSum _ fun t _ => Real.continuous_negMulLog.comp (continuous_apply t)
  obtain ⟨x,hx,hmax⟩ := hcompact.exists_isMaxOn ⟨seed,hseed,hload⟩ hcont.continuousOn
  exact ⟨x,hx.1,hx.2,fun y hy hyl => hmax (show y ∈ P from ⟨hy,hyl⟩)⟩

end DLP.R10

#print axioms DLP.R10.exists_entropy_maximizer
