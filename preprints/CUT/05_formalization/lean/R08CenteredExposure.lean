module

public import R08AdaptiveExposure

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman

variable {n : ℕ} {S A X : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Updating the current table changes the compensated score by the
centered increment at its selected coordinate. -/
theorem compensatedScore_increment (p : Fin n → S → A → ℝ)
    (index : X → S) (step : Fin n → X → A → X) (initial : X)
    (g : ℕ → X → ℝ) (i : Fin n) (ω : Fin n → S → A) (row : S → A) :
    let x := adaptiveState index step initial i ω
    compensatedScore p index step initial g (i+1) (Function.update ω i row) -
      compensatedScore p index step initial g i ω =
      g (i+1) (step i x (row (index x)))-g i x-adaptiveDrift p index step g i x := by
  intro x
  have hstate := (adaptiveState_adapted index step initial i).update i le_rfl ω row
  have hscore := (compensatedScore_adapted p index step initial g i).update i le_rfl ω row
  rw [← hscore]
  unfold compensatedScore
  rw [sum_range_succ]
  simp only [adaptiveState,dite_eq_left i.isLt,hstate,Function.update_self,x]
  ring

/-- The pointwise jump bound and the absolute conditional moment for
Freedman follow from the corresponding uncentered bounds at the
current state. The pointwise estimate only uses supported choices. -/
theorem compensatedScore_step_bounds (p : Fin n → S → A → ℝ) (hp : ∀ i, IsPMF (p i))
    (index : X → S) (step : Fin n → X → A → X) (initial : X)
    (g : ℕ → X → ℝ) (i : Fin n) (ω : Fin n → S → A) {J M : ℝ} :
    let x := adaptiveState index step initial i ω
    let Δ := fun a => g (i+1) (step i x a)-g i x
    (∀ a, p i (index x) a ≠ 0 → |Δ a| ≤ J) →
    (∑ a, p i (index x) a*|Δ a|) ≤ M →
    (∀ row, decisionTableLaw p i row ≠ 0 →
      |compensatedScore p index step initial g (i+1) (Function.update ω i row) -
        compensatedScore p index step initial g i ω| ≤ J+M) ∧
    condAbsInc (decisionTableLaw p) (compensatedScore p index step initial g) i ω ≤ 2*M := by
  classical
  intro x Δ hJ hM
  let d := adaptiveDrift p index step g i x
  have hd : |d| ≤ M := calc
    _ ≤ ∑ a, |p i (index x) a*Δ a| := abs_sum_le_sum_abs _ _
    _ = ∑ a, p i (index x) a*|Δ a| := sum_congr rfl (fun a _ => by
      rw [abs_mul,abs_of_nonneg ((hp i).1 (index x) a)])
    _ ≤ _ := hM
  have hm (a : A) : |Δ a-d| ≤ |Δ a|+|d| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (Δ a) (-d)
  constructor
  · intro row hrow
    have hsupport : p i (index x) (row (index x)) ≠ 0 := by
      intro hzero
      apply hrow
      exact prod_eq_zero (mem_univ (index x)) hzero
    rw [compensatedScore_increment]
    exact (hm _).trans (add_le_add (hJ _ hsupport) hd)
  · unfold condAbsInc
    simp only [compensatedScore_increment]
    change (∑ row, decisionTableLaw p i row*|Δ (row (index x))-d|) ≤ 2*M
    rw [decisionTable_marginal p hp i (index x) (fun a => |Δ a-d|)]
    calc
      _ ≤ ∑ a, p i (index x) a*(|Δ a|+|d|) :=
        sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hm a) ((hp i).1 (index x) a))
      _ = (∑ a, p i (index x) a*|Δ a|)+|d| := by
        simp only [mul_add,sum_add_distrib,← sum_mul,(hp i).2 (index x),one_mul]
      _ ≤ _ := by linarith

end DLP.Round8

#print axioms DLP.Round8.compensatedScore_increment
#print axioms DLP.Round8.compensatedScore_step_bounds
