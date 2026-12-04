module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The signed Frobenius inequality used by S10

This is the matrix identity and inequality, proved for arbitrary finite real
symmetric matrices. The later passage from graph row estimates to twin
existence is not an input to, or a conclusion of, this module.
-/

namespace DLP.S10Frobenius

open scoped BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

def frobeniusSq (A : Matrix V V ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

def paritySign (p : Bool) : ℝ := if p then -1 else 1

omit [DecidableEq V] in
theorem frobeniusSq_eq_trace_square (A : Matrix V V ℝ) (hA : A.IsSymm) :
    frobeniusSq A = Matrix.trace (A * A) := by
  unfold frobeniusSq Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hA.apply i j]
  ring

theorem signed_trace_formula (T : Matrix V V ℝ) (hT : T.IsSymm) (p : V → Bool) :
    Matrix.trace (Matrix.diagonal (paritySign ∘ p) * T *
      Matrix.diagonal (paritySign ∘ p) * T) =
      ∑ i, ∑ j, paritySign (p i) * paritySign (p j) * (T i j)^2 := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hT.apply i j]
  simp only [Function.comp_apply]
  ring

theorem signed_trace_le_frobenius (T : Matrix V V ℝ) (hT : T.IsSymm)
    (p : V → Bool) :
    Matrix.trace (Matrix.diagonal (paritySign ∘ p) * T *
      Matrix.diagonal (paritySign ∘ p) * T) ≤ frobeniusSq T := by
  rw [signed_trace_formula T hT p]
  unfold frobeniusSq
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hsign : paritySign (p i) * paritySign (p j) ≤ 1 := by
    cases p i <;> cases p j <;> norm_num [paritySign]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsign (sq_nonneg (T i j))

/-- The exact trace identity behind the S10 discharging/rigidity argument. -/
theorem signed_frobenius_trace_identity (S : Matrix V V ℝ) (hS : S.IsSymm)
    (p : V → Bool) :
    frobeniusSq (S * Matrix.diagonal (paritySign ∘ p) * S) =
      Matrix.trace (Matrix.diagonal (paritySign ∘ p) * (S*S) *
        Matrix.diagonal (paritySign ∘ p) * (S*S)) := by
  let P := Matrix.diagonal (paritySign ∘ p)
  have hSPS : (S * P * S).IsSymm := by
    unfold Matrix.IsSymm
    simp only [Matrix.transpose_mul, P, Matrix.diagonal_transpose, hS.eq,
      Matrix.mul_assoc]
  change frobeniusSq (S*P*S) = Matrix.trace (P*(S*S)*P*(S*S))
  rw [frobeniusSq_eq_trace_square _ hSPS]
  calc
    Matrix.trace ((S*P*S)*(S*P*S)) = Matrix.trace (S*(P*S*S*P*S)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((P*S*S*P*S)*S) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (P*(S*S)*P*(S*S)) := by simp only [Matrix.mul_assoc]

/-- Frobenius contraction under the middle parity sign matrix. -/
theorem signed_frobenius_le (S : Matrix V V ℝ) (hS : S.IsSymm) (p : V → Bool) :
    frobeniusSq (S * Matrix.diagonal (paritySign ∘ p) * S) ≤
      frobeniusSq (S*S) := by
  have hSS : (S*S).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, hS.eq]
  rw [signed_frobenius_trace_identity S hS p]
  exact signed_trace_le_frobenius _ hSS p

/-- Exact scalar simplification of the twin-density margin. -/
theorem twin_margin_identity (d s : ℝ) :
    (1-d)*(1-2*s)^2-d-(4*s-1)^2 =
      4*s*(1-3*s)-d*((1-2*s)^2+1) := by ring

/-- The S10 region makes the scalar margin positive, quantitatively. This is
only the scalar implication; deriving row estimates from G remains separate. -/
theorem twin_margin_gt (d b : ℝ) (hd : 0 < d) (hs : (1:ℝ)/4 ≤ d+b)
    (hregion : b+2*d < (1:ℝ)/3) :
    7*d/4 < (1-d)*(1-2*(d+b))^2-d-(4*(d+b)-1)^2 := by
  let s := d+b
  have hs0 : (1:ℝ)/4 ≤ s := hs
  have hgap : 3*d < 1-3*s := by dsimp [s]; linarith
  have hsupper : s < (1:ℝ)/3 := by linarith
  have hsq : (1-2*s)^2 ≤ (1:ℝ)/4 := by
    have h₁ : 0 ≤ (1:ℝ)/2-(1-2*s) := by linarith
    have h₂ : 0 ≤ (1:ℝ)/2+(1-2*s) := by linarith
    nlinarith [mul_nonneg h₁ h₂]
  have hfirst : 3*d < 4*s*(1-3*s) := by
    have hh : 0 ≤ (4*s-1)*(1-3*s) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hsecond : d*((1-2*s)^2+1) ≤ 5*d/4 := by
    nlinarith [mul_nonneg (le_of_lt hd) (show 0 ≤ (1:ℝ)/4-(1-2*s)^2 by linarith)]
  change 7*d/4 < (1-d)*(1-2*s)^2-d-(4*s-1)^2
  rw [twin_margin_identity]
  linarith

end DLP.S10Frobenius
