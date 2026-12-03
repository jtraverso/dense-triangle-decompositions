import ThreeBlockPlacementColumnPatterns

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {R L : Type*} [Fintype R]

/-- The single-row marginal of a uniformly permuted column counts the
specified label with its exact multiplicity. -/
theorem reserve_column_single_pattern_count (label request : R → L) (x : R) :
    (reserveColumnPatterns label {x} request).card * Fintype.card R =
      Fintype.card (Equiv.Perm R) * (univ.filter (fun r => label r = request x)).card := by
  have h := reserve_column_pattern_step label request ∅ x (notMem_empty _)
  dsimp only at h
  rw [show reserveColumnPatterns label ∅ request = univ by simp [reserveColumnPatterns]] at h
  simpa only [sdiff_empty,reserve_column_permuted_count,sum_const,Nat.nsmul_eq_mul,card_univ,
    card_empty,Nat.sub_zero,insert_empty_eq] using h.symm

/-- A joint label pattern in one shuffled column has at least the
product of the lower probabilities obtained by excluding the previous
queried rows. Repeated labels among different rows are permitted. -/
theorem reserve_column_pattern_count_lower (label request : R → L) (S : Finset R) (k lower : ℕ)
    (hSize : S.card ≤ k)
    (hCount : ∀ x ∈ S, lower ≤ (univ.filter (fun r => label r = request x)).card) :
    Fintype.card (Equiv.Perm R) * (lower-k)^S.card ≤
      (reserveColumnPatterns label S request).card * (Fintype.card R)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [reserveColumnPatterns]
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at hSize ⊢
    have hS := ih (Nat.le_of_succ_le hSize) (fun y hy => hCount y (mem_insert_of_mem hy))
    have hX := hCount x (mem_insert_self _ _)
    have hLow : lower-k ≤ (univ.filter (fun r => label r = request x)).card-S.card := by omega
    have hStep :
        (reserveColumnPatterns label S request).card * (lower-k) ≤
          (reserveColumnPatterns label (insert x S) request).card * Fintype.card R :=
      (Nat.mul_le_mul_left _ hLow).trans ((reserve_column_pattern_step_lower label request S x hx).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    calc
      _ = (Fintype.card (Equiv.Perm R) * (lower-k)^S.card)*(lower-k) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ ((reserveColumnPatterns label S request).card * (Fintype.card R)^S.card)*(lower-k) :=
        Nat.mul_le_mul_right _ hS
      _ = ((reserveColumnPatterns label S request).card * (lower-k))*(Fintype.card R)^S.card := by
        ac_rfl
      _ ≤ ((reserveColumnPatterns label (insert x S) request).card * Fintype.card R)*(Fintype.card R)^S.card :=
        Nat.mul_le_mul_right _ hStep
      _ = _ := by rw [pow_succ]; ac_rfl

#print axioms reserve_column_single_pattern_count
#print axioms reserve_column_pattern_count_lower

end

end DLP.PaperC
