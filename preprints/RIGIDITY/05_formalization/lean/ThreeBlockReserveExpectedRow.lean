import ThreeBlockReserveSchedule

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V S : Type*} [Fintype V]

/-- Averaging a signed row uses the single-position marginal of each
canonical draw. The output faces can use any indexing. -/
theorem reserve_average_scheduled_row (surviving : Finset S) (inc : S → ℝ)
    (term : S → ReserveReplacementTerm → List V → ℝ)
    (pool : List V → Finset V) (C : Fin 3 → Finset V)
    (missing : Fin 3 → Bool) (start : ℝ) (virtual : Fin 3 → Option V → ℝ)
    (hPool : ∀ h, 0 < (pool h).card)
    (hCanonical : ∀ i, missing i → ∀ h,
      h.length = (reserveCanonicalPosition i).val → pool h = C i)
    (hBoundary : ∀ p ∈ reserve_draw_paths 12,
      reserve_joint_weight (reserve_uniform_draw pool) [] p ≠ 0 →
      (∑ s ∈ surviving, (∑ j : ReserveReplacementTerm, term s j p) * inc s) =
        start - ∑ i : Fin 3, if missing i then virtual i p[(reserveCanonicalPosition i).val]? else 0) :
    (∑ s ∈ surviving, (∑ j : ReserveReplacementTerm,
      reservePathMean (reserve_uniform_draw pool) 12 (term s j)) * inc s) =
      start - ∑ i : Fin 3, if missing i then
        ∑ a ∈ C i, (1 / ((C i).card : ℝ)) * virtual i (some a) else 0 := by
  let draw := reserve_uniform_draw pool
  let column (s : S) (p : List V) := ∑ j : ReserveReplacementTerm, term s j p
  have hCol (s : S) : (∑ j : ReserveReplacementTerm, reservePathMean draw 12 (term s j)) =
      reservePathMean draw 12 (column s) := by
    simp only [reservePathMean, column, mul_sum]
    exact sum_comm
  change (∑ s ∈ surviving, (∑ j : ReserveReplacementTerm, reservePathMean draw 12 (term s j)) *
    inc s) = _
  simp only [hCol]
  calc
    _ = ∑ p ∈ reserve_draw_paths 12, reserve_joint_weight draw [] p *
        (∑ s ∈ surviving, column s p * inc s) := by
      simp only [reservePathMean, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ = ∑ p ∈ reserve_draw_paths 12, reserve_joint_weight draw [] p *
        (start - ∑ i : Fin 3, if missing i then virtual i p[(reserveCanonicalPosition i).val]? else 0) := by
      apply sum_congr rfl
      intro p hp
      by_cases hz : reserve_joint_weight draw [] p = 0
      · simp [hz]
      · rw [hBoundary p hp hz]
    _ = _ := by
      simp_rw [mul_sub, sum_sub_distrib]
      rw [← sum_mul, reserve_joint_weight_sum draw (reserve_uniform_draw_normalized pool hPool), one_mul]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : missing i
      · simp only [ite_eq_left hi]
        exact reserve_canonical_pool_mean pool hPool (C i) (virtual i) _ _
          (reserveCanonicalPosition i).isLt (hCanonical i hi)
      · simp [hi]

#print axioms reserve_average_scheduled_row

end

end DLP.PaperC
