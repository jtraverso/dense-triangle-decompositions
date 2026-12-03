import ThreeBlockScaleGaps
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DLP.PaperC

open Finset

/-- Each lower endpoint can depend on every parameter already fixed
at the upper endpoint. The gap search remains uniform over the host. -/
theorem reserve_choose_density_gaps {γ : ℝ} (hγ : 0 < γ)
    (tolerance : ℝ → ℝ) (hTol : ∀ x, 0 < x → 0 < tolerance x) :
    ∃ a : ℕ → ℝ, a 0 = γ ∧ StrictAnti a ∧
      (∀ i, 0 < a i) ∧ ∀ i, a (i+1) ≤ tolerance (a i) := by
  let a : ℕ → ℝ := fun i => Nat.rec γ (fun _ x => min (x/2) (tolerance x/2)) i
  have hp : ∀ i, 0 < a i := by
    intro i
    induction i with
    | zero => exact hγ
    | succ i ih =>
      change 0 < min (a i/2) (tolerance (a i)/2)
      exact lt_min (by linarith) (by linarith only [hTol _ ih])
  have hd : StrictAnti a := strictAnti_nat_of_succ_lt (fun i => by
    change min (a i/2) (tolerance (a i)/2) < a i
    exact (min_le_left _ _).trans_lt (by linarith [hp i]))
  refine ⟨a,rfl,hd,hp,fun i => ?_⟩
  change min (a i/2) (tolerance (a i)/2) ≤ tolerance (a i)
  exact (min_le_right _ _).trans (by linarith only [hTol _ (hp i)])

/-- A density gap yields one sparse/abundant split for the finite
list of label masses. The threshold stays strictly positive. -/
theorem reserve_classify_pair_rates {A : Type*} (labels : Finset A) (rate : A → ℝ)
    (a : ℕ → ℝ) (ha : StrictAnti a) :
    ∃ i < labels.card+1, ∀ l ∈ labels, rate l < a (i+1) ∨ a i ≤ rate l := by
  classical
  obtain ⟨i,hi,hNone⟩ := exists_empty_scale_gap (labels.image rate) a ha
  refine ⟨i,hi.trans_le (Nat.add_le_add_right card_image_le 1),?_⟩
  intro l hl
  by_cases h : rate l < a (i+1)
  · exact Or.inl h
  · exact Or.inr (le_of_not_gt (fun h' => hNone _ (mem_image_of_mem _ hl) ⟨le_of_not_gt h,h'⟩))

/-- Sparse labels lose at most their summed designated degrees at
a vertex. A fixed width contributes linearly in the number of labels. -/
theorem reserve_sparse_loss_from_density {L : Type*} (labels : Finset L) (mass degree : L → ℝ)
    {m N W δ : ℝ} (hm : 0 < m)
    (hSparse : ∀ l ∈ labels, mass l ≤ δ*m*N)
    (hDegree : ∀ l ∈ labels, degree l ≤ mass l/m + W) :
    ∑ l ∈ labels, degree l ≤ (labels.card : ℝ)*(δ*N + W) := by
  calc
    _ ≤ ∑ _l ∈ labels, (δ*N + W) := by
      apply sum_le_sum
      intro l hl
      have h := (div_le_iff₀ hm).2 (show mass l ≤ δ*N*m by simpa [mul_assoc,mul_comm,mul_left_comm] using hSparse l hl)
      linarith only [h,hDegree l hl]
    _ = _ := by simp

#print axioms reserve_choose_density_gaps
#print axioms reserve_classify_pair_rates
#print axioms reserve_sparse_loss_from_density

end DLP.PaperC
