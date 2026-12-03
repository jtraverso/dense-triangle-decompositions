import ThreeBlockPlacementPreparationMargins
import ThreeBlockReserveDensityGaps

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Each density interval uses the sampling tolerance at its upper
endpoint. A single minimum cell order works for the entire finite
list of cuts. -/
theorem placement_choose_label_cut_schedule (q r : ℕ) (hq : 0 < q)
    {K γMax : ℝ} (hMax : 0 < γMax) (δ : ℝ → ℝ)
    (hδ : ∀ x, 0 < x → x ≤ γMax → 0 < δ x) :
    ∃ (a : ℕ → ℝ) (α : ℕ → ℝ) (m₀ : ℝ),
      StrictAnti a ∧ (∀ i, 0 < a i ∧ a i ≤ γMax) ∧ 0 < m₀ ∧
      ∀ i < r, 0 < α i ∧ α i ≤ 1/2 ∧
        ∀ m ≥ m₀,
          K ≤ δ (a i)*m ∧
          α i+q*a (i+1)+q*K/m ≤ δ (a i) ∧
          2*α i+(2*(q : ℝ)+2)*a (i+1)+2*q/(16*(q : ℝ)+1)+
            (K*(2+4*q)+(2*(q : ℝ)+2)*(2*K+K^2)+2+2*K)/m < 1 := by
  have hEach (x : {x : ℝ // 0 < x}) :=
    placement_group_preparation_margins q hq (K := K)
      (hδ (min (x.1 : ℝ) γMax) (lt_min x.2 hMax) (min_le_right _ _))
  choose α ℓ minimum hα hHalf hℓ hMinimum hSafe using hEach
  let tolerance (x : ℝ) := if hx : 0 < x then ℓ ⟨x,hx⟩ else 1
  obtain ⟨a,ha,haStrict,haPos,haTol⟩ := reserve_choose_density_gaps hMax tolerance
    (fun x hx => by simpa only [tolerance,dite_eq_left hx] using hℓ ⟨x,hx⟩)
  have haMax (i : ℕ) : a i ≤ γMax := (haStrict.antitone (Nat.zero_le i)).trans_eq ha
  let pos (i : ℕ) : {x : ℝ // 0 < x} := ⟨a i,haPos i⟩
  let bound (i : ℕ) := max (minimum (pos i)) (K/δ (a i))
  let m₀ := 1 + ∑ i ∈ range r, bound i
  have hBound (i : ℕ) : 0 ≤ bound i := (hMinimum (pos i)).le.trans (le_max_left _ _)
  have hm₀ : 0 < m₀ := by
    dsimp only [m₀]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun i _ => hBound i))
  refine ⟨a,fun i => α (pos i),m₀,haStrict,fun i => ⟨haPos i,haMax i⟩,hm₀,?_⟩
  intro i hi
  refine ⟨hα (pos i),hHalf (pos i),?_⟩
  intro m hm
  have hBound' : bound i ≤ m := by
    have hsum : bound i ≤ ∑ j ∈ range r, bound j :=
      single_le_sum (fun j _ => hBound j) (mem_range.mpr hi)
    exact hsum.trans ((le_add_of_nonneg_left zero_le_one : _ ≤ m₀).trans hm)
  have hK : K ≤ δ (a i)*m := by
    rw [mul_comm]
    exact (div_le_iff₀ (hδ _ (haPos i) (haMax i))).mp ((le_max_right _ _).trans hBound')
  have hℓ' : a (i+1) ≤ ℓ (pos i) := by
    simpa only [tolerance,dite_eq_left (haPos i),pos] using haTol i
  refine ⟨hK,?_⟩
  simpa only [pos,min_eq_left (haMax i)] using
    hSafe (pos i) m ((le_max_left _ _).trans hBound') (a (i+1)) hℓ'

#print axioms placement_choose_label_cut_schedule

end

end DLP.PaperC
