import ThreeBlockReserveColumnBounds

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-- The finite expectation of one signed contribution to a replacement
entry. Outcomes at which the term is absent have value zero. -/
def reservePathMean (draw : List V → V → ℝ) (k : ℕ) (value : List V → ℝ) : ℝ :=
  ∑ path ∈ reserve_draw_paths k, reserve_joint_weight draw [] path * value path

omit [Fintype V] in
theorem reserve_joint_weight_nonneg (draw : List V → V → ℝ)
    (h : ∀ p x, 0 ≤ draw p x) (history path : List V) :
    0 ≤ reserve_joint_weight draw history path := by
  induction path generalizing history with
  | nil => simp [reserve_joint_weight]
  | cons x rest ih =>
    exact mul_nonneg (h history x) (ih (x :: history))

/-- A signed term of absolute value at most one is bounded in expectation
by the mass of any event containing its support. -/
theorem reserve_path_mean_le_prescribed_mass
    (draw : List V → V → ℝ) (term : List V → ℝ) (spec : List (Option V))
    (hDraw : ∀ p x, 0 ≤ draw p x)
    (hTerm : ∀ path ∈ reserve_draw_paths spec.length, |term path| ≤ 1)
    (hSupport : ∀ path ∈ reserve_draw_paths spec.length,
      term path ≠ 0 → reserve_path_agrees spec path) :
    |reservePathMean draw spec.length term| ≤ reserve_prescribed_mass draw spec [] := by
  unfold reservePathMean
  rw [reserve_prescribed_mass_eq_path_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro path hp
  have hpos := reserve_joint_weight_nonneg draw hDraw [] path
  by_cases h : term path = 0
  · rw [h, mul_zero, abs_zero]
    split_ifs <;> first | exact hpos | exact le_rfl
  · rw [ite_eq_left (hSupport path hp h), abs_mul, abs_of_nonneg hpos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hTerm path hp) hpos

/-- Uniform conditional pools and termwise inheritance give one bound for
every absolute column sum of the averaged matrix. Different rows may
have different draw laws and path lengths. -/
theorem reserve_path_matrix_column_bound {J S : Type*}
    (full : Finset (Fin 3 → V)) (terms : Finset J)
    (pool : (Fin 3 → V) → List V → Finset V) (k : (Fin 3 → V) → ℕ)
    (term : S → J → (Fin 3 → V) → List V → ℝ)
    (pins : S → J → Finset (Fin 3)) (fixed : S → J → Fin 3 → V)
    (spec : S → J → (Fin 3 → V) → List (Option V)) {c : ℝ} {m : ℕ}
    (hn : 0 < Fintype.card V) (hm : 0 < m) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hScale : c * Fintype.card V ≤ (m : ℝ))
    (hPool : ∀ t ∈ full, ∀ h, m ≤ (pool t h).card)
    (hLength : ∀ s j t, (spec s j t).length = k t)
    (hCount : ∀ s j t, reserve_prescribed_count (spec s j t) = 3 - (pins s j).card)
    (hTerm : ∀ s j t path, |term s j t path| ≤ 1)
    (hInherited : ∀ s j t path, term s j t path ≠ 0 →
      ∀ i ∈ pins s j, t i = fixed s j i)
    (hSupport : ∀ s j t path, term s j t path ≠ 0 → reserve_path_agrees (spec s j t) path)
    (s : S) :
    (∑ t ∈ full, |∑ j ∈ terms,
      reservePathMean (reserve_uniform_draw (pool t)) (k t) (term s j t)|) ≤
      (terms.card : ℝ) * (1 / c)^3 := by
  have hnR : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let entry (j : J) (t : Fin 3 → V) :=
    reservePathMean (reserve_uniform_draw (pool t)) (k t) (term s j t)
  apply reserve_column_bound_from_inheritance full terms entry (pins s) (fixed s)
    (B := (1 / c)^3) hn (pow_nonneg (one_div_nonneg.mpr hc.le) _)
  · intro j _ t _ hne i hi
    by_contra h
    apply hne
    unfold entry reservePathMean
    apply sum_eq_zero
    intro path _
    have hz : term s j t path = 0 := by
      by_contra hn
      exact h (hInherited s j t path hn i hi)
    rw [hz, mul_zero]
  · intro j _ t ht
    have hpos (h : List V) : 0 < ((pool t h).card : ℝ) := by
      exact_mod_cast hm.trans_le (hPool t ht h)
    have hDraw (h : List V) (a : V) : 0 ≤ reserve_uniform_draw (pool t) h a := by
      unfold reserve_uniform_draw
      split
      · exact one_div_nonneg.mpr (hpos h).le
      · exact le_rfl
    calc
      |entry j t| ≤ reserve_prescribed_mass (reserve_uniform_draw (pool t)) (spec s j t) [] := by
        simpa only [entry, hLength] using reserve_path_mean_le_prescribed_mass
          (reserve_uniform_draw (pool t)) (term s j t) (spec s j t) hDraw
          (fun path _ => hTerm s j t path) (fun path _ => hSupport s j t path)
      _ ≤ (1 / (m : ℝ)) ^ (3 - (pins s j).card) := by
        simpa only [hCount] using
          reserve_uniform_prescribed_mass_bound (pool t) hm (hPool t ht) (spec s j t) []
      _ ≤ (1 / c)^3 / (Fintype.card V : ℝ) ^ (3 - (pins s j).card) :=
        reserve_reciprocal_scale_bound hc hc₁ hnR hScale (Nat.sub_le _ _)

/-- The averaging of a row needs only the edgewise canonical mean. Thus
row-specific path laws are sufficient when they give the same canonical
marginal for every input containing a given missing edge. -/
theorem reserve_path_matrix_boundary {S E : Type*}
    (surviving : Finset S) (missing : Finset E)
    (draw : List V → V → ℝ) (k : ℕ)
    (column : List V → S → ℝ) (virtual : List V → E → E → ℝ)
    (survivingInc : S → E → ℝ) (fullInc : E → ℝ) (canonical : E → E → ℝ)
    (hNorm : ∀ history, ∑ a : V, draw history a = 1)
    (hBoundary : ∀ path ∈ reserve_draw_paths k, reserve_joint_weight draw [] path ≠ 0 →
      ∀ e, (∑ s ∈ surviving, column path s * survivingInc s e) =
        fullInc e - ∑ i ∈ missing, fullInc i * virtual path i e)
    (hCanonical : ∀ i ∈ missing, fullInc i ≠ 0 → ∀ e,
      reservePathMean draw k (fun path => virtual path i e) = canonical i e)
    (e : E) :
    (∑ s ∈ surviving, reservePathMean draw k (fun path => column path s) * survivingInc s e) =
      fullInc e - ∑ i ∈ missing, fullInc i * canonical i e := by
  let outcomes : Finset (List V) := reserve_draw_paths k
  let mass := reserve_joint_weight draw []
  calc
    _ = ∑ path ∈ outcomes, mass path * (∑ s ∈ surviving, column path s * survivingInc s e) := by
      simp_rw [reservePathMean, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact sum_comm
    _ = ∑ path ∈ outcomes, mass path *
        (fullInc e - ∑ i ∈ missing, fullInc i * virtual path i e) := by
      apply sum_congr rfl
      intro path hp
      by_cases h : mass path = 0
      · simp [h]
      · rw [hBoundary path hp h e]
    _ = _ := by
      simp_rw [mul_sub, sum_sub_distrib]
      rw [← sum_mul, reserve_joint_weight_sum draw hNorm, one_mul]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      by_cases h : fullInc i = 0
      · simp [h]
      · simp_rw [mul_left_comm (mass _) (fullInc i), ← mul_sum]
        rw [← hCanonical i hi h e]
        rfl

#print axioms reserve_path_mean_le_prescribed_mass
#print axioms reserve_path_matrix_column_bound
#print axioms reserve_path_matrix_boundary

end

end DLP.PaperC
