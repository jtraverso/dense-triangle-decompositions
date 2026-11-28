module

public import R10GibbsKL
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace DLP.R10

/-- An upper quadratic estimate for the cost of a feasible repair. -/
theorem generalizedKL_le_sq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    generalizedKL x y ≤ (x-y)^2/y := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hy)) hx.le
  calc
    generalizedKL x y ≤ x*(x/y-1)-x+y := by
      unfold generalizedKL
      linarith only [h]
    _ = _ := by field_simp [hy.ne'] <;> ring

/-- The square-root distance is bounded by the one-sided divergence. -/
theorem sq_sqrt_sub_le_generalizedKL {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x-Real.sqrt y)^2 ≤ generalizedKL x y := by
  let q := Real.sqrt y/Real.sqrt x
  have hq : 0 < q := div_pos (Real.sqrt_pos.2 hy) (Real.sqrt_pos.2 hx)
  have hq2 : q^2 = y/x := by
    dsimp only [q]
    rw [div_pow,Real.sq_sqrt hy.le,Real.sq_sqrt hx.le]
  have hlog : Real.log (x/y) = -2*Real.log q := by
    have hlog' : Real.log (y/x) = 2*Real.log q := by
      rw [← hq2,Real.log_pow] <;> norm_num
    rw [Real.log_div hy.ne' hx.ne'] at hlog'
    rw [Real.log_div hx.ne' hy.ne']
    linarith only [hlog']
  have hprod : x*q = Real.sqrt x*Real.sqrt y := by
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    have hsq := Real.sq_sqrt hx.le
    dsimp only [q]
    field_simp [hs] <;> nlinarith only [hsq,congrArg (fun z => z*Real.sqrt y) hsq]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (show 0 ≤ 2*x by positivity)
  unfold generalizedKL
  rw [hlog]
  nlinarith only [h,hprod,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

/-- On a bounded positive range the divergence controls squared error with
an explicit constant. -/
theorem sq_sub_le_four_mul_generalizedKL {x y B : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxB : x ≤ B) (hyB : y ≤ B) :
    (x-y)^2 ≤ 4*B*generalizedKL x y := by
  have hB : 0 ≤ B := hx.le.trans hxB
  have hsum : (Real.sqrt x+Real.sqrt y)^2 ≤ 4*B := by
    have hcross := sq_nonneg (Real.sqrt x-Real.sqrt y)
    nlinarith only [hcross,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,hxB,hyB]
  calc
    _ = (Real.sqrt x-Real.sqrt y)^2*(Real.sqrt x+Real.sqrt y)^2 := by
      rw [← mul_pow,show (Real.sqrt x-Real.sqrt y)*(Real.sqrt x+Real.sqrt y) =
        (Real.sqrt x)^2-(Real.sqrt y)^2 by ring,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
    _ ≤ (Real.sqrt x-Real.sqrt y)^2*(4*B) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (4*B)*(Real.sqrt x-Real.sqrt y)^2 := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (sq_sqrt_sub_le_generalizedKL hx hy) (by positivity)

end DLP.R10

#print axioms DLP.R10.generalizedKL_le_sq_div
#print axioms DLP.R10.sq_sqrt_sub_le_generalizedKL
#print axioms DLP.R10.sq_sub_le_four_mul_generalizedKL
