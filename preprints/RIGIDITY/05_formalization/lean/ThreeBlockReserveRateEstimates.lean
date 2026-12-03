import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Normalizing by the surviving edges shifts the rate by at most
the relative number of deleted edges. -/
theorem reserve_normalized_rate_error {total live p δ : ℝ}
    (hLive : 0 < live) (hBound : live ≤ total) (hp : 0 ≤ p ∧ p ≤ live)
    (hHoles : total - live ≤ δ * total) :
    |p / live - p / total| ≤ δ ∧ 0 ≤ p / live ∧ p / live ≤ 1 := by
  have ht := hLive.trans_le hBound
  have hRate : 0 ≤ p / live ∧ p / live ≤ 1 :=
    ⟨div_nonneg hp.1 hLive.le,(div_le_one hLive).2 hp.2⟩
  have hGap : 0 ≤ (total - live) / total := by positivity
  have hFactor : p / live - p / total = (p / live) * ((total-live)/total) := by
    field_simp
  refine ⟨?_,hRate.1,hRate.2⟩
  rw [hFactor, abs_of_nonneg (mul_nonneg hRate.1 hGap)]
  calc
    _ ≤ 1 * ((total-live)/total) := mul_le_mul_of_nonneg_right hRate.2 hGap
    _ ≤ δ := by rw [one_mul]; exact (div_le_iff₀ ht).2 hHoles

/-- For a row or a column, compare the seed mean with its prescribed
degree. One term comes from normalization and the other from holes. -/
theorem reserve_seed_degree_mean {ν μ N m W d δ : ℝ}
    (hm : 0 ≤ m ∧ m ≤ N) (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (hδ : 0 ≤ δ) (hGap : N-m ≤ δ*N)
    (hRate : |ν-μ| ≤ δ) (hTarget : |d-μ*N| ≤ W) :
    |ν*m-d| ≤ 2*δ*N+W := by
  calc
    _ = |(ν-μ)*m + μ*(m-N) + (μ*N-d)| := by congr 1; ring
    _ ≤ |(ν-μ)*m| + |μ*(m-N)| + |μ*N-d| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ δ*N + δ*N + W := by
      rw [abs_mul,abs_mul, abs_of_nonneg hm.1,abs_of_nonneg hμ.1,abs_of_nonpos (sub_nonpos.mpr hm.2),
        abs_sub_comm (μ*N) d]
      have ha : |ν-μ| * m ≤ δ*N := mul_le_mul hRate hm.2 hm.1 hδ
      have hb : μ * -(m-N) ≤ δ*N := by
        have he : 0 ≤ -(m-N) := by linarith only [hm.2]
        nlinarith [mul_le_mul_of_nonneg_right hμ.2 he]
      exact add_le_add (add_le_add ha hb) hTarget
    _ = _ := by ring

/-- Compare the probability of a joint pattern before and after
normalization of its coordinate rates. Each changed rate contributes
at most its own absolute error. -/
theorem reserve_product_rate_error {J : Type*}
    (S : Finset J) (a b : J → ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j ∈ S, 0 ≤ b j ∧ b j ≤ 1) :
    |(∏ j ∈ S, a j) - ∏ j ∈ S, b j| ≤ ∑ j ∈ S, |a j-b j| := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hai := ha i (mem_insert_self _ _)
    have hbi := hb i (mem_insert_self _ _)
    have haS (j : J) (hj : j ∈ S) := ha j (mem_insert_of_mem hj)
    have hbS (j : J) (hj : j ∈ S) := hb j (mem_insert_of_mem hj)
    let u := ∏ j ∈ S, a j
    let v := ∏ j ∈ S, b j
    have hu : 0 ≤ u ∧ u ≤ 1 := ⟨prod_nonneg (fun j hj => (haS j hj).1),
      prod_le_one₀ (fun j hj => (haS j hj).1) (fun j hj => (haS j hj).2)⟩
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    change |a i*u - b i*v| ≤ _
    calc
      _ = |(a i-b i)*u + b i*(u-v)| := by congr 1; ring
      _ ≤ |(a i-b i)*u| + |b i*(u-v)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg hu.1,abs_of_nonneg hbi.1]
        have h₁ : |a i-b i| * u ≤ |a i-b i| := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 (abs_nonneg (a i-b i))
        have h₂ : b i * |u-v| ≤ |u-v| := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hbi.2 (abs_nonneg (u-v))
        exact add_le_add h₁ (h₂.trans (ih haS hbS))

/-- A deleted candidate contributes at most one to the expectation
error, and normalization on each live star changes the product by at
most the sum of its marginal errors. -/
theorem reserve_live_star_mean {V J : Type*}
    (pool live : Finset V) (roots : Finset J) (actual : V → J → ℝ) (base : J → ℝ)
    {δ : ℝ} (hLive : live ⊆ pool) (hδ : 0 ≤ δ)
    (ha : ∀ v ∈ live, ∀ j ∈ roots, 0 ≤ actual v j ∧ actual v j ≤ 1)
    (hb : ∀ j ∈ roots, 0 ≤ base j ∧ base j ≤ 1)
    (hRate : ∀ v ∈ live, ∀ j ∈ roots, |actual v j - base j| ≤ δ) :
    |(∑ v ∈ live, ∏ j ∈ roots, actual v j) - (pool.card : ℝ) * ∏ j ∈ roots, base j| ≤
      (pool.card : ℝ) * roots.card * δ + (pool.card : ℝ) - live.card := by
  let p := ∏ j ∈ roots, base j
  have hp : 0 ≤ p ∧ p ≤ 1 :=
    ⟨prod_nonneg (fun j hj => (hb j hj).1),prod_le_one₀ (fun j hj => (hb j hj).1) (fun j hj => (hb j hj).2)⟩
  have hSize : (live.card : ℝ) ≤ pool.card := by exact_mod_cast card_le_card hLive
  have hDifference :
      (∑ v ∈ live, ∏ j ∈ roots, actual v j) - (pool.card : ℝ) * p =
      (∑ v ∈ live, ((∏ j ∈ roots, actual v j) - p)) + ((live.card : ℝ) - pool.card) * p := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  change |(∑ v ∈ live, ∏ j ∈ roots, actual v j) - (pool.card : ℝ) * p| ≤ _
  rw [hDifference]
  have hLocal (v : V) (hv : v ∈ live) :
      |(∏ j ∈ roots, actual v j) - p| ≤ (roots.card : ℝ) * δ := calc
    _ ≤ ∑ j ∈ roots, |actual v j - base j| := reserve_product_rate_error roots _ _ (ha v hv) hb
    _ ≤ _ := by simpa using sum_le_sum (hRate v hv)
  have hSum :
      |∑ v ∈ live, ((∏ j ∈ roots, actual v j) - p)| ≤ (pool.card : ℝ) * (roots.card * δ) := calc
    _ ≤ ∑ v ∈ live, |(∏ j ∈ roots, actual v j) - p| := abs_sum_le_sum_abs _ _
    _ ≤ (live.card : ℝ) * (roots.card * δ) := by simpa using sum_le_sum hLocal
    _ ≤ _ := mul_le_mul_of_nonneg_right hSize (by positivity)
  have hMissing : |((live.card : ℝ) - pool.card) * p| ≤ (pool.card : ℝ) - live.card := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hSize),abs_of_nonneg hp.1]
    simpa using mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr hSize)
  exact (abs_add_le _ _).trans (by linarith only [hSum,hMissing])
 #print axioms reserve_live_star_mean
#print axioms reserve_normalized_rate_error
#print axioms reserve_seed_degree_mean
#print axioms reserve_product_rate_error

end DLP.PaperC
