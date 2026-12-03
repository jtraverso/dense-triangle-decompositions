import ThreeBlockReserveWitnessEstimates
import Mathlib.Tactic.NormNum

namespace DLP.PaperC

open Finset

/-- The initial concentration window and degree of unavailability
give a sufficient supply of witness columns for the integer repair. -/
theorem reserve_sample_witnesses_at_scale {J V : Type*}
    (pool live : Finset V) (roots : Finset J) (k n M count : ℕ)
    (rate : V → J → ℝ) {ε η γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1) (hε : 0 ≤ ε) (hM : 0 < M)
    (hRoots : roots.card ≤ k)
    (hPool : η*n ≤ (pool.card : ℝ))
    (hHoles : (pool.card : ℝ) - live.card ≤ (roots.card : ℝ)*ε*(pool.card : ℝ))
    (hSmall : (k : ℝ)*ε ≤ 1/2) (hLarge : 16 ≤ γ^k*η*M)
    (hWidth : ε*(M : ℝ) ≤ 1)
    (hRate : ∀ v ∈ live, ∀ j ∈ roots, γ ≤ rate v j)
    (hCount : |(count : ℝ) - ∑ v ∈ live, ∏ j ∈ roots, rate v j| ≤ ε*n) :
    4*(n/M) ≤ count := by
  have hFloor := reserve_witness_floor live roots k rate count ⟨hγ.1.le,hγ.2⟩ hRoots hRate hCount
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hRoots' : (roots.card : ℝ) ≤ k := by exact_mod_cast hRoots
  have hLive : η*n/2 ≤ (live.card : ℝ) := by
    have h₁ := (mul_le_mul_of_nonneg_right hRoots' hε).trans hSmall
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg pool.card)
    linarith only [hHoles,hPool,h₂]
  have hRateLive := mul_le_mul_of_nonneg_right hLive (pow_nonneg hγ.1.le k)
  have hConcentration : γ^k*η*n/2 - ε*n ≤ count := by linarith only [hRateLive,hFloor]
  have hBig := mul_le_mul_of_nonneg_right hLarge hn
  have hE := mul_le_mul_of_nonneg_right hWidth hn
  have hW := mul_le_mul_of_nonneg_right hConcentration hM'.le
  have hDiv : (↑(n/M : ℕ) : ℝ)*M ≤ n := by exact_mod_cast Nat.div_mul_le_self n M
  have hFinal : 4*(↑(n/M : ℕ) : ℝ) ≤ count := by
    apply le_of_mul_le_mul_right _ hM'
    nlinarith only [hBig,hE,hW,hDiv,hn]
  exact_mod_cast hFinal

/-- The count for a star after deleting unavailable candidates differs
from its complete-pair prediction by the sampling window and two
terms linear in the number of roots. -/
theorem reserve_sample_star_error_at_scale {J V : Type*}
    (pool live : Finset V) (roots : Finset J) (n count : ℕ)
    (rate : V → J → ℝ) (base : J → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hLive : live ⊆ pool) (hPool : pool.card ≤ n) (hRoots : roots.card ≤ 8)
    (ha : ∀ v ∈ live, ∀ j ∈ roots, 0 ≤ rate v j ∧ rate v j ≤ 1)
    (hb : ∀ j ∈ roots, 0 ≤ base j ∧ base j ≤ 1)
    (hRate : ∀ v ∈ live, ∀ j ∈ roots, |rate v j - base j| ≤ ε)
    (hHoles : (pool.card : ℝ) - live.card ≤ (roots.card : ℝ)*ε*(pool.card : ℝ))
    (hCount : |(count : ℝ) - ∑ v ∈ live, ∏ j ∈ roots, rate v j| ≤ ε*n) :
    |(count : ℝ) - (pool.card : ℝ)*∏ j ∈ roots, base j| ≤ 17*ε*n := by
  have hMean := reserve_live_star_mean pool live roots rate base hLive hε ha hb hRate
  have hPool' : (pool.card : ℝ) ≤ n := by exact_mod_cast hPool
  have hRoots' : (roots.card : ℝ) ≤ 8 := by exact_mod_cast hRoots
  have hSize := mul_le_mul hRoots' hPool' (Nat.cast_nonneg pool.card) (by norm_num)
  have hBound := mul_le_mul_of_nonneg_right hSize hε
  let a : ℝ := ∑ v ∈ live, ∏ j ∈ roots, rate v j
  let b : ℝ := (pool.card : ℝ)*∏ j ∈ roots, base j
  change |(count : ℝ)-b| ≤ _
  have he : (count : ℝ)-b = ((count : ℝ)-a)+(a-b) := by linarith
  rw [he]
  refine (abs_add_le _ _).trans ?_
  change |(count : ℝ) - ∑ v ∈ live, ∏ j ∈ roots, rate v j| +
    |(∑ v ∈ live, ∏ j ∈ roots, rate v j) - (pool.card : ℝ)*∏ j ∈ roots, base j| ≤ _
  nlinarith only [hMean,hCount,hHoles,hBound]

/-- A singleton star turns the sampling window and the prescribed
degree width into the raw error budget at the ambient scale. -/
theorem reserve_sample_degree_error_at_scale {ν μ N m d n ε : ℝ} (count : ℕ)
    (hNN : N ≤ n) (hm : 0 ≤ m ∧ m ≤ N) (hμ : 0 ≤ μ ∧ μ ≤ 1) (hε : 0 ≤ ε)
    (hGap : N-m ≤ ε*N) (hRate : |ν-μ| ≤ ε) (hTarget : |d-μ*N| ≤ ε*n)
    (hCount : |(count : ℝ)-ν*m| ≤ ε*n) :
    |(count : ℝ)-d| ≤ 4*ε*n := by
  have hMean := reserve_seed_degree_mean hm hμ hε hGap hRate hTarget
  have hOrdered := mul_le_mul_of_nonneg_left hNN hε
  rw [show (count : ℝ)-d = ((count : ℝ)-ν*m) + (ν*m-d) by linarith]
  exact (abs_add_le _ _).trans (by linarith only [hMean,hCount,hOrdered])

/-- Comparable cell sizes and abundance provide the prescribed
minimum degree for the column correction. -/
theorem reserve_prescribed_degree_lower_at_scale (n M : ℕ) (d : ℤ) {η γ ε N μ : ℝ}
    (hM : 0 < M) (hγ : 0 ≤ γ) (hMean : γ ≤ μ)
    (hN : 0 ≤ N) (hComparable : η*n ≤ N)
    (hLarge : 2 ≤ γ*η*(M : ℝ)) (hSmall : ε*(M : ℝ) ≤ 1)
    (hTarget : |(d : ℝ)-μ*N| ≤ ε*n) :
    (↑(n/M : ℕ) : ℤ) ≤ d := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right hMean hN
  have h₂ := mul_le_mul_of_nonneg_left hComparable hγ
  have hd : γ*η*n - ε*n ≤ (d : ℝ) := by linarith only [h₁,h₂,(abs_le.mp hTarget).1]
  have hBig := mul_le_mul_of_nonneg_right hLarge hn
  have hE := mul_le_mul_of_nonneg_right hSmall hn
  have hW := mul_le_mul_of_nonneg_right hd hM'.le
  have hDiv : (↑(n/M : ℕ) : ℝ)*M ≤ n := by exact_mod_cast Nat.div_mul_le_self n M
  have hFinal : (↑(n/M : ℕ) : ℝ) ≤ (d : ℝ) := by
    apply le_of_mul_le_mul_right _ hM'
    nlinarith only [hBig,hE,hW,hDiv]
  have hInt : ((↑(n/M : ℕ) : ℤ) : ℝ) ≤ (d : ℝ) := by
    simpa only [Int.cast_natCast] using hFinal
  exact Int.cast_le.mp hInt

#print axioms reserve_sample_degree_error_at_scale
#print axioms reserve_prescribed_degree_lower_at_scale

#print axioms reserve_sample_witnesses_at_scale
#print axioms reserve_sample_star_error_at_scale

end DLP.PaperC
