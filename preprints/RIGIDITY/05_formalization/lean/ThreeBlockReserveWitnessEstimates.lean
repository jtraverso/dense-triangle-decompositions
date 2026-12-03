import ThreeBlockReserveRateEstimates

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Removing candidates that miss any queried edge loses at most the
sum of the individual forbidden degrees. -/
theorem reserve_live_pool_bound {V J : Type*} (pool : Finset V) (roots : Finset J)
    (live : J → V → Prop) (D : ℕ)
    (hDegree : ∀ j ∈ roots, (pool.filter (fun v => ¬ live j v)).card ≤ D) :
    pool.card - (pool.filter (fun v => ∀ j ∈ roots, live j v)).card ≤ roots.card * D := by
  have hEq : pool.filter (fun v => ¬ ∀ j ∈ roots, live j v) =
      roots.biUnion (fun j => pool.filter (fun v => ¬ live j v)) := by
    ext v
    simp only [mem_filter,mem_biUnion]
    push Not
    constructor
    · rintro ⟨hv,j,hj,hBad⟩
      exact ⟨j,hj,hv,hBad⟩
    · rintro ⟨j,hj,hv,hBad⟩
      exact ⟨hv,j,hj,hBad⟩
  have hFilter : pool \ pool.filter (fun v => ∀ j ∈ roots, live j v) =
      pool.filter (fun v => ¬ ∀ j ∈ roots, live j v) := by
    ext v
    simp only [mem_sdiff,mem_filter]
    tauto
  rw [← card_sdiff_of_subset (filter_subset _ _),hFilter,hEq]
  calc
    _ ≤ ∑ j ∈ roots, (pool.filter (fun v => ¬ live j v)).card := card_biUnion_le
    _ ≤ ∑ _j ∈ roots, D := sum_le_sum hDegree
    _ = _ := by simp [Nat.mul_comm]

/-- Any prescribed pattern of at most k abundant labels has probability
at least gamma ^ k at every live column. A count within the specified
window therefore retains this supply minus the window. -/
theorem reserve_witness_floor {V J : Type*} (live : Finset V) (roots : Finset J)
    (k : ℕ) (rate : V → J → ℝ) (count : ℕ) {γ width : ℝ}
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hk : roots.card ≤ k)
    (hRate : ∀ v ∈ live, ∀ j ∈ roots, γ ≤ rate v j)
    (hCount : |(count : ℝ) - ∑ v ∈ live, ∏ j ∈ roots, rate v j| ≤ width) :
    (live.card : ℝ) * γ^k - width ≤ count := by
  have hPoint (v : V) (hv : v ∈ live) : γ^k ≤ ∏ j ∈ roots, rate v j := calc
    _ ≤ γ^roots.card := pow_le_pow_of_le_one hγ.1 hγ.2 hk
    _ = ∏ _j ∈ roots, γ := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => hγ.1) (fun j hj => hRate v hv j hj)
  have hMean : (live.card : ℝ) * γ^k ≤ ∑ v ∈ live, ∏ j ∈ roots, rate v j := by
    simpa using sum_le_sum hPoint
  linarith only [hMean,(abs_le.mp hCount).1]

#print axioms reserve_live_pool_bound
#print axioms reserve_witness_floor

end DLP.PaperC
