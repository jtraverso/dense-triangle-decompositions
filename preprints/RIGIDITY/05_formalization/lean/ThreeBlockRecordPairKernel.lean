import ThreeBlockRecordBalanceStep
import Mathlib.Algebra.Module.LinearMap.Basic

namespace DLP.PaperC

open Finset
open scoped Classical

variable {C L R P : Type*} [Fintype C] [Fintype L]

/-- The exchange-count matrix records the gains of swapping two root
rows. Availability splits each coordinate into two copies of the same
column. The other block of the matrix duplicates each degree record
across its prescribed neighbor cells. -/
def recordPairBalanceKernel (score : P → C → L → ℤ)
    (duplicate : (R → ℤ) →ₗ[ℤ] (P → ℤ)) :
    Submodule ℤ (((C × L × L) × Bool ⊕ R) → ℤ) where
  carrier := {d | ∀ p,
    (∑ k : C × L × L, (d (Sum.inl (k,false)) + d (Sum.inl (k,true))) *
      (score p k.1 k.2.1 - score p k.1 k.2.2)) = duplicate (d ∘ Sum.inr) p}
  zero_mem' := by
    change ∀ p, (∑ k : C × L × L, ((0 : ℤ) + 0) *
      (score p k.1 k.2.1 - score p k.1 k.2.2)) = duplicate 0 p
    simp
  add_mem' := by
    intro a b ha hb
    have ha' (p : P) := ha p
    have hb' (p : P) := hb p
    intro p
    change (∑ k : C × L × L,
      ((a (Sum.inl (k,false)) + b (Sum.inl (k,false))) +
        (a (Sum.inl (k,true)) + b (Sum.inl (k,true)))) *
        (score p k.1 k.2.1 - score p k.1 k.2.2)) =
      duplicate ((a ∘ Sum.inr) + (b ∘ Sum.inr)) p
    rw [map_add, Pi.add_apply, ← ha' p, ← hb' p, ← sum_add_distrib]
    apply sum_congr rfl
    intro _ _
    ring
  smul_mem' := by
    intro z a ha p
    change (∑ k : C × L × L,
      (z * a (Sum.inl (k,false)) + z * a (Sum.inl (k,true))) *
        (score p k.1 k.2.1 - score p k.1 k.2.2)) =
      duplicate (z • (a ∘ Sum.inr)) p
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ← ha p, mul_sum]
    apply sum_congr rfl
    intro _ _
    ring

theorem record_pair_balance_kernel_gain
    (score : P → C → L → ℤ) (duplicate : (R → ℤ) →ₗ[ℤ] (P → ℤ))
    (d : ((C × L × L) × Bool ⊕ R) → ℤ) (hd : d ∈ recordPairBalanceKernel score duplicate)
    (hFixed : ∀ k : C × L × L, d (Sum.inl (k,true)) = 0) (p : P) :
    (∑ k : C × L × L, d (Sum.inl (k,false)) *
      (score p k.1 k.2.1 - score p k.1 k.2.2)) = duplicate (d ∘ Sum.inr) p := by
  simpa only [hFixed,add_zero] using hd p

theorem record_swap_count_partition {V Kind : Type*} (neighbors frozen : Finset V)
    (kind : V → Kind) (k : Kind) :
    recordSwapCount neighbors frozen kind k false + recordSwapCount neighbors frozen kind k true =
      (neighbors.filter (fun u => kind u = k)).card := by
  let avail := (neighbors \ frozen).filter (fun u => kind u = k)
  let fixed := (neighbors ∩ frozen).filter (fun u => kind u = k)
  have hDisj : Disjoint avail fixed := by
    apply disjoint_left.mpr
    intro u hu hv
    exact (mem_sdiff.mp (mem_filter.mp hu).1).2 (mem_inter.mp (mem_filter.mp hv).1).2
  have hAll : avail ∪ fixed = neighbors.filter (fun u => kind u = k) := by
    ext u
    by_cases hu : u ∈ frozen <;> simp [avail,fixed,hu]
  change avail.card + fixed.card = _
  rw [← card_union_of_disjoint hDisj,hAll]

/-- The initial counts of available and blocked exchanges and the
difference of the two valid root records lie in the fixed kernel. -/
theorem record_pair_balance_kernel_initial {V : Type*}
    (score : P → C → L → ℤ) (duplicate : (R → ℤ) →ₗ[ℤ] (P → ℤ))
    (neighbors frozen : Finset V) (cell : V → C) (left right : V → L) (x y : R → ℤ)
    (hx : ∀ p, duplicate x p = ∑ u ∈ neighbors, score p (cell u) (left u))
    (hy : ∀ p, duplicate y p = ∑ u ∈ neighbors, score p (cell u) (right u)) :
    (Sum.elim (fun k : (C × L × L) × Bool =>
      (recordSwapCount neighbors frozen (fun u => (cell u,left u,right u)) k.1 k.2 : ℤ))
      (fun j => x j - y j)) ∈ recordPairBalanceKernel score duplicate := by
  intro p
  let demand (k : C × L × L) : ℕ :=
    (neighbors.filter (fun u => (cell u,left u,right u) = k)).card
  have hDemand (k : C × L × L) :
      (recordSwapCount neighbors frozen (fun u => (cell u,left u,right u)) k false : ℤ) +
        (recordSwapCount neighbors frozen (fun u => (cell u,left u,right u)) k true : ℤ) =
        (demand k : ℤ) := by
    rw [← Nat.cast_add]
    refine congrArg (fun n : ℕ => (n : ℤ)) ?_
    refine (record_swap_count_partition neighbors frozen (fun u => (cell u,left u,right u)) k).trans ?_
    unfold demand
    refine congrArg Finset.card ?_
    ext u
    simp only [mem_filter]
  change (∑ k : C × L × L, _ * (score p k.1 k.2.1 - score p k.1 k.2.2)) =
    duplicate (x - y) p
  simp only [Sum.elim_inl,hDemand]
  rw [← record_swap_gain_from_counts neighbors cell left right demand (by
      intro k
      unfold demand
      congr 1) (score p), sum_sub_distrib, map_sub, Pi.sub_apply, hx, hy]

#print axioms recordPairBalanceKernel
#print axioms record_pair_balance_kernel_gain
#print axioms record_swap_count_partition
#print axioms record_pair_balance_kernel_initial

end DLP.PaperC
