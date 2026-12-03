import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Prod

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Realize prescribed counts of exchanges of each kind, selecting only
actual neighbors whose two edges are available for relabelling. -/
theorem record_select_swaps {V Kind : Type*} [Fintype Kind]
    (neighbors frozen : Finset V) (kind : V → Kind) (demand : Kind → ℕ)
    (hCap : ∀ k, demand k ≤ ((neighbors \ frozen).filter (fun u => kind u = k)).card) :
    ∃ selected ⊆ neighbors \ frozen,
      ∀ k, (selected.filter (fun u => kind u = k)).card = demand k := by
  choose pick hPick hCard using fun k => Finset.exists_subset_card_eq (hCap k)
  let selected := (univ : Finset Kind).biUnion pick
  have hSub : selected ⊆ neighbors \ frozen := by
    intro u hu
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hu
    exact (mem_filter.mp (hPick k hk)).1
  refine ⟨selected,hSub,?_⟩
  intro k
  have hFiber : selected.filter (fun u => kind u = k) = pick k := by
    ext u
    constructor
    · intro hu
      obtain ⟨hs,hk⟩ := mem_filter.mp hu
      obtain ⟨l,_,hl⟩ := mem_biUnion.mp hs
      have he : l = k := ((mem_filter.mp (hPick l hl)).2).symm.trans hk
      simpa only [he] using hl
    · intro hu
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨k,mem_univ k,hu⟩,(mem_filter.mp (hPick k hu)).2⟩
  rw [hFiber,hCard]

def recordSwapLabel {V L : Type*} (selected : Finset V) (left right : V → L) (u : V) : L :=
  if u ∈ selected then right u else left u

/-- The degree change at a root is exactly the sum of the differences
over the selected neighbors. -/
theorem record_swap_degree_change {V C L : Type*}
    (neighbors selected : Finset V) (hSub : selected ⊆ neighbors)
    (cell : V → C) (left right : V → L) (score : C → L → ℤ) :
    (∑ u ∈ neighbors, score (cell u) (recordSwapLabel selected left right u)) =
      (∑ u ∈ neighbors, score (cell u) (left u)) -
        ∑ u ∈ selected, (score (cell u) (left u) - score (cell u) (right u)) := by
  calc
    _ = ∑ u ∈ neighbors, (score (cell u) (left u) -
        if u ∈ selected then score (cell u) (left u) - score (cell u) (right u) else 0) := by
      apply sum_congr rfl
      intro u _
      by_cases h : u ∈ selected <;> simp [recordSwapLabel,h]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSub]

/-- Group the degree change by neighbor cell and the two old labels.
This is the swap-count matrix used in record balancing. -/
theorem record_swap_gain_from_counts {V C L : Type*} [Fintype C] [Fintype L]
    (selected : Finset V) (cell : V → C) (left right : V → L)
    (demand : C × L × L → ℕ)
    (hCounts : ∀ k, (selected.filter (fun u => (cell u,left u,right u) = k)).card = demand k)
    (score : C → L → ℤ) :
    (∑ u ∈ selected, (score (cell u) (left u) - score (cell u) (right u))) =
      ∑ k : C × L × L, (demand k : ℤ) * (score k.1 k.2.1 - score k.1 k.2.2) := by
  let kind (u : V) := (cell u,left u,right u)
  let gain (k : C × L × L) := score k.1 k.2.1 - score k.1 k.2.2
  change (∑ u ∈ selected, gain (kind u)) = _
  rw [← sum_fiberwise_of_maps_to' (fun _ _ => mem_univ (α := C × L × L) _) gain]
  simp only [sum_const,nsmul_eq_mul,kind,hCounts,gain]

/-- A multiset of unfrozen exchanges with prescribed kind counts is
realizable. The resulting two rows have opposite degree changes; every
neighbor keeps the multiset of its two labels. -/
theorem record_realize_pair_swaps {V C L : Type*} [Fintype C] [Fintype L]
    (neighbors frozen : Finset V) (cell : V → C) (left right : V → L)
    (demand : C × L × L → ℕ)
    (hCap : ∀ k, demand k ≤ ((neighbors \ frozen).filter
      (fun u => (cell u,left u,right u) = k)).card) :
    ∃ selected ⊆ neighbors \ frozen,
      (∀ u ∈ frozen, recordSwapLabel selected left right u = left u ∧
        recordSwapLabel selected right left u = right u) ∧
      (∀ u, ({recordSwapLabel selected left right u,recordSwapLabel selected right left u} : Multiset L) =
        {left u,right u}) ∧
      (∀ score : C → L → ℤ,
        (∑ u ∈ neighbors, score (cell u) (recordSwapLabel selected left right u)) =
          (∑ u ∈ neighbors, score (cell u) (left u)) -
          ∑ k : C × L × L, (demand k : ℤ) * (score k.1 k.2.1 - score k.1 k.2.2)) ∧
      (∀ score : C → L → ℤ,
        (∑ u ∈ neighbors, score (cell u) (recordSwapLabel selected right left u)) =
          (∑ u ∈ neighbors, score (cell u) (right u)) +
          ∑ k : C × L × L, (demand k : ℤ) * (score k.1 k.2.1 - score k.1 k.2.2)) := by
  obtain ⟨selected,hSub,hCounts⟩ :=
    record_select_swaps neighbors frozen (fun u => (cell u,left u,right u)) demand
      (by
        intro k
        convert hCap k using 1 <;> congr 1 <;> apply Finset.filter_congr_decidable)
  have hN : selected ⊆ neighbors := hSub.trans sdiff_subset
  refine ⟨selected,hSub,?_,?_,?_,?_⟩
  · intro u hu
    have hn : u ∉ selected := fun hs => (mem_sdiff.mp (hSub hs)).2 hu
    simp [recordSwapLabel, hn]
  · intro u
    by_cases h : u ∈ selected
    · simpa only [recordSwapLabel,if_pos h] using Multiset.pair_comm (right u) (left u)
    · simp [recordSwapLabel,h]
  · intro score
    rw [record_swap_degree_change neighbors selected hN cell left right score,
      record_swap_gain_from_counts selected cell left right demand (by
        intro k
        convert hCounts k using 1 <;> congr 1 <;> (ext u; simp only [mem_filter])) score]
  · intro score
    rw [record_swap_degree_change neighbors selected hN cell right left score]
    have hNeg :
        (∑ u ∈ selected, (score (cell u) (right u) - score (cell u) (left u))) =
          -(∑ u ∈ selected, (score (cell u) (left u) - score (cell u) (right u))) := by
      simp only [sum_sub_distrib, neg_sub]
    rw [hNeg, sub_neg_eq_add,
      record_swap_gain_from_counts selected cell left right demand (by
        intro k
        convert hCounts k using 1 <;> congr 1 <;> (ext u; simp only [mem_filter])) score]

#print axioms record_select_swaps
#print axioms record_swap_degree_change
#print axioms record_swap_gain_from_counts
#print axioms record_realize_pair_swaps

end

end DLP.PaperC
