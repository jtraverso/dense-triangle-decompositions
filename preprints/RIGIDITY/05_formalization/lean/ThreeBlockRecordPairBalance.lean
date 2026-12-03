import ThreeBlockRecordBalanceStep
import ThreeBlockRecordWidth

namespace DLP.PaperC

open Finset
open scoped Classical

universe u

/-- A legal record move is realized by exchanging labels at the selected
neighbors. At every neighbor the two labels have the same multiset. The
two root rows change by opposite duplicated record increments. -/
theorem record_pair_balance_step
    {C L R P : Type*} [Fintype C] [Fintype L] [Fintype R]
    (K : Submodule ℤ (((C × L × L) × Bool ⊕ R) → ℤ))
    (score : P → C → L → ℤ) (duplicate : (R → ℤ) → P → ℤ)
    (hRelation : ∀ d ∈ K, (∀ k : C × L × L, d (Sum.inl (k,true)) = 0) →
      ∀ p, (∑ k : C × L × L, d (Sum.inl (k,false)) *
        (score p k.1 k.2.1 - score p k.1 k.2.2)) = duplicate (d ∘ Sum.inr) p) :
    ∃ B : ℕ, ∀ {V : Type u} (neighbors frozen : Finset V) (cell : V → C) (left right : V → L)
      (x y : R → ℤ),
      (Sum.elim (fun k : (C × L × L) × Bool =>
        (recordSwapCount neighbors frozen (fun u => (cell u,left u,right u)) k.1 k.2 : ℤ))
        (fun j => x j - y j)) ∈ K →
      ∀ i, ((neighbors ∩ frozen).card + 1) * B < (x i - y i).natAbs →
      ∃ (selected : Finset V) (δ : R → ℤ), selected ⊆ neighbors \ frozen ∧
        (∀ u ∈ frozen, recordSwapLabel selected left right u = left u ∧
          recordSwapLabel selected right left u = right u) ∧
        (∀ u, ({recordSwapLabel selected left right u,recordSwapLabel selected right left u} : Multiset L) =
          {left u,right u}) ∧
        (∀ p, (∑ u ∈ neighbors, score p (cell u) (recordSwapLabel selected left right u)) =
            (∑ u ∈ neighbors, score p (cell u) (left u)) - duplicate δ p ∧
          (∑ u ∈ neighbors, score p (cell u) (recordSwapLabel selected right left u)) =
            (∑ u ∈ neighbors, score p (cell u) (right u)) + duplicate δ p) ∧
        (∑ j : R, ((x j - δ j)^2 + (y j + δ j)^2)) <
          ∑ j : R, ((x j)^2 + (y j)^2) := by
  obtain ⟨B,hB⟩ := record_frozen_exchange_step K
  refine ⟨B,?_⟩
  intro V neighbors frozen cell left right x y hd i hi
  obtain ⟨d,hdK,s,hs,hCounts,hShape,hPos,hStrict⟩ :=
    hB neighbors frozen (fun u => (cell u,left u,right u)) (fun j => x j - y j) hd i hi
  let δ : R → ℤ := d ∘ Sum.inr
  let demand (k : C × L × L) : ℕ :=
    (s.filter (fun u => (cell u,left u,right u) = k)).card
  have hDemand (k : C × L × L) : (demand k : ℤ) = d (Sum.inl (k,false)) := by
    refine Eq.trans ?_ (hCounts k).2.symm
    refine congrArg (fun n : ℕ => (n : ℤ)) ?_
    unfold demand
    refine congrArg Finset.card ?_
    ext u
    simp only [mem_filter]
  have hGain (p : P) :
      (∑ u ∈ s, (score p (cell u) (left u) - score p (cell u) (right u))) = duplicate δ p := by
    rw [record_swap_gain_from_counts s cell left right demand
      (by
        intro k
        unfold demand
        congr 1) (score p)]
    simpa only [hDemand] using hRelation d hdK (fun k => (hCounts k).1) p
  have hSub : s ⊆ neighbors := hs.trans sdiff_subset
  refine ⟨s,δ,hs,?_,?_,?_,record_conformal_pair_decreases x y δ hShape i hPos hStrict⟩
  · intro u hu
    have hn : u ∉ s := fun h => (mem_sdiff.mp (hs h)).2 hu
    simp [recordSwapLabel,hn]
  · intro u
    by_cases h : u ∈ s
    · simpa only [recordSwapLabel,if_pos h] using Multiset.pair_comm (right u) (left u)
    · simp [recordSwapLabel,h]
  · intro p
    rw [record_swap_degree_change neighbors s hSub cell left right (score p),hGain,
      record_swap_degree_change neighbors s hSub cell right left (score p)]
    have hNeg :
        (∑ u ∈ s, (score p (cell u) (right u) - score p (cell u) (left u))) =
          -(∑ u ∈ s, (score p (cell u) (left u) - score p (cell u) (right u))) := by
      simp only [sum_sub_distrib,neg_sub]
    rw [hNeg,hGain,sub_neg_eq_add]
    exact ⟨rfl,rfl⟩

#print axioms record_pair_balance_step

end DLP.PaperC
