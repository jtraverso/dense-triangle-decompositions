import ThreeBlockRecordMove
import ThreeBlockRecordSwaps
import Mathlib.Data.Fintype.Sum

namespace DLP.PaperC

open Finset
open scoped Classical

universe u

/-- Count the actual exchanges separately according to whether a
diagram edge forbids them. -/
noncomputable def recordSwapCount {V Kind : Type*} (neighbors frozen : Finset V)
    (kind : V → Kind) (k : Kind) (blocked : Bool) : ℕ :=
  ((if blocked then neighbors ∩ frozen else neighbors \ frozen).filter (fun u => kind u = k)).card

theorem record_frozen_swap_budget {V Kind : Type*} [Fintype Kind]
    (neighbors frozen : Finset V) (kind : V → Kind) :
    ∑ k : Kind, recordSwapCount neighbors frozen kind k true = (neighbors ∩ frozen).card := by
  simpa [recordSwapCount] using
    (sum_fiberwise_of_maps_to' (s := neighbors ∩ frozen)
      (t := (univ : Finset Kind)) (g := kind) (fun _ _ => mem_univ _) (fun _ => (1 : ℕ)))

/-- The exchange counts in the signed lattice are split into two sets of
coordinates. Each forbidden neighbor consumes one unit of the budget,
even when its kind also occurs at other, available neighbors. -/
theorem record_frozen_exchange_step {Kind R : Type*} [Fintype Kind] [Fintype R]
    (L : Submodule ℤ ((Kind × Bool ⊕ R) → ℤ)) :
    ∃ B : ℕ, ∀ {V : Type u} (neighbors frozen : Finset V) (kind : V → Kind) (D : R → ℤ),
      (Sum.elim (fun k : Kind × Bool => (recordSwapCount neighbors frozen kind k.1 k.2 : ℤ)) D) ∈ L →
      ∀ i, (((neighbors ∩ frozen).card + 1) * B < (D i).natAbs) →
      ∃ δ ∈ L, ∃ selected ⊆ neighbors \ frozen,
        (∀ k : Kind, δ (Sum.inl (k,true)) = 0 ∧
          δ (Sum.inl (k,false)) =
            ((selected.filter (fun u => kind u = k)).card : ℤ)) ∧
        (∀ j : R, if D j < 0 then D j ≤ δ (Sum.inr j) ∧ δ (Sum.inr j) ≤ 0
          else 0 ≤ δ (Sum.inr j) ∧ δ (Sum.inr j) ≤ D j) ∧
        0 < (δ (Sum.inr i)).natAbs ∧ (δ (Sum.inr i)).natAbs < (D i).natAbs := by
  obtain ⟨B,hB⟩ := record_bounded_frozen_step L
  refine ⟨B,?_⟩
  intro V neighbors frozen kind D hL i hLarge
  let d : Kind × Bool ⊕ R → ℤ :=
    Sum.elim (fun k : Kind × Bool => (recordSwapCount neighbors frozen kind k.1 k.2 : ℤ)) D
  let mark (k : Kind) : Kind × Bool ⊕ R := Sum.inl (k,true)
  let blocked := univ.image mark
  have hBudget : (∑ j ∈ blocked, (d j).natAbs) = (neighbors ∩ frozen).card := by
    have hInj : Function.Injective mark := by
      intro a b h
      exact congrArg Prod.fst (Sum.inl.inj h)
    rw [show blocked = univ.image mark from rfl,
      sum_image (g := mark) (fun _ _ _ _ h => hInj h)]
    simpa only [d,mark,Sum.elim_inl,Int.natAbs_natCast] using
      record_frozen_swap_budget neighbors frozen kind
  obtain ⟨δ,hδ,hFixed,hShape,hPos,hStrict⟩ :=
    hB d hL blocked (.inr i) (by rwa [hBudget])
  let demand (k : Kind) : ℕ := (δ (Sum.inl (k,false))).natAbs
  have hDemand (k : Kind) : (demand k : ℤ) = δ (Sum.inl (k,false)) ∧
      demand k ≤ recordSwapCount neighbors frozen kind k false := by
    have h := hShape (Sum.inl (k,false))
    have hn : ¬ d (Sum.inl (k,false)) < 0 :=
      not_lt_of_ge (Int.natCast_nonneg (recordSwapCount neighbors frozen kind k false))
    rw [if_neg hn] at h
    have hEq : (demand k : ℤ) = δ (Sum.inl (k,false)) := Int.ofNat_natAbs_of_nonneg h.1
    refine ⟨hEq,?_⟩
    have hLe : (demand k : ℤ) ≤ (recordSwapCount neighbors frozen kind k false : ℤ) :=
      hEq.trans_le h.2
    exact_mod_cast hLe
  obtain ⟨s,hAvail,hCounts⟩ := record_select_swaps neighbors frozen kind demand
    (fun k => by
      have h := (hDemand k).2
      simp only [recordSwapCount,Bool.false_eq_true,if_false] at h
      convert h using 1 <;> congr 1 <;> (ext u; simp only [mem_filter,mem_sdiff]))
  refine ⟨δ,hδ,s,hAvail,?_,fun j => hShape (.inr j),hPos,hStrict⟩
  intro k
  have hMem : mark k ∈ blocked := mem_image.mpr ⟨k,mem_univ k,rfl⟩
  refine ⟨hFixed (mark k) hMem,?_⟩
  have hc : (s.filter (fun u => kind u = k)).card = demand k := by
    convert hCounts k using 1 <;> congr 1 <;> (ext u; simp only [mem_filter])
  rw [hc, (hDemand k).1]

#print axioms record_frozen_swap_budget
#print axioms record_frozen_exchange_step

end DLP.PaperC
