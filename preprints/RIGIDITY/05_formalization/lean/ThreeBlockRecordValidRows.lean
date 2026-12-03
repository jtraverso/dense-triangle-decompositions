import ThreeBlockRecordPairBalance
import ThreeBlockRecordPairKernel

namespace DLP.PaperC

open Finset
open scoped Classical

universe u

variable {C L : Type*}

noncomputable def recordDegreeDuplicate (through : C → L → Bool) :
    (L → ℤ) →ₗ[ℤ] (C × L → ℤ) where
  toFun x p := if through p.1 p.2 then x p.2 else 0
  map_add' x y := by
    funext p
    by_cases h : through p.1 p.2 <;> simp [h]
  map_smul' z x := by
    funext p
    by_cases h : through p.1 p.2 <;> simp [h]

noncomputable def recordLabelScore (p : C × L) (c : C) (l : L) : ℤ :=
  if (c,l) = p then 1 else 0

def RecordValidRow {V : Type*} (through : C → L → Bool)
    (neighbors : Finset V) (cell : V → C) (label : V → L) (x : L → ℤ) : Prop :=
  ∀ p, recordDegreeDuplicate through x p =
    ∑ u ∈ neighbors, recordLabelScore p (cell u) (label u)

/-- For two rows satisfying the exact degree equations, the legal
exchange produces two valid rows with the same total record. This
works for any finite cell alphabet and any permitted label pattern. -/
theorem record_balance_valid_rows [Fintype C] [Fintype L]
    (through : C → L → Bool) :
    ∃ B : ℕ, ∀ {V : Type u} (neighbors frozen : Finset V) (cell : V → C) (left right : V → L)
      (x y : L → ℤ), RecordValidRow through neighbors cell left x →
      RecordValidRow through neighbors cell right y →
      ∀ i, ((neighbors ∩ frozen).card + 1) * B < (x i - y i).natAbs →
      ∃ (s : Finset V) (x' y' : L → ℤ), s ⊆ neighbors \ frozen ∧
        (∀ u ∈ frozen, recordSwapLabel s left right u = left u ∧
          recordSwapLabel s right left u = right u) ∧
        (∀ u, ({recordSwapLabel s left right u,recordSwapLabel s right left u} : Multiset L) =
          {left u,right u}) ∧
        RecordValidRow through neighbors cell (recordSwapLabel s left right) x' ∧
        RecordValidRow through neighbors cell (recordSwapLabel s right left) y' ∧
        x' + y' = x + y ∧
        (∑ j : L, ((x' j)^2 + (y' j)^2)) < ∑ j : L, ((x j)^2 + (y j)^2) := by
  let dup := recordDegreeDuplicate through
  let K := recordPairBalanceKernel recordLabelScore dup
  obtain ⟨B,hB⟩ := record_pair_balance_step K recordLabelScore dup
    (record_pair_balance_kernel_gain _ _)
  refine ⟨B,?_⟩
  intro V neighbors frozen cell left right x y hx hy i hi
  obtain ⟨s,δ,hs,hFrozen,hLabels,hNew,hDecrease⟩ :=
    hB neighbors frozen cell left right x y
      (record_pair_balance_kernel_initial _ _ neighbors frozen cell left right x y hx hy) i hi
  refine ⟨s,x-δ,y+δ,hs,hFrozen,hLabels,?_,?_,?_,hDecrease⟩
  · intro p
    change dup (x-δ) p = _
    rw [map_sub, Pi.sub_apply, hx, (hNew p).1]
  · intro p
    change dup (y+δ) p = _
    rw [map_add, Pi.add_apply, hy, (hNew p).2]
  · funext j
    simp only [Pi.add_apply,Pi.sub_apply]
    omega

#print axioms record_balance_valid_rows

end DLP.PaperC
