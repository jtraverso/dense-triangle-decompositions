import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Ring

namespace DLP.PaperC

open Finset
open scoped Classical

variable {J : Type*} [Fintype J]

/-- Natural coordinates describe the absolute values in a fixed orthant. -/
def recordSignedNat (negative : J → Bool) (a : J → ℕ) (i : J) : ℤ :=
  if negative i then -(a i : ℤ) else (a i : ℤ)

def recordOrthantVectors (L : Submodule ℤ (J → ℤ)) (negative : J → Bool) :
    Set (J → ℕ) :=
  {a | a ≠ 0 ∧ recordSignedNat negative a ∈ L}

def recordOrthantMinima (L : Submodule ℤ (J → ℤ)) (negative : J → Bool) :
    Set (J → ℕ) :=
  {a | Minimal (· ∈ recordOrthantVectors L negative) a}

/-- The nonzero conformal generators in each orthant form a finite set. -/
theorem record_orthant_minima_finite (L : Submodule ℤ (J → ℤ)) (negative : J → Bool) :
    (recordOrthantMinima L negative).Finite :=
  (setOfPred_minimal_antichain _).finite_of_wellQuasiOrdered WellQuasiOrderedLE.wqo

/-- Every vector of the lattice in a fixed orthant is a conformal sum
of coordinatewise minimal nonzero vectors. -/
theorem record_conformal_decomposition (L : Submodule ℤ (J → ℤ)) (negative : J → Bool)
    (a : J → ℕ) (ha : recordSignedNat negative a ∈ L) :
    ∃ summands : List (J → ℕ),
      (∀ b ∈ summands, b ∈ recordOrthantMinima L negative) ∧ summands.sum = a := by
  let rank (x : J → ℕ) := ∑ i : J, x i
  have hMain : ∀ n (a : J → ℕ), rank a = n → recordSignedNat negative a ∈ L →
      ∃ summands : List (J → ℕ),
        (∀ b ∈ summands, b ∈ recordOrthantMinima L negative) ∧ summands.sum = a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn ha
      by_cases hzero : a = 0
      · exact ⟨[], by simp [hzero]⟩
      · have hmem : a ∈ recordOrthantVectors L negative := ⟨hzero,ha⟩
        obtain ⟨b,hba,hb⟩ :=
          (Set.isPWO_of_wellQuasiOrderedLE (recordOrthantVectors L negative)).exists_le_minimal hmem
        have hbL : recordSignedNat negative b ∈ L := hb.1.2
        have hbNZ : b ≠ 0 := hb.1.1
        have hDiff :
            recordSignedNat negative (a - b) = recordSignedNat negative a - recordSignedNat negative b := by
          funext i
          have hi : b i ≤ a i := hba i
          simp only [recordSignedNat, Pi.sub_apply, Nat.cast_sub hi]
          split_ifs <;> ring
        have hDiffL : recordSignedNat negative (a - b) ∈ L :=
          hDiff.symm ▸ L.sub_mem ha hbL
        have hr : rank (a - b) + rank b = rank a := by
          change (∑ i : J, (a i - b i)) + (∑ i : J, b i) = ∑ i : J, a i
          rw [← sum_add_distrib]
          exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (hba i))
        have hpos : 0 < rank b := by
          have hex : ∃ i, 0 < b i := by
            by_contra! hh
            exact hbNZ (funext (fun i => Nat.eq_zero_of_le_zero (hh i)))
          obtain ⟨i,hi⟩ := hex
          exact hi.trans_le (single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ i))
        obtain ⟨rest,hRest,hSum⟩ := ih (rank (a-b)) (by omega) (a-b) rfl hDiffL
        refine ⟨b :: rest, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact hRest x hx
        · rw [List.sum_cons, hSum]
          funext i
          change b i + (a i - b i) = a i
          exact Nat.add_sub_of_le (hba i)
  exact hMain (rank a) a rfl ha

/-- A single coordinate bound covers the generators from every orthant
of the fixed lattice. -/
theorem record_conformal_generator_bound (L : Submodule ℤ (J → ℤ)) :
    ∃ B : ℕ, ∀ (negative : J → Bool) a, a ∈ recordOrthantMinima L negative →
      ∀ i, a i ≤ B := by
  classical
  let generators (negative : J → Bool) := (record_orthant_minima_finite L negative).toFinset
  refine ⟨∑ negative : J → Bool, ∑ a ∈ generators negative, ∑ i : J, a i, ?_⟩
  intro negative a ha i
  have hmem : a ∈ generators negative := by simpa [generators] using ha
  calc
    _ ≤ ∑ k : J, a k := single_le_sum (fun k _ => Nat.zero_le (a k)) (mem_univ i)
    _ ≤ ∑ b ∈ generators negative, ∑ k : J, b k :=
      single_le_sum (fun _ _ => Nat.zero_le _) hmem
    _ ≤ _ := single_le_sum (f := fun sign : J → Bool => ∑ b ∈ generators sign, ∑ k : J, b k)
      (fun _ _ => Nat.zero_le _) (mem_univ negative)

/-- A conformal move preserves the two-row sum and strictly lowers the
sum of squares when it moves strictly toward equality in a coordinate. -/
theorem record_conformal_move_decreases (x y δ : J → ℤ)
    (h : ∀ i, 0 ≤ δ i * (x i - y i - δ i))
    (hStrict : ∃ i, 0 < δ i * (x i - y i - δ i)) :
    (∑ i : J, ((x i - δ i)^2 + (y i + δ i)^2)) <
      ∑ i : J, ((x i)^2 + (y i)^2) := by
  have he (i : J) : ((x i)^2 + (y i)^2) -
      ((x i - δ i)^2 + (y i + δ i)^2) = 2 * (δ i * (x i - y i - δ i)) := by
    ring
  refine sum_lt_sum (fun i _ => ?_) ?_
  · rw [← sub_nonneg, he]
    exact Int.mul_nonneg (by decide) (h i)
  · obtain ⟨i,hi⟩ := hStrict
    refine ⟨i,mem_univ i,?_⟩
    rw [← sub_pos, he]
    exact Int.mul_pos (by decide) hi

/-- If a coordinate discrepancy exceeds the frozen budget times the
generator bound, some summand improves that coordinate without touching
any frozen coordinate. -/
theorem record_exists_unfrozen_move {P : Type*}
    (steps : Finset P) (g : P → J → ℕ) (frozen : Finset J) (i : J) (B : ℕ)
    (hCap : ∀ k ∈ steps, g k i ≤ B)
    (hLarge : ((∑ j ∈ frozen, ∑ k ∈ steps, g k j) + 1) * B <
      ∑ k ∈ steps, g k i) :
    ∃ k ∈ steps, (∀ j ∈ frozen, g k j = 0) ∧
      0 < g k i ∧ g k i < ∑ s ∈ steps, g s i := by
  classical
  let total := ∑ k ∈ steps, g k i
  let used := ∑ j ∈ frozen, ∑ k ∈ steps, g k j
  change (used + 1) * B < total at hLarge
  have hB : B < total := by
    have h := Nat.mul_le_mul_right B (show 1 ≤ used + 1 by omega)
    rw [one_mul] at h
    exact h.trans_lt hLarge
  by_contra hNone
  have hEach (k : P) (hk : k ∈ steps) :
      g k i ≤ B * (∑ j ∈ frozen, g k j) := by
    by_cases hk0 : g k i = 0
    · simp [hk0]
    · have hTouches : ¬ ∀ j ∈ frozen, g k j = 0 := by
        intro hFree
        exact hNone ⟨k,hk,hFree,Nat.pos_of_ne_zero hk0,(hCap k hk).trans_lt hB⟩
      push_neg at hTouches
      obtain ⟨j,hj,hj0⟩ := hTouches
      have hUsed : 1 ≤ ∑ j ∈ frozen, g k j :=
        (Nat.pos_of_ne_zero hj0).trans_le
          (single_le_sum (fun j _ => Nat.zero_le (g k j)) hj)
      exact (hCap k hk).trans (by simpa only [mul_one] using Nat.mul_le_mul_left B hUsed)
  have hTotal : total ≤ B * used := by
    calc
      total ≤ ∑ k ∈ steps, B * (∑ j ∈ frozen, g k j) := sum_le_sum hEach
      _ = B * used := by rw [← mul_sum, sum_comm]
  have hLe : B * used ≤ (used + 1) * B := by
    rw [Nat.mul_comm B used]
    exact Nat.mul_le_mul_right B (Nat.le_succ used)
  exact (not_le_of_gt hLarge) (hTotal.trans hLe)

#print axioms record_orthant_minima_finite
#print axioms record_conformal_decomposition
#print axioms record_conformal_generator_bound
#print axioms record_conformal_move_decreases
#print axioms record_exists_unfrozen_move

end DLP.PaperC
