import ThreeBlockReservePairCorrection

namespace DLP.PaperC

open Finset
open scoped Classical

/-- A seed with exact columns can be repaired on a rectangular pair.
Only the row error and the number of witnessing columns occur in the
margin. There is no comparison between the numbers of rows and columns. -/
theorem reserve_correct_exact_columns {R C L : Type*} [Fintype R] [Fintype C] [Fintype L]
    (seed : R → C → Option L) (rowTarget : R → L → ℤ) (colTarget : C → L → ℤ)
    (a : ℕ)
    (hRow : ∀ r, ∑ l, rowTarget r l = ∑ l, reserveRowCount seed r l)
    (hCol : ∀ c l, reserveColumnCount seed c l = colTarget c l)
    (hTotal : ∀ l, ∑ r, rowTarget r l = ∑ c, colTarget c l)
    (hError : ∀ r, reserveRowExcess seed rowTarget r ≤ a)
    (hWitness : ∀ (S : Finset R) (kind : R → L), S.Nonempty → S.card ≤ Fintype.card L →
      (Fintype.card L+1)*a < (reserveWitnessColumns seed S kind).card) :
    ∃ A : R → C → Option L,
      (∀ r c, (A r c).isSome = (seed r c).isSome) ∧
      (∀ c l, reserveColumnCount A c l = colTarget c l) ∧
      (∀ r l, reserveRowCount A r l = rowTarget r l) := by
  let k := Fintype.card L
  let r := Fintype.card R
  have hLabel (l : L) : ∑ x, rowTarget x l = ∑ x, reserveRowCount seed x l := by
    rw [hTotal]
    calc
      _ = ∑ c : C, reserveColumnCount seed c l := sum_congr rfl (fun c _ => (hCol c l).symm)
      _ = _ := sum_comm
  have hBudget : r*a < (r+k+1-k)*(a+1) := by
    rw [show r+k+1-k = r+1 by omega]
    calc
      r*a ≤ (r+1)*a := Nat.mul_le_mul_right a (Nat.le_succ _)
      _ < (r+1)*(a+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _)
  have hMargin : k*a+a < (k+1)*a+1 := by rw [Nat.add_mul,Nat.one_mul]; omega
  obtain ⟨A,hSup,hCol',hRow',_,_⟩ := reserve_repair_pair seed rowTarget a (r+k) a ((k+1)*a+1)
    hRow hLabel hError (fun S kind hS hSize => Nat.succ_le_of_lt (hWitness S kind hS hSize)) hBudget hMargin
  exact ⟨A,hSup,fun c l => (hCol' c l).trans (hCol c l),hRow'⟩

#print axioms reserve_correct_exact_columns

end DLP.PaperC
