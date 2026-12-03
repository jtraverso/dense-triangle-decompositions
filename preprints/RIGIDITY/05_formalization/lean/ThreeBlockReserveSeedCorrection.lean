import ThreeBlockReservePrepareColumns
import ThreeBlockReserveSeedStability

namespace DLP.PaperC

open Finset
open scoped Classical

private theorem reserve_excess_change_bound {R C L : Type*} [Fintype C] [Fintype L]
    (A B : R → C → Option L) (target : R → L → ℤ) (r : R) (cap : ℕ)
    (hChanged : (univ.filter (fun c => A r c ≠ B r c)).card ≤ cap) :
    reserveRowExcess B target r ≤ reserveRowExcess A target r + Fintype.card L * cap := by
  have hOne (l : L) : (reserveRowCount B r l - target r l).toNat ≤
      (reserveRowCount A r l - target r l).toNat + cap := by
    have h := reserve_row_count_change A B r l
    have hCap : ((univ.filter (fun c => A r c ≠ B r c)).card : ℤ) ≤ (cap : ℤ) := by
      exact_mod_cast hChanged
    omega
  unfold reserveRowExcess
  calc
    _ ≤ ∑ l : L, ((reserveRowCount A r l - target r l).toNat + cap) :=
      sum_le_sum (fun l _ => hOne l)
    _ = _ := by simp [sum_add_distrib,Nat.mul_comm]

/-- An approximate seed can be repaired first at the columns and then
at the rows. The row witness supply loses at most one seed change cap
per queried row. Both change bounds include the two stages. -/
theorem reserve_correct_approximate_pair {R C L : Type*} [Fintype R] [Fintype C] [Fintype L]
    (raw : R → C → Option L) (rowTarget : R → L → ℤ) (colTarget : C → L → ℤ)
    (seedRow seedCol finalRow finalCol lower badCap rawFloor witnessFloor : ℕ)
    (hRow : ∀ r, ∑ l, rowTarget r l = ∑ l, reserveRowCount raw r l)
    (hCol : ∀ c, ∑ l, colTarget c l = ∑ l, reserveColumnCount raw c l)
    (hTotal : ∀ l, ∑ r, rowTarget r l = ∑ c, colTarget c l)
    (hLower : ∀ c l, (lower : ℤ) ≤ colTarget c l)
    (hSeedCol : ∀ c, reserveRowExcess (fun c r => raw r c) colTarget c ≤ seedCol)
    (hSeedRow : ∀ r, reserveRowExcess raw rowTarget r + Fintype.card L * seedRow ≤ finalRow)
    (hPreBudget : Fintype.card C * seedCol < (lower + 1) * seedRow)
    (hRawWitness : ∀ (S : Finset R) (kind : R → L), S.Nonempty → S.card ≤ Fintype.card L →
      rawFloor ≤ (reserveWitnessColumns raw S kind).card)
    (hWitnessLoss : witnessFloor + Fintype.card L * seedRow ≤ rawFloor)
    (hFinalBudget : Fintype.card R * finalRow < (finalCol + 1 - Fintype.card L) * (badCap + 1))
    (hSlack : Fintype.card L * finalRow + badCap < witnessFloor) :
    ∃ A : R → C → Option L,
      (∀ r c, (A r c).isSome = (raw r c).isSome) ∧
      (∀ c l, reserveColumnCount A c l = colTarget c l) ∧
      (∀ r l, reserveRowCount A r l = rowTarget r l) ∧
      (∀ r, (univ.filter (fun c => A r c ≠ raw r c)).card ≤ seedRow + finalRow) ∧
      (∀ c, (univ.filter (fun r => A r c ≠ raw r c)).card ≤ seedCol + finalCol) := by
  obtain ⟨seed,hSupport,hColExact,hChangedR,hChangedC⟩ :=
    reserve_prepare_columns raw colTarget seedRow seedCol lower hCol hLower hSeedCol hPreBudget
  have hDiffR (r : R) : (univ.filter (fun c => raw r c ≠ seed r c)).card ≤ seedRow := by
    simpa only [ne_comm] using hChangedR r
  have hNear (r : R) : reserveRowExcess seed rowTarget r ≤ finalRow :=
    (reserve_excess_change_bound raw seed rowTarget r seedRow (hDiffR r)).trans (hSeedRow r)
  have hRowSeed (r : R) : ∑ l, rowTarget r l = ∑ l, reserveRowCount seed r l := by
    rw [hRow, reserve_row_count_sum, reserve_row_count_sum]
    simp only [hSupport]
  have hLabelSeed (l : L) : ∑ r, rowTarget r l = ∑ r, reserveRowCount seed r l := by
    rw [hTotal]
    calc
      _ = ∑ c : C, reserveColumnCount seed c l := sum_congr rfl (fun c _ => (hColExact c l).symm)
      _ = _ := sum_comm
  have hWitness (S : Finset R) (kind : R → L) (hS : S.Nonempty) (hSize : S.card ≤ Fintype.card L) :
      witnessFloor ≤ (reserveWitnessColumns seed S kind).card := by
    have hCut : (reserveWitnessColumns raw S kind).card ≤
        (reserveWitnessColumns seed S kind).card + S.card * seedRow := by
      unfold reserveWitnessColumns
      exact reserve_witness_count_change raw seed S kind seedRow (fun r _ => hDiffR r)
    have hUpper := Nat.mul_le_mul_right seedRow hSize
    have hLowerW := hRawWitness S kind hS hSize
    omega
  obtain ⟨A,hSupportA,hColA,hRowA,hChangedRA,hChangedCA⟩ :=
    reserve_repair_pair seed rowTarget finalRow finalCol badCap witnessFloor
      hRowSeed hLabelSeed hNear hWitness hFinalBudget hSlack
  refine ⟨A,fun r c => (hSupportA r c).trans (hSupport r c),
    fun c l => (hColA c l).trans (hColExact c l),hRowA,?_,?_⟩
  · intro r
    have hBound := reserve_hamming_triangle (A r) (seed r) (raw r)
    exact (hBound.trans (Nat.add_le_add (hChangedRA r) (hChangedR r))).trans_eq (Nat.add_comm _ _)
  · intro c
    have hBound := reserve_hamming_triangle (fun r => A r c) (fun r => seed r c) (fun r => raw r c)
    exact (hBound.trans (Nat.add_le_add (hChangedCA c) (hChangedC c))).trans_eq (Nat.add_comm _ _)

#print axioms reserve_correct_approximate_pair

end DLP.PaperC
