import ThreeBlockReserveLabelRates
import ThreeBlockReservePairWithCaps
import ThreeBlockReserveSampleAtScale
import ThreeBlockReserveCountWindows

namespace DLP.PaperC

open Finset
open scoped Classical NNReal

/-- Exact records on the edges left after sparse labels have been placed.
Only the remaining labels belong to the pair's alphabet. -/
structure ReservePairLedger (R C L : Type*) [Fintype R] [Fintype C] where
  labels : Finset L
  nonempty : labels.Nonempty
  live : R → C → Prop
  mass : labels → ℕ
  left : R → labels → ℕ
  right : C → labels → ℕ
  leftSum : ∀ r, ∑ l, left r l = (univ.filter (live r)).card
  rightSum : ∀ c, ∑ l, right c l = (univ.filter (fun r => live r c)).card
  leftMass : ∀ l, ∑ r, left r l = mass l
  rightMass : ∀ l, ∑ c, right c l = mass l

namespace ReservePairLedger

variable {R C L : Type*} [Fintype R] [Fintype C]
variable (D : ReservePairLedger R C L)

noncomputable def raw (seed : R → C → D.labels) (r : R) (c : C) : Option D.labels :=
  if D.live r c then some (seed r c) else none

noncomputable def rate : D.labels → ℝ≥0 :=
  reserveLabelRates D.mass (∑ l, D.mass l)

noncomputable def base (l : D.labels) : ℝ :=
  (D.mass l : ℝ) / (Fintype.card R * Fintype.card C)

theorem table_support (seed : R → C → D.labels) (r : R) (c : C) :
    (D.raw seed r c).isSome ↔ D.live r c := by
  by_cases h : D.live r c <;> simp [raw,h]

theorem available_eq_mass :
    ∑ r : R, (univ.filter (D.live r)).card = ∑ l, D.mass l := by
  simp_rw [← D.leftSum]
  rw [sum_comm]
  simp_rw [D.leftMass]

/-- The degree bounds on unavailable edges control the normalization
for the whole pair, independent of which sparse placement was chosen. -/
theorem rate_control {ε γ : ℝ} (hγ : 0 < γ)
    (hAbundant : ∀ l, γ ≤ D.base l)
    (hHoles : ∀ r, (Fintype.card C : ℝ) - (univ.filter (D.live r)).card ≤ ε * Fintype.card C) :
    (∑ l, D.rate l) = 1 ∧
    ∀ l, D.base l ≤ D.rate l ∧ |(D.rate l : ℝ)-D.base l| ≤ ε ∧ (D.rate l : ℝ) ≤ 1 := by
  let n := Fintype.card R * Fintype.card C
  let m := ∑ l, D.mass l
  obtain ⟨l,hl⟩ := D.nonempty
  have hMass : 0 < D.mass ⟨l,hl⟩ := by
    by_contra! h
    have hz : D.mass ⟨l,hl⟩ = 0 := by omega
    have hab := hAbundant ⟨l,hl⟩
    simp [base,hz] at hab
    exact (not_le_of_gt hγ) hab
  have hLive : 0 < m := hMass.trans_le
    (single_le_sum (f := D.mass) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hLe : m ≤ n := by
    change (∑ l, D.mass l) ≤ n
    rw [← D.available_eq_mass]
    calc
      _ ≤ ∑ _r : R, Fintype.card C := sum_le_sum (fun _ _ => card_le_univ _)
      _ = n := by simp [n]
  have hTotalHoles : (n : ℝ) - m ≤ ε*(n : ℝ) := by
    have hSum := sum_le_sum (s := (univ : Finset R)) (fun r _ => hHoles r)
    rw [sum_sub_distrib, sum_const, sum_const] at hSum
    simp only [card_univ,nsmul_eq_mul] at hSum
    rw [← Nat.cast_sum,D.available_eq_mass] at hSum
    simpa only [n,m,Nat.cast_mul,mul_left_comm ε] using hSum
  obtain ⟨hNorm,hRate⟩ := reserve_label_rates D.mass m n hLive hLe rfl hTotalHoles
  refine ⟨hNorm,?_⟩
  intro i
  obtain ⟨h₁,h₂,_,h₃⟩ := hRate i
  exact ⟨by simpa [base,rate,n,m] using h₁,by simpa [base,rate,n,m] using h₂,h₃⟩

theorem sum_row_raw (seed : R → C → D.labels) (r : R) :
    ∑ l, reserveRowCount (D.raw seed) r l = (↑(univ.filter (D.live r)).card : ℤ) := by
  rw [reserve_row_count_sum, card_filter]
  push_cast
  apply sum_congr rfl
  intro c _
  by_cases h : D.live r c <;> simp [raw,h]

theorem sum_col_raw (seed : R → C → D.labels) (c : C) :
    ∑ l, reserveColumnCount (D.raw seed) c l = (↑(univ.filter (fun r => D.live r c)).card : ℤ) := by
  exact (show ∑ l, reserveRowCount (fun c r => D.raw seed r c) c l =
      (↑(univ.filter (fun r => D.live r c)).card : ℤ) from by
    rw [reserve_row_count_sum, card_filter]
    push_cast
    apply sum_congr rfl
    intro r _
    by_cases h : D.live r c <;> simp [raw,h])

end ReservePairLedger

#print axioms ReservePairLedger.rate_control
#print axioms ReservePairLedger.sum_row_raw
#print axioms ReservePairLedger.sum_col_raw

end DLP.PaperC
