import ThreeBlockReservePairLedger
import ThreeBlockReserveWitnessEstimates
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace DLP.PaperC

open Finset
open scoped Classical NNReal

/-- The comparable-size, abundance and deletion conditions are the
numerical input on a pair at the current scale. -/
structure ReservePairBounds {R C L : Type*} [Fintype R] [Fintype C]
    (D : ReservePairLedger R C L) (n : ℕ) (η γ ε : ℝ) : Prop where
  leftSize : η*n ≤ (Fintype.card R : ℝ)
  rightSize : η*n ≤ (Fintype.card C : ℝ)
  leftLe : Fintype.card R ≤ n
  rightLe : Fintype.card C ≤ n
  abundant : ∀ l, γ ≤ D.base l
  leftHoles : ∀ r, (Fintype.card C : ℝ) - (univ.filter (D.live r)).card ≤ ε*Fintype.card C
  rightHoles : ∀ c, (Fintype.card R : ℝ) - (univ.filter (fun r => D.live r c)).card ≤ ε*Fintype.card R
  leftWidth : ∀ r l, |(D.left r l : ℝ) - D.base l * Fintype.card C| ≤ ε*n
  rightWidth : ∀ c l, |(D.right c l : ℝ) - D.base l * Fintype.card R| ≤ ε*n

/-- The simultaneous sample supplies precisely these three windows. -/
structure ReservePairWindows {R C L : Type*} [Fintype R] [Fintype C]
    (D : ReservePairLedger R C L) (seed : R → C → D.labels) (n : ℕ) (ε : ℝ) : Prop where
  left : ∀ r l,
    |(reserveRowCount (D.raw seed) r l : ℝ) -
      (D.rate l : ℝ) * (univ.filter (D.live r)).card| ≤ ε*n
  right : ∀ c l,
    |(reserveColumnCount (D.raw seed) c l : ℝ) -
      (D.rate l : ℝ) * (univ.filter (fun r => D.live r c)).card| ≤ ε*n
  witnesses : ∀ (S : Finset R) (kind : R → D.labels), S.Nonempty → S.card ≤ D.labels.card →
    |((reserveWitnessColumns (D.raw seed) S kind).card : ℝ) -
      ∑ c ∈ (univ : Finset C).filter (fun c => ∀ r ∈ S, D.live r c),
        ∏ r ∈ S, (D.rate (kind r) : ℝ)| ≤ ε*n

/-- The repaired label assignment has exact records and preserves
the available support. The edit bounds are separate on both sides. -/
structure ReservePairRepair {R C L : Type*} [Fintype R] [Fintype C]
    (D : ReservePairLedger R C L) (seed : R → C → D.labels) (n M : ℕ)
    (A : R → C → Option D.labels) : Prop where
  support : ∀ r c, (A r c).isSome = (D.raw seed r c).isSome
  left : ∀ r l, reserveRowCount A r l = D.left r l
  right : ∀ c l, reserveColumnCount A c l = D.right c l
  leftEdits : ∀ r, (univ.filter (fun c => A r c ≠ D.raw seed r c)).card ≤ 2*(n/M)
  rightEdits : ∀ c, (univ.filter (fun r => A r c ≠ D.raw seed r c)).card ≤ 2*(n/M)

/-- A fractional unavailable-degree bound adds across the roots.
The floor is used only to apply the finite union estimate. -/
theorem reserve_live_pool_real_bound {V J : Type*} (pool : Finset V) (roots : Finset J)
    (live : J → V → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hDegree : ∀ j ∈ roots, (pool.card : ℝ) - (pool.filter (live j)).card ≤ ε*pool.card) :
    (pool.card : ℝ) - (pool.filter (fun v => ∀ j ∈ roots, live j v)).card ≤ roots.card*ε*pool.card := by
  let δ := ε*(pool.card : ℝ)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hBad (j : J) (hj : j ∈ roots) :
      (pool.filter (fun v => ¬ live j v)).card ≤ ⌊δ⌋₊ := by
    apply Nat.le_floor
    have he : (pool.filter (fun v => ¬ live j v)).card =
        pool.card - (pool.filter (live j)).card := by
      rw [← card_filter_add_card_filter_not (s := pool) (p := live j)]
      omega
    rw [he, Nat.cast_sub (card_le_card (filter_subset _ _))]
    exact hDegree j hj
  have h := reserve_live_pool_bound pool roots live ⌊δ⌋₊ hBad
  have hSub := card_le_card (filter_subset (fun v => ∀ j ∈ roots, live j v) pool)
  have hR : (pool.card : ℝ) - (pool.filter (fun v => ∀ j ∈ roots, live j v)).card ≤
      (roots.card : ℝ) * (⌊δ⌋₊ : ℕ) := by
    rw [← Nat.cast_sub hSub,← Nat.cast_mul]
    exact_mod_cast h
  exact hR.trans (by
    have hF := mul_le_mul_of_nonneg_left (Nat.floor_le hδ) (Nat.cast_nonneg roots.card)
    simpa only [δ,mul_assoc] using hF)

/-- Convert the actual pair's three windows to the repair hypotheses
using the common parameters of the scale. -/
theorem reserve_pair_repair_of_windows {R C : Type u} {L : Type*}
    [Fintype R] [Fintype C] [Fintype L]
    (D : ReservePairLedger R C L) (seed : R → C → D.labels)
    (n k M : ℕ) {η γ ε : ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ ∧ γ ≤ 1)
    (hLabels : Fintype.card L ≤ k) (hM : k ≤ M)
    (hLarge : 256*k*M^3 ≤ n)
    (hMin : 2 ≤ γ*η*M) (hSupply : 16 ≤ γ^k*η*M)
    (hSmall : ε*(M : ℝ) ≤ 1) (hUnion : (k : ℝ)*ε ≤ 1/2)
    (hDegree : 4*ε ≤ 1/(2*(k : ℝ)*(256*(k : ℝ)*(M : ℝ)^3)))
    (hB : ReservePairBounds D n η γ ε) (hW : ReservePairWindows D seed n ε) :
    ∃ A, ReservePairRepair D seed n M A := by
  let j := Fintype.card D.labels
  have hj : 0 < j := by
    rw [show j = D.labels.card by simp [j]]
    exact card_pos.mpr D.nonempty
  have hjk : j ≤ k := (show j ≤ Fintype.card L from by simpa [j] using card_le_univ D.labels).trans hLabels
  have hMp : 0 < M := hj.trans_le (hjk.trans hM)
  let d := 256*j*M^3
  have hd : 0 < d := by dsimp [d]; positivity
  have hdn : d ≤ n := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hjk)).trans hLarge
  obtain ⟨_,hRates⟩ := D.rate_control hγ.1 hB.abundant hB.leftHoles
  have hb l : 0 ≤ D.base l ∧ D.base l ≤ 1 :=
    ⟨(hγ.1.le.trans (hB.abundant l)),(hRates l).1.trans (hRates l).2.2⟩
  have hErr : 4*ε*n ≤ (n : ℝ)/(2*(j : ℝ)*(d : ℝ)) := by
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hOrd : 2*(j : ℝ)*(d : ℝ) ≤ 2*(k : ℝ)*(256*(k : ℝ)*(M : ℝ)^3) := by
      have hc : 2*j*d ≤ 2*k*(256*k*M^3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hjk) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hjk))
      exact_mod_cast hc
    have hRec := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
      (mul_pos (mul_pos (by norm_num) hj') hd') hOrd
    have h := mul_le_mul_of_nonneg_right (hDegree.trans hRec) (Nat.cast_nonneg n)
    simpa only [div_mul_eq_mul_div,one_mul] using h
  have hRow (r : R) : ∑ l, (D.left r l : ℤ) = ∑ l, reserveRowCount (D.raw seed) r l := by
    rw [D.sum_row_raw]
    exact_mod_cast D.leftSum r
  have hCol (c : C) : ∑ l, (D.right c l : ℤ) = ∑ l, reserveColumnCount (D.raw seed) c l := by
    rw [D.sum_col_raw]
    exact_mod_cast D.rightSum c
  have hTotal (l : D.labels) : ∑ r, (D.left r l : ℤ) = ∑ c, (D.right c l : ℤ) := by
    exact_mod_cast (D.leftMass l).trans (D.rightMass l).symm
  have hLower (c : C) (l : D.labels) : (↑(n/M : ℕ) : ℤ) ≤ D.right c l :=
    reserve_prescribed_degree_lower_at_scale n M (D.right c l) hMp hγ.1.le (hB.abundant l)
      (Nat.cast_nonneg _) hB.leftSize hMin hSmall (by simpa using hB.rightWidth c l)
  have hWindowBound {Y : Type u} [Fintype Y] (A : Y → Option D.labels)
      (live : Y → Prop) (N : ℕ) (goal : D.labels → ℕ)
      (hN : Fintype.card Y = N) (hSize : N ≤ n)
      (hHole : (N : ℝ) - (univ.filter live).card ≤ ε*N)
      (hGoal : ∀ l, |(goal l : ℝ) - D.base l*N| ≤ ε*n)
      (hSample : ∀ l, |(reserveRowCount (fun (_ : Unit) y => A y) () l : ℝ) -
        (D.rate l : ℝ)*(univ.filter live).card| ≤ ε*n) :
      reserveRowExcess (fun (_ : Unit) y => A y) (fun _ l => (goal l : ℤ)) () ≤ n/d := by
    apply reserve_row_excess_from_count_windows _ _ _ n d hj hd hdn
    intro l
    have hm : ((univ.filter live).card : ℝ) ≤ N := by
      exact_mod_cast ((card_le_univ _).trans_eq hN)
    have hc : 0 ≤ reserveRowCount (fun (_ : Unit) y => A y) () l :=
      sum_nonneg (fun y _ => by unfold reserveLabelScore; split_ifs <;> omega)
    let count := reserveRowCount (fun (_ : Unit) y => A y) () l
    have hInt : (count.toNat : ℤ) = count := Int.toNat_of_nonneg hc
    have he : (count.toNat : ℝ) = (count : ℝ) := by
      rw [← Int.cast_natCast,hInt]
    have hCount : |(count.toNat : ℝ) - (D.rate l : ℝ)*(univ.filter live).card| ≤ ε*n := by
      rw [he]
      exact hSample l
    have hh := reserve_sample_degree_error_at_scale count.toNat
      (show (N : ℝ) ≤ n by exact_mod_cast hSize) ⟨Nat.cast_nonneg _,hm⟩ (hb l) hε hHole
      (hRates l).2.1 (hGoal l) hCount
    rw [he] at hh
    simpa only [Int.cast_natCast] using (abs_le.mp hh).2.trans hErr
  have hRowEx (r : R) :
      reserveRowExcess (D.raw seed) (fun r l => (D.left r l : ℤ)) r ≤ n/d :=
    hWindowBound (D.raw seed r) (D.live r) _ (D.left r) rfl hB.rightLe
      (hB.leftHoles r) (hB.leftWidth r) (hW.left r)
  have hColEx (c : C) :
      reserveRowExcess (fun c r => D.raw seed r c) (fun c l => (D.right c l : ℤ)) c ≤ n/d :=
    hWindowBound (fun r => D.raw seed r c) (fun r => D.live r c) _ (D.right c) rfl hB.leftLe
      (hB.rightHoles c) (hB.rightWidth c) (hW.right c)
  have hWitness (S : Finset R) (kind : R → D.labels) (hs : S.Nonempty) (hS : S.card ≤ j) :
      4*(n/M) ≤ (reserveWitnessColumns (D.raw seed) S kind).card := by
    let P : Finset C := univ
    let Q := P.filter (fun c => ∀ r ∈ S, D.live r c)
    have hMissing : (P.card : ℝ) - Q.card ≤ (S.card : ℝ)*ε*P.card :=
      by
        have h := reserve_live_pool_real_bound P S D.live hε (by
          intro r _
          simpa [P] using hB.leftHoles r)
        convert h using 2
        congr 2
        ext v
        simp only [Q,mem_filter]
    apply reserve_sample_witnesses_at_scale P Q S k n M _ (fun _ r => D.rate (kind r))
      hγ hε hMp (hS.trans hjk) (by simpa [P] using hB.rightSize) hMissing hUnion hSupply hSmall
    · intro c hc r hr
      exact (hB.abundant (kind r)).trans (hRates (kind r)).1
    · exact hW.witnesses S kind hs (by simpa [j] using hS)
  obtain ⟨A,hA,hc,hr,he,he'⟩ := reserve_correct_pair_with_caps (D.raw seed)
    (fun r l => (D.left r l : ℤ)) (fun c l => (D.right c l : ℤ)) n M hj (hjk.trans hM)
    hB.leftLe hB.rightLe hdn hRow hCol hTotal hLower hColEx hRowEx hWitness
  refine ⟨A,hA,hr,hc,?_,?_⟩
  · intro r
    convert he r using 2
    ext v
    simp only [mem_filter]
  · intro c
    convert he' c using 2
    ext v
    simp only [mem_filter]

#print axioms reserve_live_pool_real_bound
#print axioms reserve_pair_repair_of_windows

end DLP.PaperC
