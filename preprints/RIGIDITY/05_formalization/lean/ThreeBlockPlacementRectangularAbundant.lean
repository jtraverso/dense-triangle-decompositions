import ThreeBlockPlacementRectangularQueries
import ThreeBlockPlacementRectangularProbabilities
import ThreeBlockPlacementRectangularMargins
import ThreeBlockPlacementRectangularRepair
import ThreeBlockReservePairRealization

namespace DLP.PaperC

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Assign the abundant labels of a pair of cells of arbitrary aspect
ratio. The parameters are fixed before either cell is chosen. -/
theorem reserve_label_abundant_rectangle (q : ℕ) {γ ε : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1) (hε : 0 < ε)
    (hHalf : ε ≤ 1/2) (hUnion : (q : ℝ)*ε ≤ 1/2)
    (hError : ε ≤ (γ/2)^q/4)
    (hRepair : (q+1 : ℝ)*q*(7*ε) < (γ/2)^q/4) :
    ∃ N₀ : ℕ, ∀ {R C L : Type*} [Fintype R] [Fintype C] [Fintype L],
      N₀ ≤ Fintype.card C → Fintype.card R ≤ Fintype.card C → 0 < Fintype.card R →
      ∀ (D : ReservePairLedger R C L) (W : ℝ),
        Fintype.card L ≤ q → 0 ≤ W → W ≤ ε*Fintype.card R →
        W+q ≤ γ*(Fintype.card R : ℝ)/2 →
        (∀ l, γ ≤ D.base l) →
        (∀ r, (Fintype.card C : ℝ)-(univ.filter (D.live r)).card ≤ ε*Fintype.card C) →
        (∀ c, (Fintype.card R : ℝ)-(univ.filter (fun r => D.live r c)).card ≤ ε*Fintype.card R) →
        (∀ r l, |(D.left r l : ℝ)-D.base l*Fintype.card C| ≤ W) →
        (∀ c l, |(D.right c l : ℝ)-D.base l*Fintype.card R| ≤ W) →
        ∃ A : R → C → Option D.labels, (∀ r c, (A r c).isSome ↔ D.live r c) ∧
          (∀ c l, reserveColumnCount A c l = D.right c l) ∧
          (∀ r l, reserveRowCount A r l = D.left r l) := by
  obtain ⟨N,hN⟩ := reserve_rectangular_pair_sample q q hε
  refine ⟨N,?_⟩
  intro R C L _ _ _ hC hOrder hR D W hL hW hW' hSlack hBase hRows hCols hWidthR hWidthC
  let m := Fintype.card R
  let n := Fintype.card C
  let lowerProb := (γ/2)^q
  let live (c : C) : Finset R := univ.filter (fun r => D.live r c)
  letI : ∀ c, MeasurableSpace (Equiv.Perm (↥(live c))) := fun _ => ⊤
  have hm : (0 : ℝ) < m := by exact_mod_cast hR
  have hn : (0 : ℝ) < n := by exact_mod_cast hR.trans_le hOrder
  have hGammaHalf : 0 < γ/2 := half_pos hγ.1
  have hProbPos : 0 < lowerProb := pow_pos hGammaHalf _
  obtain ⟨l,hl⟩ := D.nonempty
  let fallback : D.labels := ⟨l,hl⟩
  have hK : Fintype.card D.labels ≤ q := by
    rw [Fintype.card_coe]
    exact (card_le_univ D.labels).trans hL
  have hk : 1 ≤ q := (card_pos.mpr D.nonempty).trans_le (by simpa using hK)
  have hkr : (Fintype.card D.labels : ℝ) ≤ q := by exact_mod_cast hK
  have hWn : W ≤ ε*n := hW'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hOrder) hε.le)
  have hWords (c : C) := reserve_column_word (live c) (D.right c) (D.rightSum c)
  choose word hWord using hWords
  obtain ⟨seed,hLive,hCol,hSample⟩ := hN hK fallback hC hOrder live word
  let prob (c : C) := (PMF.uniformOfFintype (Equiv.Perm (↥(live c)))).toMeasure
  have hColumn (c : C) (l : D.labels) : reserveColumnCount seed c l = D.right c l := by
    rw [hCol c l]
    exact_mod_cast hWord c l
  obtain ⟨_,hRate⟩ := D.rate_control hγ.1 hBase hRows
  have hμ (l : D.labels) : 0 ≤ D.base l ∧ D.base l ≤ 1 :=
    ⟨hγ.1.le.trans (hBase l),(hRate l).1.trans (hRate l).2.2⟩
  have hRowError (r : R) (l : D.labels) :
      |(reserveRowCount seed r l : ℝ)-D.left r l| ≤ 7*ε*n := by
    let pool := (univ : Finset C).filter (D.live r)
    let rate (c : C) : ℝ := (D.right c l : ℝ)/(live c).card
    have hMarginal (c : C) : (prob c).real
        {σ | ∀ r' ∈ ({r} : Finset R), reserveColumnShuffle (word c) σ r' = some l} =
        if D.live r c then rate c else 0 := by
      simp only [mem_singleton,forall_eq]
      have h := reserve_physical_column_marginal (word c) r l (by trivial)
      rw [hWord c l] at h
      simpa only [prob,rate,live,mem_filter,mem_univ,true_and] using h
    have hLocal (c : C) (_hc : c ∈ pool) : |rate c-D.base l| ≤ 4*ε :=
      reserve_rectangular_marginal_error hm ⟨hε.le,hHalf⟩ (hμ l)
        ((hWidthC c l).trans hW') (by exact_mod_cast card_le_univ (live c)) (hCols c)
    have hMean : |(∑ c ∈ pool, rate c)-(D.left r l : ℝ)| ≤ 6*ε*n :=
      reserve_rectangular_row_mean pool rate (D.base l) (D.left r l) ε hε.le (hμ l)
        hLocal (hRows r) ((hWidthR r l).trans hWn)
    have hOne := hSample ({r} : Finset R) (fun _ => l) (by simpa using hk)
    simp only [mem_singleton,forall_eq] at hOne
    have hMarginal' (c : C) : (prob c).real
        {σ | reserveColumnShuffle (word c) σ r = some l} = if D.live r c then rate c else 0 := by
      simpa only [mem_singleton,forall_eq] using hMarginal c
    have hSeed : (reserveRowCount seed r l : ℝ) =
        ((univ.filter (fun c => seed r c = some l)).card : ℝ) := by
      have hCount : reserveRowCount seed r l =
          ((univ.filter (fun c => seed r c = some l)).card : ℤ) := by
        unfold reserveRowCount reserveLabelScore
        rw [card_filter]
        push_cast
        apply sum_congr rfl
        intro c _
        split_ifs <;> simp
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ℝ)) hCount
    have hSample' : |(reserveRowCount seed r l : ℝ)-(∑ c ∈ pool, rate c)| < ε*n := by
      change |((univ.filter (fun c => seed r c = some l)).card : ℝ) -
        ∑ c : C, (prob c).real {σ | reserveColumnShuffle (word c) σ r = some l}| < ε*n at hOne
      rw [hSeed,show pool = univ.filter (D.live r) from rfl,sum_filter]
      simpa only [hMarginal'] using hOne
    calc
      _ = |((reserveRowCount seed r l : ℝ)-(∑ c ∈ pool, rate c)) +
          ((∑ c ∈ pool, rate c)-(D.left r l : ℝ))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hSample',hMean])
  let a := ⌊(Fintype.card D.labels : ℝ)*(7*ε*n)⌋₊
  have hA : (Fintype.card D.labels+1 : ℝ)*a < lowerProb*n/4 := by
    have ha : (a : ℝ) ≤ (Fintype.card D.labels : ℝ)*(7*ε*n) :=
      Nat.floor_le (by positivity)
    calc
      _ ≤ (Fintype.card D.labels+1 : ℝ)*((Fintype.card D.labels : ℝ)*(7*ε*n)) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ (q+1 : ℝ)*(q*(7*ε*n)) := by gcongr
      _ < _ := by
        have hh := mul_lt_mul_of_pos_right hRepair hn
        dsimp [lowerProb]
        nlinarith only [hh]
  have hWitness (S : Finset R) (kind : R → D.labels) (hS : S.Nonempty)
      (hSize : S.card ≤ Fintype.card D.labels) :
      (Fintype.card D.labels+1)*a < (reserveWitnessColumns seed S kind).card := by
    let eligible := (univ : Finset C).filter (fun c => ∀ r ∈ S, D.live r c)
    have hSq := hSize.trans hK
    have hPool : n/2 ≤ (eligible.card : ℝ) := by
      have hLost := reserve_live_pool_real_bound (univ : Finset C) S D.live hε.le
        (fun r _ => by simpa only [card_univ] using hRows r)
      have hMissing : (n : ℝ) - eligible.card ≤ (S.card : ℝ)*ε*n := by
        rw [card_univ] at hLost
        convert hLost using 4
        ext c
        simp [eligible]
      have hk' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSq) hε.le).trans hUnion
      have hN' := mul_le_mul_of_nonneg_right hk' hn.le
      linarith only [hMissing,hN']
    let lower := ⌈γ*m-W⌉₊
    have hLower (c : C) (l : D.labels) : lower ≤ D.right c l := by
      apply Nat.ceil_le.mpr
      have h := (abs_le.mp (hWidthC c l)).1
      have hUp := mul_le_mul_of_nonneg_right (hBase l) hm.le
      linarith only [h,hUp]
    have hLowerReal : γ*m-W ≤ (lower : ℝ) := Nat.le_ceil _
    have hShift : γ*m/2 ≤ ((lower-q : ℕ) : ℝ) := by
      have hq' : (q : ℝ) ≤ lower := by
        linarith only [hLowerReal,hSlack,mul_nonneg hγ.1.le hm.le]
      rw [Nat.cast_sub (Nat.cast_le.mp hq')]
      linarith only [hLowerReal,hSlack]
    let p (c : C) := (prob c).real {σ | ∀ r ∈ S, reserveColumnShuffle (word c) σ r = some (kind r)}
    have hProb (c : C) (hc : c ∈ eligible) : lowerProb ≤ p c := by
      have hLive' : S ⊆ live c :=
        fun r hr => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2 r hr⟩
      have hAvail : 0 < (live c).card := card_pos.mpr (hS.mono hLive')
      have hMul : (γ/2)*((live c).card : ℝ) ≤ ((lower-q : ℕ) : ℝ) := by
        calc
          _ ≤ (γ/2)*m := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ (live c)) hGammaHalf.le
          _ = γ*m/2 := by ring
          _ ≤ _ := hShift
      refine (pow_le_pow_of_le_one hGammaHalf.le (by linarith only [hγ.2]) hSq).trans ?_
      exact reserve_physical_column_pattern_lower (word c) S kind hLive' hAvail q lower hGammaHalf.le
        hSq (fun r _ => (hWord c (kind r)).symm ▸ hLower c (kind r)) hMul (by trivial)
    have hMean : lowerProb*n/2 ≤ ∑ c, p c := calc
      _ ≤ lowerProb*eligible.card := by linarith only [mul_le_mul_of_nonneg_left hPool hProbPos.le]
      _ = ∑ _c ∈ eligible, lowerProb := by simp [mul_comm]
      _ ≤ ∑ c ∈ eligible, p c := sum_le_sum hProb
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => measureReal_nonneg)
    have hSample' := hSample S kind hSq
    have hCount : lowerProb*n/4 ≤ ((reserveWitnessColumns seed S kind).card : ℝ) := by
      have hh₀ := (abs_lt.mp hSample').1
      have hh : -(ε*(n : ℝ)) < ((reserveWitnessColumns seed S kind).card : ℝ)-∑ c, p c := by
        unfold reserveWitnessColumns
        convert hh₀ using 6
      have he := mul_le_mul_of_nonneg_right hError hn.le
      linarith only [hh,hMean,he]
    exact_mod_cast hA.trans_le hCount
  have hRow (r : R) : ∑ l, (D.left r l : ℤ) = ∑ l, reserveRowCount seed r l := by
    rw [reserve_row_count_sum,← Nat.cast_sum,D.leftSum,card_filter]
    push_cast
    apply sum_congr rfl
    intro c _
    have h := hLive r c
    by_cases hl : D.live r c <;> simp_all only [live,mem_filter,mem_univ,true_and,ite_true,ite_false]
  have hTotal (l : D.labels) : ∑ r, (D.left r l : ℤ) = ∑ c, (D.right c l : ℤ) := by
    exact_mod_cast (D.leftMass l).trans (D.rightMass l).symm
  obtain ⟨A,hSup,hCol',hRow'⟩ := reserve_correct_exact_columns seed (fun r l => (D.left r l : ℤ))
    (fun c l => (D.right c l : ℤ)) a hRow hColumn hTotal (fun r =>
      reserve_rectangular_row_excess seed _ r (by positivity) (fun l =>
        (le_abs_self _).trans (hRowError r l))) hWitness
  exact ⟨A,fun r c => by rw [hSup r c]; simpa [live] using hLive r c,hCol',hRow'⟩

#print axioms reserve_label_abundant_rectangle

end

end DLP.PaperC
