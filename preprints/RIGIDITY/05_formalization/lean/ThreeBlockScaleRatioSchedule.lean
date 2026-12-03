import ThreeBlockReserveDensityGaps

namespace DLP.PaperC

open Finset

/-- Choose the ratio cuts after fixing the required precision and
minimum order at the preceding endpoint. A single lower bound
on cell orders handles every cut and the named vertices. -/
theorem scale_choose_ratio_schedule (K H : ℕ) (ε : ℝ → ℝ) (needed : ℝ → ℕ)
    (hε : ∀ β, 0 < β → 0 < ε β) :
    ∃ (β : ℕ → ℝ) (L : ℕ), 0 < L ∧ β 0 = 1/2 ∧ StrictAnti β ∧
      (∀ i, 0 < β i ∧ β i ≤ 1) ∧
      ∀ i ≤ K, (K : ℝ)*β (i+1) ≤ ε (β i)/2 ∧
        ∀ m : ℕ, L ≤ m → needed (β i) ≤ m ∧ (H : ℝ) ≤ ε (β i)*m/2 := by
  let tolerance (r : ℝ) := ε r/(2*((K : ℝ)+1))
  obtain ⟨β,hZero,hStrict,hPos,hStep⟩ := reserve_choose_density_gaps
    (show 0 < (1/2 : ℝ) by norm_num) tolerance
    (fun r hr => div_pos (hε r hr) (by positivity))
  let limits (i : ℕ) := max (needed (β i)) ⌈2*(H : ℝ)/ε (β i)⌉₊
  let L := max 1 ((range (K+1)).sup limits)
  refine ⟨β,L,zero_lt_one.trans_le (le_max_left _ _),hZero,hStrict,?_,?_⟩
  · intro i
    have h := hStrict.antitone (Nat.zero_le i)
    rw [hZero] at h
    exact ⟨hPos i,h.trans (by norm_num)⟩
  · intro i hi
    have hCut : (K : ℝ)*β (i+1) ≤ ε (β i)/2 := by
      have h := (le_div_iff₀ (show 0 < (2 : ℝ)*((K : ℝ)+1) by positivity)).1 (hStep i)
      nlinarith only [h,hPos (i+1)]
    refine ⟨hCut,fun m hm => ?_⟩
    have hLim : limits i ≤ m :=
      (le_sup (mem_range.mpr (Nat.lt_succ_of_le hi))).trans ((le_max_right _ _).trans hm)
    have hM : (2*(H : ℝ))/ε (β i) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hLim))
    have hNamed := (div_le_iff₀ (hε _ (hPos i))).1 hM
    exact ⟨(le_max_left _ _).trans hLim,by nlinarith only [hNamed]⟩

#print axioms scale_choose_ratio_schedule

end DLP.PaperC
