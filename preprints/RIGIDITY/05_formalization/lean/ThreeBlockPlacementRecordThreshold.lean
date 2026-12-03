import ThreeBlockPlacementSufficiency
import ThreeBlockPlacementScaleBudgetSchedule

namespace DLP.PaperC

open Finset
open scoped Classical

variable {C : Type} [Fintype C] [LinearOrder C]

theorem placement_records_at_mono {K q W H b b' L L' : ℕ} (hL : L ≤ L')
    (h : PlacementRecordsAt (C := C) K q W H b b' L) :
    PlacementRecordsAt (C := C) K q W H b b' L' := by
  unfold PlacementRecordsAt at h ⊢
  intro V I _ cell G F kept named types tiny size hKept hK hH hDisj hMinimum hOrder hSingleton
    hSort hLen hAllows hSupport hCounts hTiny hSep hWidth hLedger
  exact h G F kept named types tiny hKept hK hH hDisj (fun x hx => hL.trans (hMinimum x hx))
    hOrder hSingleton hSort hLen hAllows hSupport hCounts hTiny hSep hWidth hLedger

/-- Fix one order bound for all absolute count gaps, before seeing
any vertex sizes, alignment, or triangle counts. -/
theorem placement_choose_record_threshold (K q H : ℕ) (W : ℕ → ℕ) (hK : 0 < K) (hq : 0 < q) :
    ∃ (a : ℕ → ℕ) (L : ℕ), 2 ≤ L ∧ a 0 = 2 ∧ StrictMono a ∧
      (∀ values : Finset ℕ, values.card ≤ q →
        ∃ i ≤ q, ∀ p ∈ values, p < a i ∨ a (i+1) ≤ p) ∧
      ∀ i ≤ q, PlacementRecordsAt (C := C) K q (W (a i)) H (a i) (a (i+1)) L := by
  obtain ⟨a,A,hZero,hMono,hBudget,hGap⟩ := placement_choose_joint_count_schedule q H W
  have hEach (i : ℕ) : ∃ L : ℕ, 2 ≤ L ∧ PlacementRecordsAt (C := C) K q (W (a i)) H (a i) (a (i+1)) L := by
    obtain ⟨hA,hInit,m,b₀,δ,ε,_,hb,hδ,hε,hb',hCosts⟩ := hBudget i
    exact placement_sufficiency_of_records (C := C) K q (W (a i)) H (A (a i)) (a i) (a (i+1))
      hK hq hA hInit hb hb' hδ hε hCosts
  choose order hOrder hAdmit using hEach
  let L := (range (q+1)).sup order
  have hL (i : ℕ) (hi : i ≤ q) : order i ≤ L :=
    le_sup (f := order) (mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨a,L,(hOrder 0).trans (hL 0 (Nat.zero_le _)),hZero,hMono,hGap,?_⟩
  intro i hi
  have old : PlacementRecordsAt (C := C) K q (W (a i)) H (a i) (a (i+1)) (order i) :=
    @hAdmit i
  exact @placement_records_at_mono C _ _ K q (W (a i)) H (a i) (a (i+1)) (order i) L (hL i hi) old

#print axioms placement_choose_record_threshold

end DLP.PaperC
