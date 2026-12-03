import ThreeBlockPlacementRectangularAbundant
import ThreeBlockReserveSparseInput

namespace DLP.PaperC

open Finset
open scoped Classical

/-- First place the sparse labels of the original pair records, then
complete its abundant labels on exactly the available pairs. The
threshold on the smaller side permits arbitrary aspect ratios. -/
theorem reserve_realize_pair_from_rectangular_records (q : ℕ) {γ W : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1) (hW : 0 ≤ W) :
    ∃ δ > 0, ∃ m₀ : ℕ, ∀ {X Y L : Type*} [Fintype X] [Fintype Y] [Fintype L],
      m₀ ≤ Fintype.card X → Fintype.card X ≤ Fintype.card Y → Fintype.card L ≤ q →
      ∀ (T : ReserveSparsePairInput X Y L),
        (∀ l, γ ≤ T.base l) →
        (∀ r, ((placementPartners T.old Prod.snd Prod.fst r).card : ℝ) +
          (T.sparse.map (fun d => d.left r)).sum ≤ δ*Fintype.card Y) →
        (∀ c, ((placementPartners T.old Prod.fst Prod.snd c).card : ℝ) +
          (T.sparse.map (fun d => d.right c)).sum ≤ δ*Fintype.card X) →
        (∀ r l, |(T.left r l : ℝ)-T.base l*Fintype.card Y| ≤ W) →
        (∀ c l, |(T.right c l : ℝ)-T.base l*Fintype.card X| ≤ W) →
        ∃ (pieces : List (Finset (X × Y))) (D : ReservePairLedger X Y L)
          (A : X → Y → Option D.labels), T.Realizes pieces D ∧
          (∀ r c, (A r c).isSome ↔ (r,c) ∉ T.old ∪ reserveSparseUnion pieces) ∧
          (∀ c l, reserveColumnCount A c l = D.right c l) ∧
          (∀ r l, reserveRowCount A r l = D.left r l) := by
  let lowerProb := (γ/2)^q
  let c := ((q : ℝ)+1)^2
  let δ := lowerProb/(64*c)
  have hp : 0 < lowerProb := pow_pos (by linarith only [hγ.1]) _
  have hp₁ : lowerProb ≤ 1 := pow_le_one₀ (by linarith only [hγ.1])
    (by linarith only [hγ.2])
  have hc : 0 < c := by dsimp [c]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hOne : 1 ≤ c := by dsimp [c]; nlinarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q : ℝ)]
  have hQ : (q : ℝ) ≤ c := by dsimp [c]; nlinarith only [Nat.cast_nonneg (α := ℝ) q, sq_nonneg (q : ℝ)]
  have hCross : ((q : ℝ)+1)*q ≤ c := by
    dsimp [c]
    nlinarith only [Nat.cast_nonneg (α := ℝ) q]
  have hScaled : c*δ = lowerProb/64 := by
    dsimp [δ]
    field_simp [hc.ne']
  have hError : δ ≤ lowerProb/4 := by
    have hh := mul_le_mul_of_nonneg_right hOne hδ.le
    linarith only [hh,hScaled,hp]
  have hHalf : δ ≤ 1/2 := by linarith only [hError,hp₁]
  have hUnion : (q : ℝ)*δ ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_right hQ hδ.le
    linarith only [hh,hScaled,hp₁]
  have hRepair : ((q : ℝ)+1)*q*(7*δ) < lowerProb/4 := by
    have hh := mul_le_mul_of_nonneg_right hCross hδ.le
    nlinarith only [hh,hScaled,hp]
  obtain ⟨N,hN⟩ := reserve_label_abundant_rectangle q hγ hδ hHalf hUnion hError hRepair
  let m₀ := max N (max ⌈W/δ⌉₊ ⌈2*(W+q)/γ⌉₊) + 1
  refine ⟨δ,hδ,m₀,?_⟩
  intro X Y L _ _ _ hm hOrder hq T hBase hRows hCols hWidthX hWidthY
  have hN₀ : N ≤ m₀ := (le_max_left _ _).trans (Nat.le_succ _)
  have hPositive : 0 < Fintype.card X := (Nat.succ_pos _).trans_le hm
  have hCeilX : ⌈W/δ⌉₊ ≤ m₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hCeilS : ⌈2*(W+q)/γ⌉₊ ≤ m₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_succ _)
  have hW₀ : W ≤ δ*(Fintype.card X : ℝ) := by
    have hh : W/δ ≤ (Fintype.card X : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hCeilX.trans hm))
    simpa [mul_comm] using (div_le_iff₀ hδ).1 hh
  have hSlack : W+q ≤ γ*(Fintype.card X : ℝ)/2 := by
    have hh : 2*(W+q)/γ ≤ (Fintype.card X : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hCeilS.trans hm))
    have hh' := (div_le_iff₀ hγ.1).1 hh
    linarith only [hh', mul_comm (Fintype.card X : ℝ) γ]
  have hWlarge : W ≤ δ*(Fintype.card Y : ℝ) :=
    hW₀.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hOrder) hδ.le)
  have hBounds : T.Bounds (Fintype.card Y) 0 γ δ :=
    ⟨by simp,by simp,hOrder,le_rfl,hBase,hRows,hCols,
      fun r l => (hWidthX r l).trans hWlarge,fun c l => (hWidthY c l).trans hWlarge⟩
  obtain ⟨pieces,D,hReal,hNum⟩ := T.place _ hBounds
  obtain ⟨e,_,hLeft,hRight⟩ := hReal.records
  have hBase' (l : D.labels) : D.base l = T.base ⟨l.1,e ▸ l.2⟩ := by
    obtain ⟨e',hMass,_,_⟩ := hReal.records
    have hm' := hMass l
    simp only [ReservePairLedger.base,ReserveSparsePairInput.base,hm']
  obtain ⟨A,hA,hCols',hRows'⟩ :=
    hN (hN₀.trans (hm.trans hOrder)) hOrder hPositive D W hq hW hW₀ hSlack hNum.abundant
      hNum.leftHoles hNum.rightHoles
      (fun r l => by rw [hLeft,hBase']; exact hWidthX _ _)
      (fun c l => by rw [hRight,hBase']; exact hWidthY _ _)
  refine ⟨pieces,D,A,hReal,?_,hCols',hRows'⟩
  intro r c
  rw [hA r c,mem_union]
  simpa only [mem_union] using hReal.available r c

#print axioms reserve_realize_pair_from_rectangular_records

end DLP.PaperC
