import ThreeBlockPlacementCrossHoles
import ThreeBlockPlacementRectangularUniform
import ThreeBlockPlacementRectangularAssembly

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Label the available current–later pair with the high one-current
types. The smaller cell controls the size threshold, while the two
directed hole bounds retain the ratio of its order to the later order. -/
theorem placement_realize_current_later_pair (q : ℕ) {W F K : ℝ}
    (hq : 0 < q) (hW : 0 ≤ W) (hF : 0 ≤ F) (hK : 0 ≤ K) :
    ∃ B₀ ≥ 1, ∀ B ≥ B₀, ∃ ε₀ > 0, ∃ m₀ : ℕ,
      ∀ {X Y L : Type*} [Fintype X] [Fintype Y] [Fintype L],
      m₀ ≤ Fintype.card X → 0 < Fintype.card X → Fintype.card X ≤ Fintype.card Y →
      ∀ (D : ReservePairLedger X Y L) (old : Finset (X × Y)) (E ε M : ℝ),
        0 ≤ E → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ M →
        (∀ r c, D.live r c ↔ (r,c) ∉ old) →
        Fintype.card D.labels ≤ q →
        E ≤ ε*Fintype.card X → M ≤ ε*Fintype.card Y → M ≤ K*Fintype.card X →
        let R := B*(E+F+W+1)
        let H := E+F+q*(R+W)
        (∀ r, ((placementPartners old Prod.snd Prod.fst r).card : ℝ) ≤ H+M+q*W) →
        (∀ c, ((placementPartners old Prod.fst Prod.snd c).card : ℝ) ≤
          H+(Fintype.card X : ℝ)*M/Fintype.card Y+q*W) →
        (∀ l, R*Fintype.card X ≤ (D.mass l : ℝ)) →
        (∀ r l, |(D.left r l : ℝ)-D.base l*Fintype.card Y| ≤ W) →
        (∀ c l, |(D.right c l : ℝ)-D.base l*Fintype.card X| ≤ W) →
        ∃ part : D.labels → Finset (X × Y),
          Pairwise (fun l l' => Disjoint (part l) (part l')) ∧
          (∀ e, e ∉ old ↔ ∃ l, e ∈ part l) ∧
          ∀ l, (part l).card = D.mass l ∧
            (∀ r, (placementPartners (part l) Prod.snd Prod.fst r).card = D.left r l) ∧
            (∀ c, (placementPartners (part l) Prod.fst Prod.snd c).card = D.right c l) := by
  obtain ⟨B₀,hB₀,α,hα,mLabel,hLabel⟩ :=
    reserve_realize_rectangle_uniform q (C₀ := 2+6*(q : ℝ)) (Q := 2*K) hq hW (by positivity) (by positivity)
  refine ⟨B₀,hB₀,?_⟩
  intro B hB
  have hB₁ : 1 ≤ B := hB₀.trans hB
  have hB₂ : 0 ≤ B := zero_le_one.trans hB₁
  obtain ⟨ε₀,hε₀,mHole,_,hHoles⟩ :=
    placement_current_later_hole_caps hW hF (Nat.cast_nonneg q) hB₁ hα
  refine ⟨ε₀,hε₀,max mLabel ⌈mHole⌉₊,?_⟩
  intro X Y L _ _ _ hSize hX hXY D old E ε M hE hε hε' hM
    hLive hCount hEarly hLater hGroup R H hLeft hRight hMass hWidthX hWidthY
  have hSize₁ := (le_max_left mLabel ⌈mHole⌉₊).trans hSize
  have hSize₂ : mHole ≤ (Fintype.card X : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hSize))
  let U := 2*H+2*q*W
  have hU : 0 ≤ U := by dsimp [U,H,R]; positivity
  have hR : B*(W+1) ≤ R := mul_le_mul_of_nonneg_left (by linarith only [hE,hF])
    hB₂
  obtain ⟨hx,hy,hx',hy',hRelX,hRelY,hSum,hBudget⟩ := hHoles
    (fun r => (placementPartners old Prod.snd Prod.fst r).card)
    (fun c => (placementPartners old Prod.fst Prod.snd c).card)
    E ε (Fintype.card X) (Fintype.card Y) M K hE hM hε hε' hSize₂ (Nat.cast_le.mpr hXY)
    hEarly hLater hGroup hLeft hRight
  obtain ⟨γ,_,pieces,A₀,A,hSparse,hSep,hOld,hDense,hSupport,_,hRow,hCol⟩ :=
    hLabel B hB hSize₁ hX hXY D old hx hy R U hLive hCount hx' hy' hRelX hRelY
      hSum hBudget hU hR hMass hWidthX hWidthY
  exact reserve_merge_rectangular_labels D old γ pieces A₀ A
    hSparse hSep hOld hDense hSupport hRow hCol

#print axioms placement_realize_current_later_pair

end

end DLP.PaperC
