import ThreeBlockPlacementRectangularPairs
import ThreeBlockPlacementRectangularInput

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Realize a rectangular pair from its unpartitioned ledger and a
density gap. The sparse switch margins and the post-sparse hole
bounds are consequences of the normalized bounds before placement. -/
theorem reserve_realize_rectangle_at_cut (q : ℕ) {γ W : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1) (hW : 0 ≤ W) :
    ∃ δ > 0, ∃ m₀ : ℕ, ∀ {X Y L : Type*} [Fintype X] [Fintype Y] [Fintype L],
      m₀ ≤ Fintype.card X → 0 < Fintype.card X → Fintype.card X ≤ Fintype.card Y →
      ∀ (D : ReservePairLedger X Y L) (old : Finset (X × Y)) (hx hy : ℕ)
        (R B U C₀ Q α τ : ℝ),
        (∀ r c, D.live r c ↔ (r,c) ∉ old) →
        Fintype.card D.labels ≤ q →
        (∀ r, (placementPartners old Prod.snd Prod.fst r).card ≤ hx) →
        (∀ c, (placementPartners old Prod.fst Prod.snd c).card ≤ hy) →
        (hx : ℝ)/Fintype.card Y ≤ α → (hy : ℝ)/Fintype.card X ≤ α →
        (hx : ℝ)+hy ≤ U+Q*Fintype.card X → U ≤ C₀*R →
        0 ≤ U → 0 ≤ C₀ → 0 ≤ Q → 1 ≤ B → B*(W+1) ≤ R → 0 ≤ τ →
        (∀ l, R*Fintype.card X ≤ (D.mass l : ℝ)) →
        (∀ l, D.base l < τ ∨ γ ≤ D.base l) →
        (∃ l, γ ≤ D.base l) →
        (∀ r l, |(D.left r l : ℝ)-D.base l*Fintype.card Y| ≤ W) →
        (∀ c l, |(D.right c l : ℝ)-D.base l*Fintype.card X| ≤ W) →
        α+q*τ+q*W/Fintype.card X ≤ δ →
        2*α+(2*(q : ℝ)+2)*τ+Q/B+
          (W*C₀+(2*(q : ℝ)+2)*(2*W+W^2)+2+2*W)/Fintype.card X < 1 →
        ∃ (pieces : List (Finset (X × Y))) (E : ReservePairLedger X Y D.labels)
          (A : X → Y → Option E.labels),
          List.Forall₂ (fun l P => P.card = D.mass l ∧
            (∀ r, (placementPartners P Prod.snd Prod.fst r).card = D.left r l) ∧
            (∀ c, (placementPartners P Prod.fst Prod.snd c).card = D.right c l))
            (reserveSortedLabels (univ.filter (fun l => D.base l < γ)) D.mass) pieces ∧
          pieces.Pairwise Disjoint ∧ (∀ P ∈ pieces, Disjoint P old) ∧
          (∀ l, l ∈ E.labels ↔ γ ≤ D.base l) ∧
          (∀ r c, (A r c).isSome ↔ (r,c) ∉ old ∪ reserveSparseUnion pieces) ∧
          (∀ l : E.labels, E.mass l = D.mass l.1) ∧
          (∀ r (l : E.labels), reserveRowCount A r l = D.left r l.1) ∧
          (∀ c (l : E.labels), reserveColumnCount A c l = D.right c l.1) := by
  obtain ⟨δ,hδ,m₀,hRealize⟩ := reserve_realize_pair_from_rectangular_records q hγ hW
  refine ⟨δ,hδ,m₀,?_⟩
  intro X Y L _ _ _ hThreshold hX hOrder D old hx hy R B U C₀ Q α τ
    hLive hQ hHX hHY hRelX hRelY hSum hU hU₀ hC₀ hQ₀ hB hR hτ hMass hGap hDense
    hWidthX hWidthY hRepair hMargin
  obtain ⟨T,hOld,hKeep,hPart,hTMass,hTLeft,hTRight,hRows,hCols⟩ :=
    reserve_prepare_rectangle_at_cut q hW hX hOrder D old hx hy R B U C₀ Q α τ
      hLive hQ hHX hHY hRelX hRelY hSum hU hU₀ hC₀ hQ₀ hB hR hτ
      (fun l _ => hMass l) hGap hDense hWidthX hWidthY hRepair hMargin
  have hAb (l : T.labels) : γ ≤ T.base l := by
    unfold ReserveSparsePairInput.base
    rw [hTMass]
    exact (hKeep l.1).mp l.2
  obtain ⟨pieces,E,A,hReal,hSupport,hCol,hRow⟩ :=
    hRealize hThreshold hOrder hQ T hAb hRows hCols
      (fun r l => by rw [hTLeft,ReserveSparsePairInput.base,hTMass]; exact hWidthX r l.1)
      (fun c l => by rw [hTRight,ReserveSparsePairInput.base,hTMass]; exact hWidthY c l.1)
  obtain ⟨hEq,hMass',hLeft',hRight'⟩ := hReal.records
  refine ⟨pieces,E,A,reserve_join_sparse_records D hPart hReal.realizes,hReal.disjoint,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hOld] using hReal.avoids
  · intro l
    rw [hEq]
    exact hKeep l
  · simpa only [hOld] using hSupport
  · intro l
    exact (hMass' l).trans (hTMass _)
  · intro r l
    exact (hRow r l).trans (congrArg (fun n : ℕ => (n : ℤ)) ((hLeft' r l).trans (hTLeft r _)))
  · intro c l
    exact (hCol c l).trans (congrArg (fun n : ℕ => (n : ℤ)) ((hRight' c l).trans (hTRight c _)))

#print axioms reserve_realize_rectangle_at_cut

end

end DLP.PaperC
