import ThreeBlockPlacementRectangularInput
import ThreeBlockReserveRelabelInput

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Read one current pair as a group sampling input in the common
label alphabet. The original mass and both degree lists remain
available for the physical placements after sampling. -/
theorem reserve_prepare_group_pair_at_cut {X Y L : Type*} [Fintype X] [Fintype Y] [Fintype L]
    (q n : ℕ) {η γ W δ : ℝ} (hW : 0 ≤ W)
    (hX : 0 < Fintype.card X) (hOrder : Fintype.card X ≤ Fintype.card Y)
    (hSizeX : η*n ≤ (Fintype.card X : ℝ)) (hSizeY : η*n ≤ (Fintype.card Y : ℝ))
    (hYLe : Fintype.card Y ≤ n) (hWidth : W ≤ δ*n) :
      ∀ (D : ReservePairLedger X Y L) (old : Finset (X × Y)) (hx hy : ℕ)
        (R B U C₀ Q α τ : ℝ),
        (∀ r c, D.live r c ↔ (r,c) ∉ old) →
        Fintype.card D.labels ≤ q →
        (∀ r, (placementPartners old Prod.snd Prod.fst r).card ≤ hx) →
        (∀ c, (placementPartners old Prod.fst Prod.snd c).card ≤ hy) →
        (hx : ℝ)/Fintype.card Y ≤ α → (hy : ℝ)/Fintype.card X ≤ α →
        (hx : ℝ)+hy ≤ U+Q*Fintype.card X → U ≤ C₀*R →
        0 ≤ U → 0 ≤ C₀ → 0 ≤ Q → 1 ≤ B → B*(W+1) ≤ R → 0 ≤ τ →
        (∀ l, D.base l < γ → R*Fintype.card X ≤ (D.mass l : ℝ)) →
        (∀ l, D.base l < τ ∨ γ ≤ D.base l) →
        (∃ l, γ ≤ D.base l) →
        (∀ r l, |(D.left r l : ℝ)-D.base l*Fintype.card Y| ≤ W) →
        (∀ c l, |(D.right c l : ℝ)-D.base l*Fintype.card X| ≤ W) →
        α+q*τ+q*W/Fintype.card X ≤ δ →
        2*α+(2*(q : ℝ)+2)*τ+Q/B+
          (W*C₀+(2*(q : ℝ)+2)*(2*W+W^2)+2+2*W)/Fintype.card X < 1 →
        ∃ (T : ReserveSparsePairInput X Y L) (read : T.labels → D.labels),
          T.Bounds n η γ δ ∧ T.old = old ∧
          (∀ l : T.labels, (read l).1 = l.1) ∧
          (∀ l : D.labels, l.1 ∈ T.labels ↔ γ ≤ D.base l) ∧
          List.Forall₂ (fun l (d : ReserveSparseDemand X Y) => d.total = D.mass l ∧
            (∀ r, d.left r = D.left r l) ∧ (∀ c, d.right c = D.right c l))
            (reserveSortedLabels (univ.filter (fun l => D.base l < γ)) D.mass) T.sparse ∧
          (∀ l : T.labels, T.mass l = D.mass (read l)) ∧
          (∀ r (l : T.labels), T.left r l = D.left r (read l)) ∧
          (∀ c (l : T.labels), T.right c l = D.right c (read l)) := by
  intro D old hx hy R B U C₀ Q α τ
    hLive hQ hHX hHY hRelX hRelY hSum hU hU₀ hC₀ hQ₀ hB hR hτ
    hMass hGap hDense hWidthX hWidthY hRepair hMargin
  obtain ⟨T,hOld,hKeep,hPart,hM,hL,hR',hRows,hCols⟩ :=
    reserve_prepare_rectangle_at_cut q hW hX hOrder D old hx hy R B U C₀ Q α τ
      hLive hQ hHX hHY hRelX hRelY hSum hU hU₀ hC₀ hQ₀ hB hR hτ
      hMass hGap hDense hWidthX hWidthY hRepair hMargin
  have hBase (l : T.labels) : T.base l = D.base l.1 := by
    simp only [ReserveSparsePairInput.base,ReservePairLedger.base,hM]
  have hBounds : T.Bounds n η γ δ :=
    ⟨hSizeX,hSizeY,hOrder.trans hYLe,hYLe,
      fun l => (hBase l).symm ▸ (hKeep l.1).mp l.2,hRows,hCols,
      fun r l => by rw [hL,hBase]; exact (hWidthX r l.1).trans hWidth,
      fun c l => by rw [hR',hBase]; exact (hWidthY c l.1).trans hWidth⟩
  let e : D.labels ↪ L := ⟨Subtype.val,Subtype.val_injective⟩
  let S := T.mapLabels e
  let read (l : S.labels) : D.labels := ((T.labels.equivMap e).symm l).1
  refine ⟨S,read,ReserveSparsePairInput.mapLabels_bounds e hBounds,hOld,?_,?_,hPart,
    fun l => hM ((T.labels.equivMap e).symm l),
    fun r l => hL r ((T.labels.equivMap e).symm l),
    fun c l => hR' c ((T.labels.equivMap e).symm l)⟩
  · intro l
    have h := congrArg Subtype.val ((T.labels.equivMap e).apply_symm_apply l)
    exact h
  · intro l
    change l.1 ∈ T.labels.map e ↔ _
    constructor
    · intro hl
      obtain ⟨k,hk,he⟩ := mem_map.mp hl
      have hkl : k = l := Subtype.ext he
      exact (hKeep l).mp (hkl ▸ hk)
    · intro hl
      exact mem_map.mpr ⟨l,(hKeep l).mpr hl,rfl⟩

#print axioms reserve_prepare_group_pair_at_cut

end

end DLP.PaperC
