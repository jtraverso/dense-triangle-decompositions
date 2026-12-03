import ThreeBlockPlacementScaleBulk
import ThreeBlockScaleEstimates

namespace DLP.PaperC

open Finset
open scoped Classical DLP.PaperC

noncomputable section

variable {V C J : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J] {cell : V → C}

/-- Convert bounds in units of the smallest cell to bounds in units
of the actual order of the current scale. -/
theorem placement_current_scale_geometry (current : Finset C) (hCurrent : current.Nonempty)
    (demand : J → PlacementDemand cell) (bulk : J → Prop) {K Λ m θ : ℝ}
    (hK : 0 < K) (hΛ : 0 < Λ) (hm : 0 < m) (hθ : 0 ≤ θ)
    (hCount : (current.card : ℝ) ≤ K)
    (hSize : ∀ x ∈ current, m ≤ (Fintype.card (ReserveFibre cell x) : ℝ) ∧
      (Fintype.card (ReserveFibre cell x) : ℝ) ≤ Λ*m)
    (hInside : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)
    (hMass : ∀ i, bulk i → θ*m^2 ≤ ((demand i).count : ℝ)) :
    let n := Fintype.card (PlacementScaleVertex cell current)
    0 < n ∧ (n : ℝ) ≤ (K*Λ)*m ∧
      (∀ x : PlacementScaleCell current, (1/(K*Λ))*n ≤ (Fintype.card (ReserveFibre cell x.1) : ℝ)) ∧
      (∀ i, bulk i → (θ/(K*Λ)^2)*(n : ℝ)^2 ≤ ((demand i).count : ℝ)) ∧
      (∀ x y, SupportsPair (placementBulkFaces demand bulk) x y →
        min 1 (θ/Λ^2) ≤ placementBulkDensity demand bulk x y) := by
  intro n
  obtain ⟨c,hc⟩ := hCurrent
  have hn : 0 < n := (Nat.cast_pos.mp (hm.trans_le (hSize c hc).1)).trans_le
    (placement_scale_fibre_card_le (cell := cell) current ⟨c,hc⟩)
  have hOrder : (n : ℝ) ≤ (K*Λ)*m := by
    calc
      _ = ∑ x : PlacementScaleCell current, (Fintype.card (ReserveFibre cell x.1) : ℝ) := by
        dsimp only [n,PlacementScaleVertex]
        rw [Fintype.card_sigma,Nat.cast_sum]
      _ ≤ ∑ _x : PlacementScaleCell current, Λ*m := sum_le_sum (fun x _ => (hSize x.1 x.2).2)
      _ = (current.card : ℝ)*(Λ*m) := by simp [Fintype.card_coe]
      _ ≤ (K*Λ)*m := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hCount (mul_nonneg hΛ.le hm.le)
  have hFraction (x : PlacementScaleCell current) :
      (1/(K*Λ))*n ≤ (Fintype.card (ReserveFibre cell x.1) : ℝ) :=
    (reserve_scale_normalization hK hΛ (Nat.cast_pos.mpr hn) (hSize x.1 x.2).1
      (Nat.cast_le.mpr (placement_scale_fibre_card_le (cell := cell) current x)) hOrder
      (θ := 0) (p := 0) le_rfl (by simp)).1
  have hLower (i : J) (hi : bulk i) : (θ/(K*Λ)^2)*(n : ℝ)^2 ≤ ((demand i).count : ℝ) :=
    (reserve_scale_normalization hK hΛ (Nat.cast_pos.mpr hn) (hSize c hc).1
      (Nat.cast_le.mpr (placement_scale_fibre_card_le (cell := cell) current ⟨c,hc⟩)) hOrder hθ (hMass i hi)).2.2
  refine ⟨hn,hOrder,hFraction,hLower,?_⟩
  intro x y hs
  obtain ⟨_,i,hi,hb⟩ := (placement_bulk_supports_pair demand bulk x y).mp hs
  obtain ⟨hx,hy⟩ := (placement_mem_pair_types _ _ _ _).mp hi
  obtain ⟨hx₁,hx₂⟩ := hSize x (hInside i hb _ hx)
  obtain ⟨hy₁,hy₂⟩ := hSize y (hInside i hb _ hy)
  have hPairMass : (demand i).count ≤ placementBulkPairMass demand bulk x y :=
    single_le_sum (f := fun j => (demand j).count) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hi,hb⟩)
  unfold placementBulkDensity
  rw [reserve_cell_card x,reserve_cell_card y]
  exact (min_le_right _ _).trans
    (reserve_scale_pair_density hm hΛ (hm.trans_le hx₁) (hm.trans_le hy₁) hx₂ hy₂ hθ (hMass i hb)
      (Nat.cast_le.mpr hPairMass))

#print axioms placement_current_scale_geometry

end

end DLP.PaperC
