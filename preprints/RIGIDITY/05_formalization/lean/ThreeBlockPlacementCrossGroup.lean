import ThreeBlockPlacementCrossHandoff
import ThreeBlockPlacementStarPhase

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

set_option maxHeartbeats 1500000 in
/-- After the fixed rows have been placed, prepare all current–later
pairs for the star phase with a single choice of scale parameters. -/
theorem placement_cross_partitions_after_fixed (q : ℕ) {W F₀ K : ℝ}
    (hq : 0 < q) (hW : 0 ≤ W) (hF₀ : 0 ≤ F₀) (hK : 0 ≤ K) :
    ∃ B₀ ≥ 1, ∀ B ≥ B₀, ∃ ε₀ > 0, ∃ m₀ : ℕ,
      ∀ {V C I J : Type} [Fintype V] [Fintype J] {cell : V → C},
        ∀ (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
          (active current : Finset C) (demand : J → PlacementDemand cell) (bulk : J → Prop)
          (ids : List J) (hIds : ids.Nodup) (D : Finset (Finset V)) (E ε : ℝ),
          let fixed := D.biUnion triEdges
          let R := B*(E+F₀+W+1)
          let M := ((univ : Finset V).filter (fun v => cell v ∈ current)).card
          let H₀ := E+F₀+q*(R+W)
          let pairs := current ×ˢ (active \ current)
          let remaining (i : {i // i ∉ ids}) := demand i.1
          0 ≤ E → 0 ≤ ε → ε ≤ ε₀ → Fintype.card J ≤ q →
          IsDecomposition H F fixed D → Disjoint fixed used →
          (∀ u y, placementDirectedDegree cell (edges H \ used) u y = ∑ i, (demand i).directedLoad u y) →
          (∀ u y, placementDirectedDegree cell fixed u y = placementLoadSum (ids.map demand) u y) →
          (∀ i ∈ ids, (demand i).y ∈ current ∧ (demand i).z ∈ current) →
          (∀ i, (demand i).Allows H F) →
          (∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z)) →
          (∀ i, bulk i → ∀ z, (demand i).Contains z → z ∈ current) →
          (∀ x ∈ current, m₀ ≤ Fintype.card (ReserveFibre cell x) ∧
            E ≤ ε*Fintype.card (ReserveFibre cell x) ∧
            (M : ℝ) ≤ K*Fintype.card (ReserveFibre cell x)) →
          (∀ x y, x ∈ current → y ∈ active → y ∉ current →
            Fintype.card (ReserveFibre cell x) ≤ Fintype.card (ReserveFibre cell y)) →
          (∀ y ∈ active, y ∉ current → (M : ℝ) ≤ ε*Fintype.card (ReserveFibre cell y)) →
          (∀ x y, x ∈ current → y ∈ active → y ∉ current → ∀ u z,
            ((cell u = x ∧ z = y) ∨ (cell u = y ∧ z = x)) →
            (placementDirectedDegree cell used u z : ℝ) ≤ H₀) →
          (∀ x y, x ∈ current → y ∈ active → y ∉ current → ∀ u z,
            ((cell u = x ∧ z = y) ∨ (cell u = y ∧ z = x)) →
            (placementDirectedDegree cell fixed u z : ℝ) ≤
              (Fintype.card (ReserveFibre cell x) : ℝ)*M/Fintype.card (ReserveFibre cell (cell u))+q*W) →
          (∀ p : pairs, ∀ i ∈ placementPairTypes remaining p.1.1 p.1.2,
            R*Fintype.card (ReserveFibre cell p.1.1) ≤ (remaining i).count) →
          (∀ i u, (demand i).Contains (cell u) →
            |((demand i).degree u : ℝ)-(demand i).count/Fintype.card (ReserveFibre cell (cell u))| ≤ W) →
          (∀ u y, placementDirectedDegree cell (edges H \ (used ∪ fixed)) u y =
            ∑ i, (remaining i).directedLoad u y) ∧
          (∀ u y, cell u ∉ current → y ∉ current →
            placementDirectedDegree cell (used ∪ fixed) u y = placementDirectedDegree cell used u y) ∧
          Nonempty (∀ p : pairs, PlacementPairPartition remaining (placementReserveKind (fun i => bulk i.1))
            (edges H \ (used ∪ fixed)) p.1.1 p.1.2) := by
  obtain ⟨B₀,hB₀,hCut⟩ := placement_realize_cross_pair_from_records q hq hW hF₀ hK
  refine ⟨B₀,hB₀,?_⟩
  intro B hB
  obtain ⟨ε₀,hε₀,m₀,hRealize⟩ := hCut B hB
  refine ⟨ε₀,hε₀,max 1 m₀,?_⟩
  intro V C I J _ _ cell H F used active current demand bulk ids hIds D E ε fixed R M H₀ pairs remaining
    hE hε hε' hJ hD hFree hLoad hFixed hRoles hAllow hNonempty hBulk hSize hOrder hLater hOld hProfile hHigh hWidth
  have hLedger := placement_residual_after_ids H F used demand ids hIds D hD hFree hLoad hFixed
  have hOpposite := placement_fixed_opposite_loss current demand ids used D hFree hFixed hRoles
  refine ⟨hLedger,hOpposite,?_⟩
  refine ⟨fun p => Classical.choice ?_⟩
  have hx : p.1.1 ∈ current := (mem_product.mp p.2).1
  obtain ⟨hy,hNot⟩ := mem_sdiff.mp (mem_product.mp p.2).2
  have hne : p.1.1 ≠ p.1.2 := fun he => hNot (he ▸ hx)
  obtain ⟨hMin,hEarly,hSum⟩ := hSize _ hx
  obtain ⟨hLeft,hRight⟩ := placement_cross_holes_after_fixed current used fixed hFree p.1.1 p.1.2 q
    (fun u => hOld _ _ hx hy hNot u.1 _ (Or.inl ⟨u.2,rfl⟩))
    (fun v => hOld _ _ hx hy hNot v.1 _ (Or.inr ⟨v.2,rfl⟩))
    (hProfile _ _ hx hy hNot)
  have hJ' : Fintype.card {i // i ∉ ids} ≤ q :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hJ
  have hWidth' (i : {i // i ∉ ids}) (z : C) (u : ReserveFibre cell z) (hz : (remaining i).Contains z) :
      |((remaining i).degree u.1 : ℝ)-(remaining i).count/Fintype.card (ReserveFibre cell z)| ≤ W := by
    have h := hWidth i.1 u.1 (u.2.symm ▸ hz)
    simpa only [u.2,remaining] using h
  exact hRealize H F (used ∪ fixed) remaining (fun i => bulk i.1) p.1.1 p.1.2 hne E ε M
    ((le_max_right _ _).trans hMin) ((le_max_left _ _).trans hMin) (hOrder _ _ hx hy hNot) hJ'
    (fun i => hAllow i.1) (fun i => hNonempty i.1) hLedger
    (fun i hi hb => hNot (hBulk i.1 hb _ ((placement_mem_pair_types _ _ _ _).mp hi).2))
    hE hε hε' (Nat.cast_nonneg _) hEarly (hLater _ hy hNot) hSum hLeft hRight (hHigh p)
    (fun i hi u => hWidth' i _ u ((placement_mem_pair_types _ _ _ _).mp hi).1)
    (fun i hi v => hWidth' i _ v ((placement_mem_pair_types _ _ _ _).mp hi).2)

#print axioms placement_cross_partitions_after_fixed

end

end DLP.PaperC
