import ThreeBlockPlacementStagePairs
import ThreeBlockPlacementPrepareCurrentGroup
import ThreeBlockPlacementPreparedReserveCompletion

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {C J : Type} [Fintype C] [LinearOrder C] [Fintype J]

set_option maxHeartbeats 1800000 in
/-- Complete the internal reserve from the post-placement records.
The same cut and sample also supply the ambient pair partitions for
the fixed-row crossings. -/
theorem placement_complete_current_reserve_from_records (q : ℕ) (hq : 0 < q)
    (current : Finset C) (Fₛ : Set (Multiset (PlacementScaleCell current)))
    {η γReserve θ W F₀ B : ℝ} (hη : 0 < η ∧ η ≤ 1) (hγReserve : 0 < γReserve ∧ γReserve ≤ 1)
    (hθ : 0 < θ) (hW : 0 ≤ W) (hF₀ : 0 ≤ F₀)
    (hB : (16*(q : ℝ)+1)*((q : ℝ)*W+1) ≤ B) :
    ∃ ε₀ > 0, ∃ τ₀ > 0, ∃ m₀ > 0, ∃ N₀ : ℕ,
      ∀ {V I : Type} [Fintype V] {cell : V → C},
        Fintype.card J ≤ q →
        let n := Fintype.card (PlacementScaleVertex cell current)
        0 < n → N₀ ≤ n →
        (∀ x : PlacementScaleCell current, η*n ≤ (Fintype.card (ReserveFibre cell x.1) : ℝ)) →
        ∀ (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
          (demand : J → PlacementDemand cell) (bulk : J → Prop)
          (hInside : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)
          (E ε τ m : ℝ),
          let pairs := placementCurrentPairs current demand
          let R := B*(E+F₀+W+1)
          let L := E+F₀+q*(R+τ*m+W)
          (∀ u x, placementDirectedDegree cell (edges H \ used) u x =
            ∑ i, (demand i).directedLoad u x) →
          placementBulkFaces (placementScaleBulkDemand demand bulk current hInside) (fun _ => True) = Fₛ →
          (∀ i, (demand i).Allows H F) →
          (∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z)) →
          (∀ i, bulk i → θ*(n : ℝ)^2 ≤ (demand i).count) →
          (∀ x y, SupportsPair (placementBulkFaces demand bulk) x y →
            γReserve ≤ placementBulkDensity demand bulk x y) →
          0 ≤ E → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ τ → τ ≤ τ₀ → m₀ ≤ m → E ≤ ε*m →
          (∀ x ∈ current, m ≤ (Fintype.card (ReserveFibre cell x) : ℝ)) →
          (∀ x y, x ∈ current → y ∈ current → x < y →
            Fintype.card (ReserveFibre cell x) ≤ Fintype.card (ReserveFibre cell y)) →
          (∀ u x, cell u ∈ current → x ∈ current → (placementDirectedDegree cell used u x : ℝ) ≤ L) →
          (∀ p : pairs, ∀ i ∈ placementPairTypes demand p.1.1 p.1.2, ¬ bulk i →
            R*Fintype.card (ReserveFibre cell p.1.1) ≤ (demand i).count) →
          (∀ i u, (demand i).Contains (cell u) →
            |((demand i).degree u : ℝ)-(demand i).count/Fintype.card (ReserveFibre cell (cell u))| ≤ W) →
          ∃ (parts : ∀ p : pairs, PlacementPairPartition demand (placementReserveKind bulk)
              (edges H \ used) p.1.1 p.1.2)
            (reserve : Finset (Sym2 V)) (D : Finset (Finset V)),
            IsDecomposition H F reserve D ∧ reserve ⊆ placementWithin cell current (edges H \ used) ∧
            (∀ u y, placementDirectedDegree cell reserve u y =
              ∑ i ∈ univ.filter bulk, (demand i).directedLoad u y) ∧
            (∀ spent : Finset (Sym2 V), (∀ p : pairs, Disjoint spent (placementFibreEdges ((parts p).part none)
              (fun he => ((placement_mem_current_pairs current demand _ _).mp p.2).2.1.ne he))) →
                Disjoint spent reserve) := by
  let γMax := min γReserve (1/(2*(q : ℝ)))
  have hMax : 0 < γMax := lt_min hγReserve.1 (by have h : (0 : ℝ) < q := Nat.cast_pos.mpr hq; positivity)
  have hMaxReserve : γMax ≤ γReserve := min_le_left _ _
  have hMaxCap : γMax ≤ 1/(2*(q : ℝ)) := min_le_right _ _
  let cuts := {γ : ℝ // 0 < γ ∧ γ ≤ γMax}
  have hAtCut (γ : cuts) := placement_complete_prepared_reserve (J := J)
    current Fₛ hη γ.2.1 ⟨γ.2.2.trans hMaxReserve,hγReserve.2⟩ hθ
  choose width hWidthPos order hComplete using hAtCut
  let δ (γ : ℝ) := if h : 0 < γ ∧ γ ≤ γMax then width ⟨γ,h⟩ else 1
  let sampleN (γ : ℝ) := if h : 0 < γ ∧ γ ≤ γMax then order ⟨γ,h⟩ else 0
  have hδ (x : ℝ) (hx : 0 < x) (hMax' : x ≤ γMax) : 0 < δ x := by
    simpa only [δ,dite_eq_left (show 0 < x ∧ x ≤ γMax from ⟨hx,hMax'⟩)] using hWidthPos ⟨x,⟨hx,hMax'⟩⟩
  obtain ⟨ε₀,hε₀,τ₀,hτ₀,m₀,hm₀,N₀,hPrepare⟩ := placement_prepare_current_group.{0,0,0,0}
    q (current.card*current.card) hq (η := η) hW hF₀ hB hMax hMaxCap δ sampleN hδ
  refine ⟨ε₀,hε₀,τ₀,hτ₀,m₀,hm₀,N₀,?_⟩
  intro V I _ cell hJ n hn hN hFraction H F used demand bulk hInside E ε τ m pairs R L
    hLoad hFaces hAllow hNonempty hLower hDense hE hε hε' hτ hτ' hm hEarlier hCell hSizeOrder hHoles hHigh hWidth
  have hMem (p : pairs) := (placement_mem_current_pairs current demand p.1.1 p.1.2).mp p.2
  have ordered (p : C × C) (hp : p ∈ pairs) : p.1 < p.2 := (hMem ⟨p,hp⟩).2.1
  have hTypes (p : pairs) := (hMem p).2.2
  have hCard : pairs.card ≤ current.card*current.card := by
    rw [← card_product]
    exact card_le_card (filter_subset _ _)
  have hReserve (p : pairs) := placement_reserve_bulk_base demand bulk (edges H \ used)
    p.1.1 p.1.2 (ordered _ p.2).ne (hTypes p) hLoad
  obtain ⟨γ,hγ,hγMax,hOrder,hReady⟩ := hPrepare hJ n hN H F used demand bulk pairs ordered
    hTypes hLoad E ε τ m hCard hAllow hNonempty hE hε hε' hτ hτ' hm hEarlier (by
      intro p
      obtain ⟨⟨hx,hy⟩,hlt,_⟩ := hMem p
      exact ⟨hCell _ hx,hSizeOrder _ _ hx hy hlt,hFraction ⟨_,hx⟩,hFraction ⟨_,hy⟩,
        placement_scale_fibre_card_le (cell := cell) current ⟨_,hy⟩⟩)
    (fun p => ⟨fun u => hHoles _ _ (u.2.symm ▸ (hMem p).1.1) (hMem p).1.2,
      fun v => hHoles _ _ (v.2.symm ▸ (hMem p).1.2) (hMem p).1.1⟩) hHigh
    (fun p l hl => by
      obtain ⟨hs,hBase⟩ := hReserve p l hl
      exact hMaxReserve.trans ((hDense _ _ hs).trans_eq hBase.symm)) hWidth
  let cut : cuts := ⟨γ,⟨hγ,hγMax⟩⟩
  have hδCut : δ γ = width cut := by simp only [δ,dite_eq_left cut.2,cut]
  have hNCut : order cut ≤ n := by simpa only [sampleN,dite_eq_left cut.2,cut] using hOrder
  obtain ⟨parts,reserve,D,hD,hSub,hDegree,hProtected⟩ := hComplete cut pairs ordered hn hNCut hFraction
    H F used demand bulk hInside hTypes hLoad hFaces hAllow hNonempty hLower hDense
    (placement_bulk_pair_mem_current_pairs current demand bulk)
    (by simpa only [hδCut] using hReady)
  let chart := placementScalePairChart current pairs (fun p hp => (hMem ⟨p,hp⟩).1)
  let ambient (p : pairs) := parts (chart.symm p)
  refine ⟨ambient,reserve,D,hD,hSub,hDegree,?_⟩
  intro S hS
  apply hProtected S
  intro p
  have he := congrArg (fun t : placementScalePairs current pairs =>
    placementFibreEdges ((parts t).part none) (ordered _ (placementScalePairOrigin t).2).ne)
    (chart.symm_apply_apply p)
  exact he ▸ hS (placementScalePairOrigin p)

#print axioms placement_complete_current_reserve_from_records

end

end DLP.PaperC
