import ThreeBlockPlacementPairHost
import ThreeBlockPlacementPairPartition
import ThreeBlockReserveSamplePreparedGroup

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

private def reserve_pair_rebind {X Y L : Type*} {oldX : Fintype X} {oldY : Fintype Y}
    [Fintype X] [Fintype Y] (D : @ReservePairLedger X Y L oldX oldY) :
    ReservePairLedger X Y L where
  labels := @ReservePairLedger.labels X Y L oldX oldY D
  nonempty := @ReservePairLedger.nonempty X Y L oldX oldY D
  live := @ReservePairLedger.live X Y L oldX oldY D
  mass := @ReservePairLedger.mass X Y L oldX oldY D
  left := @ReservePairLedger.left X Y L oldX oldY D
  right := @ReservePairLedger.right X Y L oldX oldY D
  leftSum r := by
    have h := congrArg (@Finset.univ Y) (Subsingleton.elim oldY (inferInstance : Fintype Y))
    simpa only [h] using @ReservePairLedger.leftSum X Y L oldX oldY D r
  rightSum c := by
    have h := congrArg (@Finset.univ X) (Subsingleton.elim oldX (inferInstance : Fintype X))
    simpa only [h] using @ReservePairLedger.rightSum X Y L oldX oldY D c
  leftMass l := by
    have h := congrArg (@Finset.univ X) (Subsingleton.elim oldX (inferInstance : Fintype X))
    simpa only [h] using @ReservePairLedger.leftMass X Y L oldX oldY D l
  rightMass l := by
    have h := congrArg (@Finset.univ Y) (Subsingleton.elim oldY (inferInstance : Fintype Y))
    simpa only [h] using @ReservePairLedger.rightMass X Y L oldX oldY D l

def placement_sampling_pair_ledger {V C J : Type*} [Fintype V] [LinearOrder C] [Fintype J]
    {cell : V → C} (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hLoad : ∀ u z, placementDirectedDegree cell available u z = ∑ i, (demand i).directedLoad u z) :
    ReservePairLedger (ReserveFibre cell x) (ReserveFibre cell y) (Option J) :=
  reserve_pair_rebind (placement_pair_ledger demand (placementReserveKind bulk)
    available x y hne hTypes hLoad)

/-- The joint sampling theorem supplies physical partitions of the
same residual that defines the original group records. The abundant
parts retain both their densities and their identity as sampled
color classes. -/
theorem placement_sample_group_partitions {C J I : Type*} [Fintype C] [LinearOrder C] [Fintype J]
    {η γ ζ : ℝ} (hη : 0 < η) (hγ : 0 < γ ∧ γ ≤ 1) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ {V : Type*} [Fintype V] {cell : V → C}
        (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
        (demand : J → PlacementDemand cell) (bulk : J → Prop)
        {pairs : Finset (C × C)} (ordered : ∀ p ∈ pairs, p.1 < p.2)
        (hTypes : ∀ p : pairs, (placementPairTypes demand p.1.1 p.1.2).Nonempty),
        (∀ i, (demand i).Allows H F) →
        (∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z)) →
        ∀ (hLoad : ∀ u x, placementDirectedDegree cell (edges H \ used) u x =
          ∑ i, (demand i).directedLoad u x),
        let D : ∀ p : pairs, ReservePairLedger (ReserveFibre cell p.1.1)
            (ReserveFibre cell p.1.2) (Option J) :=
          fun p => placement_sampling_pair_ledger demand bulk
            (edges H \ used) p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hLoad
        Fintype.card V ≤ n →
        (∀ z, η*n ≤ (Fintype.card (ReserveFibre cell z) : ℝ)) →
        (∀ p, ∃ P : ReservePreparedPair (D p) (placementFibreHoles used p.1.1 p.1.2) γ,
          P.input.Bounds n η γ ε) →
        ∃ (G : ReserveGroupLedger cell pairs (Option J)) (A : G.Assignments)
          (parts : ∀ p : pairs, PlacementPairPartition demand (placementReserveKind bulk)
            (edges H \ used) p.1.1 p.1.2),
          (∀ p, (∀ l : (D p).labels, l.1 ∈ (G.pair p).labels ↔ γ ≤ (D p).base l) ∧
            ∀ k : (G.pair p).labels, ∃ l : (D p).labels, l.1 = k.1 ∧
              (G.pair p).base k = (D p).base l ∧ (parts p).part k.1 = reserveColorPairs (A p) k) ∧
          ∀ z (S : Finset V) (kind : V → Option J), S.card ≤ 8 → G.CellQuery z S kind →
            |((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) -
              ((reserveCellVertices cell z).card : ℝ) * ∏ r ∈ S, G.baseOn (cell r) z (kind r)| ≤
                ζ*(reserveCellVertices cell z).card := by
  obtain ⟨ε,hε,N,hN⟩ := reserve_sample_prepared_group (C := C) (none : Option J) hη hγ hζ
  refine ⟨ε,hε,N,?_⟩
  intro n hn V _ cell H F used demand bulk pairs ordered hTypes hAllows hNonempty hLoad D hV hSize hReady
  let old := fun p : pairs => placementFibreHoles (cell := cell) used p.1.1 p.1.2
  have hLive (p : pairs) (r : ReserveFibre cell p.1.1) (c : ReserveFibre cell p.1.2) :
      (D p).live r c ↔ (r,c) ∉ old p :=
    placement_pair_ledger_live_iff_not_used H F demand (placementReserveKind bulk) used
      p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hAllows hNonempty hLoad r c
  obtain ⟨G,A,raw,_,hRaw,hTypical⟩ := hN n hn ordered D old hV hSize hReady
  have hParts (p : pairs) := placement_partition_from_labels demand (placementReserveKind bulk)
    (edges H \ used) p.1.1 p.1.2 (ordered p.1 p.2).ne (hTypes p) hLoad
    (raw p) (hRaw p).1 (fun e => (hLive p e.1 e.2).trans ((hRaw p).2.1 e)) (hRaw p).2.2.1
  choose parts hPart using hParts
  refine ⟨G,A,parts,?_,hTypical⟩
  intro p
  refine ⟨(hRaw p).2.2.2.1,?_⟩
  intro k
  obtain ⟨l,hLabel,hBase,hColor⟩ := (hRaw p).2.2.2.2 k
  exact ⟨l,hLabel,hBase,by rw [← hLabel,hPart p l,hColor]⟩

#print axioms placement_sample_group_partitions

end

end DLP.PaperC
