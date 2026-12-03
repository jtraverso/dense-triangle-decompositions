import ThreeBlockPlacementReserveCounts
import ThreeBlockPlacementBulkRecords

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C J : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C} {pairs : Finset (C × C)}

/-- Select the distinguished label exactly on the pairs supported by
the internal face family. -/
def placementBulkPickLabel {L : Type*} (F : Set (Multiset C)) (label : L) : Sym2 C → Option L :=
  Sym2.lift ⟨fun a b => if SupportsPair F a b
    then some label else none, fun a b => by
    by_cases h : SupportsPair F a b
    · simp only [ite_eq_left h,ite_eq_left h.symm]
    · have hn : ¬ SupportsPair F b a := fun he => h he.symm
      simp only [ite_eq_right h,ite_eq_right hn]⟩

theorem placement_bulk_pick_label_some {L : Type*} (F : Set (Multiset C)) (label : L)
    (a b : C) (l : L) :
    placementBulkPickLabel F label s(a,b) = some l ↔ SupportsPair F a b ∧ l = label := by
  change (if SupportsPair F a b then some label else none) = some l ↔ _
  by_cases h : SupportsPair F a b <;> simp [h,eq_comm]

def placementBulkPick (demand : J → PlacementDemand cell) (bulk : J → Prop) :
    Sym2 C → Option (Option J) :=
  placementBulkPickLabel (placementBulkFaces demand bulk) none

theorem placement_bulk_pick_some (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (a b : C) (l : Option J) :
    placementBulkPick demand bulk s(a,b) = some l ↔
      SupportsPair (placementBulkFaces demand bulk) a b ∧ l = none := by
  exact placement_bulk_pick_label_some (placementBulkFaces demand bulk) none a b l

/-- Exact readback on the two orientations of supported pairs gives
the global directed ledger of a reserved edge set. -/
theorem placement_bulk_directed_of_pairs (reserve : Finset (Sym2 V))
    (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (hSupported : ∀ u v, s(u,v) ∈ reserve →
      SupportsPair (placementBulkFaces demand bulk) (cell u) (cell v))
    (hPair : ∀ a b, a < b → SupportsPair (placementBulkFaces demand bulk) a b →
      (∀ u : ReserveFibre cell a, placementDirectedDegree cell reserve u.1 b =
        ∑ i ∈ (placementPairTypes demand a b).filter bulk, (demand i).degree u.1) ∧
      (∀ v : ReserveFibre cell b, placementDirectedDegree cell reserve v.1 a =
        ∑ i ∈ (placementPairTypes demand a b).filter bulk, (demand i).degree v.1)) :
    ∀ u b, placementDirectedDegree cell reserve u b =
      ∑ i ∈ univ.filter bulk, (demand i).directedLoad u b := by
  intro u b
  by_cases hp : SupportsPair (placementBulkFaces demand bulk) (cell u) b
  · have hn := ((placement_bulk_supports_pair demand bulk _ _).mp hp).1
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact ((hPair _ _ hlt hp).1 ⟨u,rfl⟩).trans
        (placement_bulk_pair_degree_sum demand bulk _ _ hn ⟨u,rfl⟩)
    · have hDeg := (hPair _ _ hlt hp.symm).2 ⟨u,rfl⟩
      have hEq : placementPairTypes demand b (cell u) = placementPairTypes demand (cell u) b := by
        ext i
        simp only [placement_mem_pair_types,and_comm]
      rw [hEq] at hDeg
      exact hDeg.trans (placement_bulk_pair_degree_sum demand bulk _ _ hn ⟨u,rfl⟩)
  · have hz : placementDirectedDegree cell reserve u b = 0 := by
      have hf : placementFibreHoles (cell := cell) reserve (cell u) b = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hi
        have he : s(p.1.1,p.2.1) ∈ reserve := (mem_filter.mp hi).2
        have hs := hSupported p.1.1 p.2.1 he
        rw [p.1.2,p.2.2] at hs
        exact hp hs
      have hd := (placement_fibre_holes_degrees (cell := cell)
        (x := cell u) (y := b) reserve).1 ⟨u,rfl⟩
      rw [hf] at hd
      simpa [placementPartners] using hd.symm
    rw [hz]
    symm
    apply sum_eq_zero
    intro i hi
    by_cases h : (demand i).Contains b ∧ cell u ≠ b
    · have hn : ¬ (demand i).Contains (cell u) := fun hu => hp
        ((placement_bulk_supports_pair demand bulk _ _).mpr
          ⟨h.2,i,(placement_mem_pair_types demand _ _ i).mpr ⟨hu,h.1⟩,(mem_filter.mp hi).2⟩)
      rw [PlacementDemand.directedLoad,ite_eq_left h,(demand i).degree_eq_zero_outside u hn]
    · simp [PlacementDemand.directedLoad,h]

/-- Complete the pair-by-pair readback to an edge characterization and
one global directed ledger. Unsupported pairs contribute zero. -/
theorem placement_sampled_reserve_global_records
    (G : ReserveGroupLedger cell pairs (Option J)) (A : G.Assignments)
    (demand : J → PlacementDemand cell) (bulk : J → Prop) (available : Finset (Sym2 V))
    (parts : ∀ p : pairs, PlacementPairPartition demand (placementReserveKind bulk)
      available p.1.1 p.1.2)
    (hPairs : ∀ a b, a < b → SupportsPair (placementBulkFaces demand bulk) a b → (a,b) ∈ pairs)
    (hColor : ∀ p : pairs, SupportsPair (placementBulkFaces demand bulk) p.1.1 p.1.2 →
      ∃ k : (G.pair p).labels, k.1 = none ∧ (parts p).part none = reserveColorPairs (A p) k) :
    let H := G.reservedHost A (placementBulkPick demand bulk)
    (∀ e, e ∈ edges H ↔ ∃ p : pairs, SupportsPair (placementBulkFaces demand bulk) p.1.1 p.1.2 ∧
      e ∈ placementFibreEdges ((parts p).part none) (G.ordered p.1 p.2).ne) ∧
    (∀ u b, placementDirectedDegree cell (edges H) u b =
      ∑ i ∈ univ.filter bulk, (demand i).directedLoad u b) := by
  intro H
  let F := placementBulkFaces demand bulk
  let pick := placementBulkPick demand bulk
  have hEdges (p : pairs) (hp : SupportsPair F p.1.1 p.1.2) :
      placementFibreHoles (cell := cell) (edges H) p.1.1 p.1.2 = (parts p).part none := by
    obtain ⟨k,hk,hc⟩ := hColor p hp
    exact placement_sampled_reserve_pair_edges G A pick p demand bulk available (parts p) k
      ((placement_bulk_pick_some demand bulk _ _ k.1).mpr ⟨hp,hk⟩) hc
  have hSupported (u v : V) (he : s(u,v) ∈ edges H) : SupportsPair F (cell u) (cell v) := by
    have hAdj : H.G.Adj u v := by simpa [edges] using he
    obtain ⟨l,hl,_⟩ := hAdj
    exact ((placement_bulk_pick_some demand bulk _ _ l).mp hl).1
  have hForward (u v : V) (hlt : cell u < cell v) (he : s(u,v) ∈ edges H) :
      ∃ p : pairs, SupportsPair F p.1.1 p.1.2 ∧
        s(u,v) ∈ placementFibreEdges ((parts p).part none) (G.ordered p.1 p.2).ne := by
    have hs := hSupported u v he
    let p : pairs := ⟨(cell u,cell v), hPairs _ _ hlt hs⟩
    let q : ReserveFibre cell p.1.1 × ReserveFibre cell p.1.2 := (⟨u,rfl⟩,⟨v,rfl⟩)
    have hIn : q ∈ placementFibreHoles (cell := cell) (edges H) p.1.1 p.1.2 := by
      simp only [placementFibreHoles,mem_filter,mem_univ,true_and]
      exact he
    have hm : q ∈ (parts p).part none := hEdges p hs ▸ hIn
    exact ⟨p,hs,mem_map.mpr ⟨q,hm,rfl⟩⟩
  constructor
  · intro e
    induction e using Sym2.ind with
    | _ u v =>
      constructor
      · intro he
        have hs := hSupported u v he
        have hn := ((placement_bulk_supports_pair demand bulk _ _).mp hs).1
        rcases lt_or_gt_of_ne hn with hlt | hlt
        · exact hForward u v hlt he
        · rw [Sym2.eq_swap] at he ⊢
          exact hForward v u hlt he
      · rintro ⟨p,hp,hm⟩
        obtain ⟨e,he,hEq⟩ := mem_map.mp hm
        rw [← hEdges p hp] at he
        exact hEq ▸ (mem_filter.mp he).2
  · apply placement_bulk_directed_of_pairs (edges H) demand bulk hSupported
    intro a b hab hp
    let p : pairs := ⟨(a,b),hPairs _ _ hab hp⟩
    obtain ⟨k,hk,hc⟩ := hColor p hp
    exact (placement_sampled_reserve_pair_records G A pick p demand bulk available (parts p) k
      ((placement_bulk_pick_some demand bulk _ _ k.1).mpr ⟨hp,hk⟩) hc).2

#print axioms placement_bulk_pick_some
#print axioms placement_bulk_directed_of_pairs
#print axioms placement_sampled_reserve_global_records

end

end DLP.PaperC
