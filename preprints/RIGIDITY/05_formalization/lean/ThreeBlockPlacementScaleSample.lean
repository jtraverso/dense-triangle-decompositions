import ThreeBlockPlacementScaleChart
import ThreeBlockReserveReindexPrepared
import ThreeBlockReserveSamplePreparedGroup

namespace DLP.PaperC

open Finset
open scoped Classical DLP.PaperC

noncomputable section

variable {V C L : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype L]
    {cell : V → C}

def placementScalePairs (current : Finset C) (pairs : Finset (C × C)) :
    Finset (PlacementScaleCell current × PlacementScaleCell current) :=
  (univ : Finset (PlacementScaleCell current × PlacementScaleCell current)).filter
    (fun p => (p.1.1,p.2.1) ∈ pairs)

def placementScalePairOrigin {current : Finset C} {pairs : Finset (C × C)}
    (p : placementScalePairs current pairs) : pairs :=
  ⟨(p.1.1.1,p.1.2.1),(mem_filter.mp p.2).2⟩

def placementScalePairChart (current : Finset C) (pairs : Finset (C × C))
    (hInside : ∀ p ∈ pairs, p.1 ∈ current ∧ p.2 ∈ current) :
    placementScalePairs current pairs ≃ pairs where
  toFun := placementScalePairOrigin
  invFun p := ⟨(⟨p.1.1,(hInside p.1 p.2).1⟩,⟨p.1.2,(hInside p.1 p.2).2⟩),
    mem_filter.mpr ⟨mem_univ _,p.2⟩⟩
  left_inv := by rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,hp⟩; rfl
  right_inv := by rintro ⟨⟨x,y⟩,hp⟩; rfl

set_option maxHeartbeats 1500000 in
/-- Sample a scale using its own vertex count, while taking the
prepared pairs on the ambient vertices as input. The returned
partitions and color identities are on those ambient vertices. -/
theorem placement_sample_compact_pairs (current : Finset C)
    (fallback : L) {η γ ζ : ℝ} (hη : 0 < η) (hγ : 0 < γ ∧ γ ≤ 1) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
      ∀ {V : Type} [Fintype V] {cell : V → C}
        (pairs : Finset (C × C)) (ordered : ∀ p ∈ pairs, p.1 < p.2),
      let W := PlacementScaleVertex cell current
      let ps := placementScalePairs current pairs
      let n := Fintype.card W
      N ≤ n →
      (∀ x : PlacementScaleCell current, η*n ≤ (Fintype.card (ReserveFibre cell x.1) : ℝ)) →
      ∀ (D : ∀ p : pairs, ReservePairLedger (ReserveFibre cell p.1.1) (ReserveFibre cell p.1.2) L)
        (old : ∀ p : pairs, Finset (ReserveFibre cell p.1.1 × ReserveFibre cell p.1.2)),
        (∀ p, ∃ P : ReservePreparedPair (D p) (old p) γ, P.input.Bounds n η γ ε) →
        ∃ (G : ReserveGroupLedger (Sigma.fst : W → PlacementScaleCell current) ps L)
          (A : G.Assignments)
          (part : ∀ p : ps, (D (placementScalePairOrigin p)).labels →
            Finset (ReserveFibre cell p.1.1.1 × ReserveFibre cell p.1.2.1)),
          (∀ p : ps, let o := placementScalePairOrigin p
            (Pairwise fun l l' => Disjoint (part p l) (part p l')) ∧
            (∀ e, e ∉ old o ↔ ∃ l, e ∈ part p l) ∧
            (∀ l, (part p l).card = (D o).mass l ∧
              (∀ r, (placementPartners (part p l) Prod.snd Prod.fst r).card = (D o).left r l) ∧
              (∀ c, (placementPartners (part p l) Prod.fst Prod.snd c).card = (D o).right c l)) ∧
            (∀ l : (D o).labels, l.1 ∈ (G.pair p).labels ↔ γ ≤ (D o).base l) ∧
            ∀ k : (G.pair p).labels, ∃ l : (D o).labels, l.1 = k.1 ∧
              (G.pair p).base k = (D o).base l ∧
              part p l = reserveReindexPairs (placementScaleFibreEquiv (cell := cell) current p.1.1).symm
                (placementScaleFibreEquiv (cell := cell) current p.1.2).symm (reserveColorPairs (A p) k)) ∧
          ∀ z (S : Finset W) (kind : W → L), S.card ≤ 8 → G.CellQuery z S kind →
            |((reserveQueryMatches (Sigma.fst : W → PlacementScaleCell current)
                (G.assembled A) z S kind).card : ℝ) -
              ((reserveCellVertices (Sigma.fst : W → PlacementScaleCell current) z).card : ℝ) *
                ∏ r ∈ S, G.baseOn r.1 z (kind r)| ≤
                ζ*(reserveCellVertices (Sigma.fst : W → PlacementScaleCell current) z).card := by
  obtain ⟨ε,hε,N,hN⟩ := reserve_sample_prepared_group (C := PlacementScaleCell current) fallback hη hγ hζ
  refine ⟨ε,hε,N,?_⟩
  intro V _ cell pairs ordered W ps n hn hSize D old hReady
  let eL (p : ps) := placementScaleFibreEquiv (cell := cell) current p.1.1
  let eR (p : ps) := placementScaleFibreEquiv (cell := cell) current p.1.2
  let D' (p : ps) := (D (placementScalePairOrigin p)).reindex (eL p) (eR p)
  let old' (p : ps) := reserveReindexPairs (eL p) (eR p) (old (placementScalePairOrigin p))
  have hOrdered (p : _) (hp : p ∈ ps) : p.1 < p.2 :=
    ordered _ (placementScalePairOrigin ⟨p,hp⟩).2
  have hSize' (x : PlacementScaleCell current) :
      η*n ≤ (Fintype.card (ReserveFibre (Sigma.fst : W → PlacementScaleCell current) x) : ℝ) := by
    rw [Fintype.card_congr (placementScaleFibreEquiv (cell := cell) current x)]
    exact hSize x
  have hReady' (p : ps) : ∃ Q : ReservePreparedPair (D' p) (old' p) γ, Q.input.Bounds n η γ ε := by
    obtain ⟨P,hP⟩ := hReady (placementScalePairOrigin p)
    exact ⟨P.reindex (eL p) (eR p),ReserveSparsePairInput.reindex_bounds (eL p) (eR p) P.input hP⟩
  obtain ⟨G,A,raw,_,hRaw,hTypical⟩ :=
    hN n hn hOrdered D' old' le_rfl hSize' hReady'
  let part (p : ps) (l : (D (placementScalePairOrigin p)).labels) :=
    reserveReindexPairs (eL p).symm (eR p).symm (raw p l)
  refine ⟨G,A,part,?_,hTypical⟩
  intro p
  obtain ⟨hSep,hCover,hCount⟩ := reserve_reindex_partition_readback (eL p) (eR p)
    (D (placementScalePairOrigin p)) (old (placementScalePairOrigin p)) (raw p)
    (hRaw p).1 (hRaw p).2.1 (hRaw p).2.2.1
  refine ⟨hSep,hCover,hCount,?_,?_⟩
  · intro l
    have hb : (D' p).base l = (D (placementScalePairOrigin p)).base l :=
      ReservePairLedger.reindex_base (D (placementScalePairOrigin p)) (eL p) (eR p) l
    rw [← hb]
    exact (hRaw p).2.2.2.1 l
  · intro k
    obtain ⟨l,hl,hBase,hColor⟩ := (hRaw p).2.2.2.2 k
    refine ⟨l,hl,?_,?_⟩
    · exact hBase.trans (show (D' p).base l = _ from
        ReservePairLedger.reindex_base (D (placementScalePairOrigin p)) (eL p) (eR p) l)
    · exact congrArg (reserveReindexPairs (eL p).symm (eR p).symm) hColor

#print axioms placementScalePairChart
#print axioms placement_sample_compact_pairs

end

end DLP.PaperC
