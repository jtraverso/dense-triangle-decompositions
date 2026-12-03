import ThreeBlockReserveGroupRepair
import ThreeBlockReserveScaleMargins

namespace DLP.PaperC

open Finset
open scoped Classical NNReal

noncomputable section

variable {V C L : Type*} [Fintype V] [Fintype C] [LinearOrder C]
variable {cell : V → C} {pairs : Finset (C × C)}

namespace ReserveGroupLedger

variable (G : ReserveGroupLedger cell pairs L)

def baseOn (x z : C) (l : L) : ℝ :=
  if hp : (min x z,max x z) ∈ pairs then
    if hl : l ∈ (G.pair ⟨_,hp⟩).labels then (G.pair ⟨_,hp⟩).base ⟨l,hl⟩ else 0
  else 0

def CellQuery (z : C) (S : Finset V) (kind : V → L) : Prop :=
  ∀ r ∈ S, ∃ p : pairs,
    ((cell r = p.1.1 ∧ z = p.1.2) ∨ (cell r = p.1.2 ∧ z = p.1.1)) ∧
      kind r ∈ (G.pair p).labels

theorem baseOn_pair (x z : C) (p : pairs) (he : (min x z,max x z) = p.1)
    (l : (G.pair p).labels) : G.baseOn x z l.1 = (G.pair p).base l := by
  rcases p with ⟨p,hp⟩
  dsimp at he
  subst p
  simp only [baseOn,dite_eq_left hp,dite_eq_left l.2]

private theorem pool_card_of_fibre (z : C) (P : V → Prop) :
    ((reserveCellVertices cell z).filter P).card =
      ((univ : Finset (ReserveFibre cell z)).filter (fun v => P v.1)).card := by
  have he : ((reserveCellVertices cell z).filter P) =
      ((univ : Finset (ReserveFibre cell z)).filter (fun v => P v.1)).image Subtype.val := by
    ext v
    constructor
    · intro hv
      exact mem_image.mpr ⟨⟨v,(mem_filter.mp (mem_filter.mp hv).1).2⟩,
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,rfl⟩
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨by simp [reserveCellVertices,u.2],(mem_filter.mp hu).2⟩
  rw [he,card_image_of_injective _ Subtype.val_injective]

/-- Local arithmetic for a typed root uses the oriented chart only
to read its opposite-cell degree bound. -/
private theorem cell_query_data (fallback : L) (n : ℕ) {η γ ε : ℝ}
    (hγ : 0 < γ) (hB : ∀ p, ReservePairBounds (G.pair p) n η γ ε)
    (z : C) (r : V) (l : L) (p : pairs)
    (hSide : (cell r = p.1.1 ∧ z = p.1.2) ∨ (cell r = p.1.2 ∧ z = p.1.1))
    (hl : l ∈ (G.pair p).labels) :
    cell r ≠ z ∧
    ((reserveCellVertices cell z).card : ℝ) - ((reserveCellVertices cell z).filter (G.live r)).card ≤
      ε*(reserveCellVertices cell z).card ∧
    (0 ≤ G.baseOn (cell r) z l ∧ G.baseOn (cell r) z l ≤ 1) ∧
    ∀ v, cell v = z →
      l ∈ G.edgeLabels fallback s(r,v) ∧
      (G.rateOn fallback s(r,v) l : ℝ) ≤ 1 ∧
      |(G.rateOn fallback s(r,v) l : ℝ)-G.baseOn (cell r) z l| ≤ ε := by
  have hLt := G.ordered p.1 p.2
  have he : (min (cell r) z,max (cell r) z) = p.1 := by
    rcases hSide with ⟨hr,hz⟩ | ⟨hr,hz⟩
    · rw [hr,hz,min_eq_left hLt.le,max_eq_right hLt.le]
    · rw [hr,hz,min_eq_right hLt.le,max_eq_left hLt.le]
  let t : (G.pair p).labels := ⟨l,hl⟩
  have hBase : G.baseOn (cell r) z l = (G.pair p).base t := G.baseOn_pair _ _ p he t
  obtain ⟨_,hRates⟩ := (G.pair p).rate_control hγ (hB p).abundant (hB p).leftHoles
  have hSep : cell r ≠ z := by
    rcases hSide with ⟨hr,hz⟩ | ⟨hr,hz⟩ <;> rw [hr,hz]
    · exact hLt.ne
    · exact hLt.ne.symm
  have hHole : ((reserveCellVertices cell z).card : ℝ) -
      ((reserveCellVertices cell z).filter (G.live r)).card ≤ ε*(reserveCellVertices cell z).card := by
    rw [reserve_cell_card,pool_card_of_fibre]
    rcases hSide with ⟨hr,rfl⟩ | ⟨hr,rfl⟩
    · let u : ReserveFibre cell p.1.1 := ⟨r,hr⟩
      have hEqual (v : ReserveFibre cell p.1.2) : G.live r v.1 ↔ (G.pair p).live u v :=
        G.live_fibre p u v
      simp only [hEqual]
      exact (hB p).leftHoles u
    · let u : ReserveFibre cell p.1.2 := ⟨r,hr⟩
      have hEqual (v : ReserveFibre cell p.1.1) : G.live r v.1 ↔ (G.pair p).live v u :=
        (G.live_symm r v.1).trans (G.live_fibre p v u)
      simp only [hEqual]
      exact (hB p).rightHoles u
  refine ⟨hSep,hHole,?_,?_⟩
  · rw [hBase]
    exact ⟨hγ.le.trans ((hB p).abundant t),(hRates t).1.trans (hRates t).2.2⟩
  · intro v hv
    have hChart : pairOf cell s(r,v) = p.1 := by
      change (min (cell r) (cell v),max (cell r) (cell v)) = p.1
      rwa [hv]
    refine ⟨?_,?_⟩
    · rw [G.edgeLabels_pair fallback p hChart]
      exact hl
    rw [G.rateOn_pair fallback p hChart t,hBase]
    exact ⟨(hRates t).2.2,(hRates t).2.1⟩

theorem assembled_typical (fallback : L) (sample : ∀ e, G.edgeLabels fallback e)
    (A : G.Assignments) (n k M : ℕ) {η γ ε ζ : ℝ}
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hζ : 0 < ζ) (hM : 0 < M) (hk : 8 ≤ k)
    (hV : Fintype.card V ≤ n)
    (hSize : ∀ z, η*n ≤ (Fintype.card (ReserveFibre cell z) : ℝ))
    (hSmall : 17*ε ≤ ζ*η/2) (hLarge : 64 ≤ ζ*η*M)
    (hB : ∀ p, ReservePairBounds (G.pair p) n η γ ε)
    (hWin : G.Windows fallback sample k n ε)
    (hA : ∀ p, ReservePairRepair (G.pair p) (G.seed fallback sample p) n M (A p)) :
    ∀ z (S : Finset V) (kind : V → L), S.card ≤ 8 → G.CellQuery z S kind →
      |((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) -
        ((reserveCellVertices cell z).card : ℝ) * ∏ r ∈ S, G.baseOn (cell r) z (kind r)| ≤
          ζ*(reserveCellVertices cell z).card := by
  intro z S kind hS hQuery
  let P := reserveCellVertices cell z
  let Q := G.liveCandidates z S
  let f (r : V) := G.baseOn (cell r) z (kind r)
  let ν (v r : V) : ℝ := G.rateOn fallback s(r,v) (kind r)
  have hData (r : V) (hr : r ∈ S) :
      cell r ≠ z ∧ (P.card : ℝ) - (P.filter (G.live r)).card ≤ ε*P.card ∧
      (0 ≤ f r ∧ f r ≤ 1) ∧
      ∀ v, cell v = z → kind r ∈ G.edgeLabels fallback s(r,v) ∧
        ν v r ≤ 1 ∧ |ν v r-f r| ≤ ε := by
    obtain ⟨p,hp,hl⟩ := hQuery r hr
    exact G.cell_query_data fallback n hγ hB z r (kind r) p hp hl
  have hZ (v : V) (hv : v ∈ Q) : cell v = z := (mem_filter.mp (mem_filter.mp hv).1).2
  have hSizeP : η*n ≤ (P.card : ℝ) := by simpa only [P,reserve_cell_card] using hSize z
  have hBoundP : P.card ≤ n := (card_le_univ P).trans hV
  have hMissing : (P.card : ℝ)-Q.card ≤ S.card*ε*P.card :=
    by simpa only [Q,liveCandidates,P,reserve_filter_classical] using
      reserve_live_pool_real_bound P S G.live hε (fun r hr => (hData r hr).2.1)
  have hAdmits : G.AdmitsQuery fallback z S kind := by
    intro r hr v hv
    exact ((hData r hr).2.2.2 v (hZ v hv)).1
  have hSample := hWin z S kind (hS.trans hk) (fun r hr => (hData r hr).1) hAdmits
  have hRaw : |((reserveQueryMatches cell (G.raw fallback sample) z S kind).card : ℝ) -
      (P.card : ℝ) * ∏ r ∈ S, f r| ≤ 17*ε*n :=
    reserve_sample_star_error_at_scale P Q S n _ ν f hε (filter_subset _ _) hBoundP hS
      (fun v hv r hr => ⟨NNReal.coe_nonneg _,((hData r hr).2.2.2 v (hZ v hv)).2.1⟩)
      (fun r hr => (hData r hr).2.2.1)
      (fun v hv r hr => ((hData r hr).2.2.2 v (hZ v hv)).2.2) hMissing hSample
  let raw (r : V) := P.filter (fun v => G.raw fallback sample r v = some (kind r))
  let repaired (r : V) := P.filter (fun v => G.assembled A r v = some (kind r))
  have hEq (B : V → V → Option L) :
      reserveCommonIn P S (fun r => P.filter (fun v => B r v = some (kind r))) =
        reserveQueryMatches cell B z S kind := by
    ext v
    simp only [reserveCommonIn,reserveQueryMatches,mem_filter,P]
    exact ⟨fun ⟨hp,h⟩ => ⟨hp,fun r hr => (h r hr).2⟩,
      fun ⟨hp,h⟩ => ⟨hp,fun r hr => ⟨hp,h r hr⟩⟩⟩
  have hEdits (r : V) (_hr : r ∈ S) :
      ((raw r \ repaired r) ∪ (repaired r \ raw r)).card ≤ 2*(n/M) := by
    refine (card_le_card (t := P.filter (fun v => G.assembled A r v ≠ G.raw fallback sample r v)) ?_).trans
      (G.assembled_edits fallback sample A n M hA r z)
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨hb,ha⟩ := mem_sdiff.mp h
      obtain ⟨hp,hl⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hp,fun he => ha (mem_filter.mpr ⟨hp,he.trans hl⟩)⟩
    · obtain ⟨ha,hb⟩ := mem_sdiff.mp h
      obtain ⟨hp,hl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hp,fun he => hb (mem_filter.mpr ⟨hp,he.symm.trans hl⟩)⟩
  have h := reserve_common_error_at_scale P S raw repaired
    ((P.card : ℝ)*∏ r ∈ S, f r) ε η ζ n M hζ hM hS hSizeP hSmall hLarge
      (by simpa only [raw,hEq] using hRaw) hEdits
  simpa only [repaired,hEq,P,f] using h

end ReserveGroupLedger

#print axioms ReserveGroupLedger.assembled_typical

end

end DLP.PaperC
