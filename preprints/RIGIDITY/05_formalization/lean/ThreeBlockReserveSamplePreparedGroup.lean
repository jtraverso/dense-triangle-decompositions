import ThreeBlockReserveReadPreparedPair
import ThreeBlockReserveGroupFromRecords

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Sample the whole group jointly and recover exact partitions of
the original available pairs. Their abundant parts are the color
classes used in the common-neighbor estimates. -/
theorem reserve_sample_prepared_group {C L : Type*} [Fintype C] [LinearOrder C] [Fintype L]
    (fallback : L) {η γ ζ : ℝ} (hη : 0 < η) (hγ : 0 < γ ∧ γ ≤ 1) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {V : Type*} [Fintype V] {cell : V → C} {pairs : Finset (C × C)}
      (ordered : ∀ p ∈ pairs, p.1 < p.2)
      (D : ∀ p : pairs, ReservePairLedger (ReserveFibre cell p.1.1)
        (ReserveFibre cell p.1.2) L)
      (old : ∀ p : pairs, Finset (ReserveFibre cell p.1.1 × ReserveFibre cell p.1.2)),
      Fintype.card V ≤ n →
      (∀ z, η*n ≤ (Fintype.card (ReserveFibre cell z) : ℝ)) →
      (∀ p, ∃ P : ReservePreparedPair (D p) (old p) γ, P.input.Bounds n η γ ε) →
      ∃ (G : ReserveGroupLedger cell pairs L) (A : G.Assignments)
        (part : ∀ p : pairs, (D p).labels →
          Finset (ReserveFibre cell p.1.1 × ReserveFibre cell p.1.2)),
        (∀ u v, (G.assembled A u v).isSome ↔ G.live u v) ∧
        (∀ p, Pairwise (fun l l' => Disjoint (part p l) (part p l')) ∧
          (∀ e, e ∉ old p ↔ ∃ l, e ∈ part p l) ∧
          (∀ l, (part p l).card = (D p).mass l ∧
            (∀ r, (placementPartners (part p l) Prod.snd Prod.fst r).card = (D p).left r l) ∧
            (∀ c, (placementPartners (part p l) Prod.fst Prod.snd c).card = (D p).right c l)) ∧
          (∀ l : (D p).labels, l.1 ∈ (G.pair p).labels ↔ γ ≤ (D p).base l) ∧
          ∀ k : (G.pair p).labels, ∃ l : (D p).labels, l.1 = k.1 ∧
            (G.pair p).base k = (D p).base l ∧ part p l = reserveColorPairs (A p) k) ∧
        ∀ z (S : Finset V) (kind : V → L), S.card ≤ 8 → G.CellQuery z S kind →
          |((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) -
            ((reserveCellVertices cell z).card : ℝ) * ∏ r ∈ S, G.baseOn (cell r) z (kind r)| ≤
              ζ*(reserveCellVertices cell z).card := by
  obtain ⟨ε,hε,N,hN⟩ := reserve_realize_group_from_records (C := C) fallback hη hγ hζ
  refine ⟨ε,hε,N,?_⟩
  intro n hn V _ cell pairs ordered D old hV hSize hReady
  choose P hP using hReady
  obtain ⟨pieces,G,A,hReal,hSupport,hRows,hCols,hTypical⟩ :=
    hN n hn ordered (fun p => (P p).input) hV hSize hP
  have hRead (p : pairs) :=
    reserve_read_prepared_pair (P p) (G.pair p) (A p) (pieces p) (hReal p)
      (fun r c => by
        have h := hSupport r.1 c.1
        rw [G.assembled_fibre A p r c, G.live_fibre] at h
        simpa using h)
      (hRows p) (hCols p)
  choose part hPart using hRead
  exact ⟨G,A,part,hSupport,hPart,hTypical⟩

#print axioms reserve_sample_prepared_group

end

end DLP.PaperC
