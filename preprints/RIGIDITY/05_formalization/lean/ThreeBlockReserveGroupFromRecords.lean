import ThreeBlockReserveSparseInput
import ThreeBlockReserveGroupRealization

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- One realization from the original pair records of a scale. The
sparse pieces and the final labeling coexist on disjoint supports,
and the distinguished-label neighborhoods have the prescribed error. -/
theorem reserve_realize_group_from_records {C L : Type*} [Fintype C] [LinearOrder C] [Fintype L]
    (fallback : L) {η γ ζ : ℝ} (hη : 0 < η) (hγ : 0 < γ ∧ γ ≤ 1) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {V : Type*} [Fintype V] {cell : V → C} {pairs : Finset (C × C)}
    (ordered : ∀ p ∈ pairs, p.1 < p.2)
    (records : ∀ p : pairs, ReserveSparsePairInput (ReserveFibre cell p.1.1)
      (ReserveFibre cell p.1.2) L),
    Fintype.card V ≤ n →
    (∀ z, η*n ≤ (Fintype.card (ReserveFibre cell z) : ℝ)) →
    (∀ p, (records p).Bounds n η γ ε) →
    ∃ (pieces : ∀ p : pairs, List (Finset (ReserveFibre cell p.1.1 × ReserveFibre cell p.1.2)))
      (G : ReserveGroupLedger cell pairs L) (A : G.Assignments),
      (∀ p, (records p).Realizes (pieces p) (G.pair p)) ∧
      (∀ u v, (G.assembled A u v).isSome ↔ G.live u v) ∧
      (∀ p r l, reserveRowCount (A p) r l = (G.pair p).left r l) ∧
      (∀ p c l, reserveColumnCount (A p) c l = (G.pair p).right c l) ∧
      ∀ z (S : Finset V) (kind : V → L), S.card ≤ 8 → G.CellQuery z S kind →
        |((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) -
          ((reserveCellVertices cell z).card : ℝ) * ∏ r ∈ S, G.baseOn (cell r) z (kind r)| ≤
            ζ*(reserveCellVertices cell z).card := by
  obtain ⟨ε,hε,N,hN⟩ := reserve_realize_group (C := C) fallback hη hγ hζ
  refine ⟨ε,hε,N,?_⟩
  intro n hn V _ cell pairs ordered records hV hSize hBounds
  choose pieces D hReal hNumerics using fun p => (records p).place n (hBounds p)
  let G : ReserveGroupLedger cell pairs L := ⟨ordered,D⟩
  obtain ⟨A,hSupport,hRows,hCols,hTypical⟩ := hN n hn G hV hSize hNumerics
  exact ⟨pieces,G,A,hReal,hSupport,hRows,hCols,hTypical⟩

#print axioms reserve_realize_group_from_records

end

end DLP.PaperC
