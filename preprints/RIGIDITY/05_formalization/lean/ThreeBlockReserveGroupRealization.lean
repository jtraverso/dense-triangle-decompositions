import ThreeBlockReserveGroupTypical

namespace DLP.PaperC

open Finset
open scoped Classical NNReal

noncomputable section

/-- A whole group, with its sparse labels already placed, has one
physical assignment of the remaining labels. It has the prescribed
records on every pair and the common-neighbor estimates on all
supported choices of at most eight prescribed labels. -/
theorem reserve_realize_group {C L : Type*} [Fintype C] [LinearOrder C] [Fintype L]
    (fallback : L) {η γ ζ : ℝ} (hη : 0 < η) (hγ : 0 < γ ∧ γ ≤ 1) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ {V : Type*} [Fintype V] {cell : V → C} {pairs : Finset (C × C)}
    (G : ReserveGroupLedger cell pairs L),
    Fintype.card V ≤ n →
    (∀ z, η*n ≤ (Fintype.card (ReserveFibre cell z) : ℝ)) →
    (∀ p, ReservePairBounds (G.pair p) n η γ ε) →
    ∃ A : G.Assignments,
      (∀ u v, (G.assembled A u v).isSome ↔ G.live u v) ∧
      (∀ p r l, reserveRowCount (A p) r l = (G.pair p).left r l) ∧
      (∀ p c l, reserveColumnCount (A p) c l = (G.pair p).right c l) ∧
      ∀ z (S : Finset V) (kind : V → L), S.card ≤ 8 → G.CellQuery z S kind →
        |((reserveQueryMatches cell (G.assembled A) z S kind).card : ℝ) -
          ((reserveCellVertices cell z).card : ℝ) * ∏ r ∈ S, G.baseOn (cell r) z (kind r)| ≤
            ζ*(reserveCellVertices cell z).card := by
  let k := max 8 (Fintype.card L)
  have hk : 8 ≤ k := le_max_left _ _
  have hL : Fintype.card L ≤ k := le_max_right _ _
  have hk₀ : 0 < k := (by decide : 0 < 8).trans_le hk
  obtain ⟨M,hM,ε,hε,hMin,hSupply,hLarge,hSmall,hUnion,hDegree,hTypical⟩ :=
    reserve_choose_group_margins k hk₀ hη hγ.1 hζ
  obtain ⟨N,hSample⟩ := ReserveGroupLedger.sample_windows (C := C) fallback k hε
  refine ⟨ε,hε,max N (256*k*M^3),?_⟩
  intro n hn V _ cell pairs G hV hSize hBounds
  have hNorm (p : pairs) : ∑ l, (G.pair p).rate l = 1 :=
    ((G.pair p).rate_control hγ.1 (hBounds p).abundant (hBounds p).leftHoles).1
  obtain ⟨sample,hWindows⟩ := hSample n ((le_max_left _ _).trans hn) G hV hNorm
  have hFound (p : pairs) : ∃ A, ReservePairRepair (G.pair p) (G.seed fallback sample p) n M A :=
    reserve_pair_repair_of_windows (G.pair p) (G.seed fallback sample p) n k M hε.le hγ hL hM
      ((le_max_right _ _).trans hn) hMin hSupply hSmall hUnion hDegree (hBounds p)
      (G.pair_windows fallback sample hWindows hL ((by decide : 1 ≤ 8).trans hk) p)
  choose A hA using hFound
  refine ⟨A,G.assembled_support fallback sample A n M hA,fun p => (hA p).left,
    fun p => (hA p).right,?_⟩
  exact G.assembled_typical fallback sample A n k M hγ.1 hε.le hζ (hk₀.trans_le hM) hk hV
    hSize hTypical hLarge hBounds hWindows hA

#print axioms reserve_realize_group

end

end DLP.PaperC
