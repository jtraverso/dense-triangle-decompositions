import ThreeBlockReserveStarSample
import ThreeBlockReserveTailBudget

namespace DLP.PaperC

open Finset
open scoped NNReal
open scoped Classical

/-- The threshold for one simultaneous star sample is chosen from the
polynomial test bound and relative error, before the host is chosen. -/
theorem reserve_uniform_star_sample {C ε : ℝ} (k : ℕ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {Q V : Type*} [Fintype V]
    {L : Sym2 V → Type*} [∀ e, Fintype (L e)] (rate : ∀ e, L e → ℝ≥0)
    (_hNorm : ∀ e, ∑ l, rate e l = 1)
    (tests : Finset Q) (roots pool : Q → Finset V)
    (target : Q → ∀ e, L e) (width : Q → ℝ),
    (tests.card : ℝ) ≤ C * (n : ℝ)^k →
    (∀ q ∈ tests, Disjoint (roots q) (pool q) ∧ (pool q).card ≤ n ∧ ε * n ≤ width q) →
    ∃ sample : ∀ e, L e, ∀ q ∈ tests,
      |(reserveStarCount sample (target q) (roots q) (pool q) : ℝ) -
        ∑ v ∈ pool q, ∏ r ∈ roots q, (rate s(r,v) (target q s(r,v)) : ℝ)| < width q := by
  obtain ⟨N,hN⟩ := reserve_polynomial_tail_budget (C := C) k hε
  refine ⟨N+1,?_⟩
  intro n hn Q V _ L _ rate hNorm tests roots pool target width hCard hQuery
  let tests' := tests.filter (fun q => (pool q).Nonempty)
  have hSize : (tests'.card : ℝ) ≤ tests.card := by
    exact_mod_cast card_le_card (filter_subset _ tests)
  have hPass (q : Q) (hq : q ∈ tests') := mem_filter.mp hq
  have hRisk := hN n (by omega) tests' (fun q => (pool q).card) width (hSize.trans hCard)
    (fun q hq => ⟨card_pos.mpr (hPass q hq).2, (hQuery q (hPass q hq).1).2⟩)
  have hWidth (q : Q) (hq : q ∈ tests) : 0 < width q :=
    (mul_pos hε (by exact_mod_cast (show 0 < n by omega))).trans_le (hQuery q hq).2.2
  obtain ⟨sample,hSample⟩ := reserve_sample_star_queries rate hNorm tests' roots pool target width
    (fun q hq => (hQuery q (hPass q hq).1).1) (fun q hq => (hWidth q (hPass q hq).1).le) hRisk
  refine ⟨sample,?_⟩
  intro q hq
  by_cases h : (pool q).Nonempty
  · exact hSample q (mem_filter.mpr ⟨hq,h⟩)
  · have hEmpty : pool q = ∅ := not_nonempty_iff_eq_empty.mp h
    simpa [hEmpty,reserveStarCount] using hWidth q hq

#print axioms reserve_uniform_star_sample

end DLP.PaperC
