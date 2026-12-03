import ThreeBlockReserveFiniteLabels
import ThreeBlockReserveStarPattern

namespace DLP.PaperC

open Finset
open scoped NNReal
open scoped Classical

noncomputable def reserveStarCount {V : Type*} {L : Sym2 V → Type*}
    (sample target : ∀ e, L e) (roots pool : Finset V) : ℕ :=
  (pool.filter (fun v => ∀ r ∈ roots, sample s(r,v) = target s(r,v))).card

/-- A single independent-edge seed meets every prescribed star-count
window in the collection. This covers row counts, column counts,
witnessing columns, and common-neighbor counts by choosing the
queried roots, candidate cell and requested labels. -/
theorem reserve_sample_star_queries {Q V : Type*} [Fintype V]
    {L : Sym2 V → Type*} [∀ e, Fintype (L e)] (rate : ∀ e, L e → ℝ≥0)
    (hNorm : ∀ e, ∑ l, rate e l = 1)
    (tests : Finset Q) (roots pool : Q → Finset V)
    (target : Q → ∀ e, L e) (width : Q → ℝ)
    (hSep : ∀ q ∈ tests, Disjoint (roots q) (pool q)) (hWidth : ∀ q ∈ tests, 0 ≤ width q)
    (hBudget : (∑ q ∈ tests, 2*Real.exp (-(width q)^2 / (2 * ((pool q).card : ℝ) * (1/4)))) < 1) :
    ∃ sample : ∀ e, L e, ∀ q ∈ tests,
      |(reserveStarCount sample (target q) (roots q) (pool q) : ℝ) -
        ∑ v ∈ pool q, ∏ r ∈ roots q, (rate s(r,v) (target q s(r,v)) : ℝ)| < width q := by
  let block (q : Q) (v : V) : Finset (Sym2 V) :=
    if v ∈ pool q then reserveStarPattern (roots q) v else ∅
  have hDisj (q : Q) (hq : q ∈ tests) (u v : V) (hne : u ≠ v) :
      Disjoint (block q u) (block q v) := by
    by_cases hu : u ∈ pool q
    · by_cases hv : v ∈ pool q
      · simpa [block,hu,hv] using reserve_star_patterns_disjoint (hSep q hq) hu hv hne
      · simp [block,hv]
    · simp [block,hu]
  obtain ⟨sample,hSample⟩ := reserve_sample_finite_labels rate hNorm tests pool block target width
    hDisj hWidth hBudget
  refine ⟨sample,?_⟩
  intro q hq
  have he : reservePatternCount sample (target q) (pool q) (block q) =
      reserveStarCount sample (target q) (roots q) (pool q) := by
    unfold reservePatternCount reserveStarCount
    congr 1
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨hv,he⟩
      refine ⟨hv,?_⟩
      intro r hr
      apply he
      simp only [block,hv,ite_true,reserveStarPattern]
      exact mem_image_of_mem _ hr
    · rintro ⟨hv,he⟩
      refine ⟨hv,?_⟩
      intro e hE
      simp only [block,hv,ite_true,reserveStarPattern] at hE
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hE
      exact he r hr
  rw [← he]
  have hMean :
      (∑ v ∈ pool q, ∏ e ∈ block q v, (rate e (target q e) : ℝ)) =
        ∑ v ∈ pool q, ∏ r ∈ roots q, (rate s(r,v) (target q s(r,v)) : ℝ) := by
    apply sum_congr rfl
    intro v hv
    simp only [block,hv,ite_true]
    exact reserve_star_pattern_product _ _ _
  rw [← hMean]
  exact hSample q hq

#print axioms reserve_sample_star_queries

end DLP.PaperC
