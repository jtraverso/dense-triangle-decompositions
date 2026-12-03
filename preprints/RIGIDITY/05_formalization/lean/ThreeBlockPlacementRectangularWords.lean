import ThreeBlockPlacementColumnModel
import ThreeBlockPlacementColumnProbability
import ThreeBlockPlacementRectangularSample

namespace DLP.PaperC

open Finset MeasureTheory
open scoped Classical

noncomputable section

variable {R C L Q : Type*} [Fintype R] [Fintype C]

/-- One outcome of an exact-column shuffle, with unavailable rows
represented by none. -/
def reserveColumnShuffle {A : Finset R} (word : (↥A) → L) (σ : Equiv.Perm (↥A)) :
    R → Option L :=
  fun r => if h : r ∈ A then some (word (σ ⟨r,h⟩)) else none

/-- All prescribed degree and witness queries can be sampled together.
Column counts are exact in every outcome. Concentration depends on the
number of columns and allows arbitrary dependence within a column. -/
theorem reserve_sample_exact_column_words {K ε : ℝ} (k : ℕ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {R C L Q : Type*} [Fintype R] [Fintype C],
      N₀ ≤ Fintype.card C →
      ∀ (live : C → Finset R) (word : ∀ c, (↥(live c)) → L)
        (tests : Finset Q) (test : Q → C → (R → Option L) → Prop),
        (tests.card : ℝ) ≤ K*(Fintype.card C : ℝ)^k →
        letI : ∀ c, MeasurableSpace (Equiv.Perm (↥(live c))) := fun _ => ⊤
        ∃ A : R → C → Option L,
          (∀ r c, (A r c).isSome ↔ r ∈ live c) ∧
          (∀ c l, reserveColumnCount A c l = ((univ.filter (fun r => word c r = l)).card : ℤ)) ∧
          ∀ q ∈ tests,
            |((univ.filter (fun c => test q c (fun r => A r c))).card : ℝ) -
              ∑ c : C, (PMF.uniformOfFintype (Equiv.Perm (↥(live c)))).toMeasure.real
                {σ | test q c (reserveColumnShuffle (word c) σ)}| < ε*(Fintype.card C : ℝ) := by
  obtain ⟨N,hN⟩ := reserve_uniform_column_sample (c := K) k hε
  refine ⟨N,?_⟩
  intro R C L Q _ _ hSize live word tests test hTests
  letI : ∀ c, MeasurableSpace (Equiv.Perm (↥(live c))) := fun _ => ⊤
  let μ (c : C) : Measure (Equiv.Perm (↥(live c))) :=
    (PMF.uniformOfFintype (Equiv.Perm (↥(live c)))).toMeasure
  letI : ∀ c, IsProbabilityMeasure (μ c) := fun c =>
    inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFintype (Equiv.Perm (↥(live c)))).toMeasure)
  let good (q : Q) (c : C) : Set (Equiv.Perm (↥(live c))) :=
    {σ | test q c (reserveColumnShuffle (word c) σ)}
  obtain ⟨sample,hSample⟩ := hN hSize μ tests good hTests (fun _ _ _ => trivial)
  let A := reserveShuffledAssignment live word sample
  refine ⟨A,reserve_shuffled_assignment_support live word sample,
    reserve_shuffled_assignment_col_count live word sample,?_⟩
  intro q hq
  have hEval (c : C) : (fun r => A r c) = reserveColumnShuffle (word c) (sample c) := rfl
  simpa only [reserveEventCount,good,Set.mem_ofPred_eq,← hEval,μ] using hSample q hq

#print axioms reserve_sample_exact_column_words

end

end DLP.PaperC
