module

public import SlackTransferCounterexample
public import RefinedAbsorption.Kirkman

@[expose] public section

open Finset TypedTriangle
open scoped Classical

namespace DLP.PaperC.SlackTransfer

theorem physical_decomposition_of_steiner {V : Type*} [Fintype V] [DecidableEq V]
    {D : Finset (Finset V)} (hD : RefinedAbsorption.IsSteinerSystem 3 2 D) :
    IsDecomposition (⟨⊤, fun _ => ()⟩ : Host V Unit) Set.univ (triEdges (univ : Finset V)) D := by
  have unique (u v : V) (hne : u ≠ v) :
      ∃! T, T ∈ D ∧ s(u, v) ∈ triEdges T := by
    have h := hD.mult_eq {u, v} (card_pair hne)
    change (D.filter (fun T => ({u, v} : Finset V) ⊆ T)).card = 1 at h
    simpa [insert_subset_iff, mem_triEdges, hne] using card_eq_one_iff_existsUnique.mp h
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    exact ⟨hD.card_eq _ hT, fun _ _ _ _ hne => hne, Set.mem_univ _⟩
  · intro T hT U hU hne
    apply disjoint_left.mpr
    intro e
    refine Sym2.inductionOn e fun u v hTe hUe => ?_
    obtain ⟨W, _, hW⟩ := unique u v (mem_triEdges.mp hTe).2.2
    exact hne ((hW T ⟨hT, hTe⟩).trans (hW U ⟨hU, hUe⟩).symm)
  · ext e
    refine Sym2.inductionOn e fun u v => ?_
    simp only [mem_biUnion, mem_triEdges (T := (univ : Finset V)), mem_univ, true_and]
    constructor
    · rintro ⟨T, _, hT⟩
      exact (mem_triEdges.mp hT).2.2
    · intro hne
      obtain ⟨T, ⟨hT, he⟩, _⟩ := unique u v hne
      exact ⟨T, hT, he⟩

/-- At every Steiner-admissible order at least seven, the complete skeleton
admits a linearly edited face family with signed coverage but no decomposition. -/
theorem counterexample_at_admissible_orders (n : ℕ) (hn : 7 ≤ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 3) :
    ∃ X : Finset (Finset (Fin n)), X ⊆ univ.powersetCard 3 ∧
      ((univ.powersetCard 3) \ X).card ≤ 2 * n ∧
      ind (triEdges (univ : Finset (Fin n))) ∈ DLP.Trades.faceLattice X ∧
      ¬ ∃ Q ⊆ X, (Q : Set (Finset (Fin n))).PairwiseDisjoint triEdges ∧
        Q.biUnion triEdges = triEdges (univ : Finset (Fin n)) := by
  obtain ⟨D, hD⟩ := RefinedAbsorption.kirkmanTheorem n hmod
  obtain ⟨X, hX, hcard, hmem, hnone⟩ := compatible_infeasible_after_linear_face_deletions
    (by simpa using hn : 7 ≤ Fintype.card (Fin n)) (physical_decomposition_of_steiner hD)
  have heq : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  refine ⟨X, hX, ?_, hmem, ?_⟩
  · rw [heq]
    simpa using hcard
  · rw [heq]
    exact hnone

#print axioms counterexample_at_admissible_orders

end DLP.PaperC.SlackTransfer
