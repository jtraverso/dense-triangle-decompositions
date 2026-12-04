module

public import PhysicalLeeIncidence
public import ZeroClassPivot

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V]

def zeroColorVertices (c : V → Fin 4) : Finset V :=
  univ.filter fun v => c v = 0

private theorem complement_preserves_triple_edge_total (G : SimpleGraph V) (T : Finset V)
    (hT : T.card = 3) :
    (presentTripleEdges Gᶜ T).card + (presentTripleEdges G T).card = 3 := by
  have hs : presentTripleEdges G T ⊆ triEdges T :=
    fun _ he => ((mem_presentTripleEdges G T).mp he).1
  have hc : presentTripleEdges Gᶜ T = triEdges T \ presentTripleEdges G T := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_presentTripleEdges, mem_sdiff, mem_edgeFinset, G.mem_edgeSet,
        (Gᶜ).mem_edgeSet, compl_adj, mem_triEdges]
      tauto
  rw [hc, card_sdiff_add_card_eq_card hs, card_triEdges_three hT]

/-- In the zero class, an induced path in the missing graph is exactly a
bad Lee triple with one present skeleton edge. -/
theorem zero_class_paths_eq (C : Complex V) (c : V → Fin 4) :
    inducedThreePaths C.graphᶜ (zeroColorVertices c) =
      (leeBadOneEdgeTriples C c).filter (fun T => T ⊆ zeroColorVertices c) := by
  ext T
  have hzero (hsub : T ⊆ zeroColorVertices c) : (∑ v ∈ T, color (c v)) = 0 := by
    apply sum_eq_zero
    intro v hv
    have hv₀ : c v = 0 := (mem_filter.mp (hsub hv)).2
    rw [hv₀]
    rfl
  constructor
  · intro hT
    obtain ⟨hU, hp⟩ := mem_filter.mp hT
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hU
    have he := complement_preserves_triple_edge_total C.graph T hc
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hc⟩, hzero hsub, by omega⟩, hsub⟩
  · intro hT
    obtain ⟨hbad, hsub⟩ := mem_filter.mp hT
    obtain ⟨hU, _, hp⟩ := mem_filter.mp hbad
    have hc := (mem_powersetCard.mp hU).2
    have he := complement_preserves_triple_edge_total C.graph T hc
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hc⟩, by omega⟩

private theorem zero_class_card_le_bad (C : Complex V) (c : V → Fin 4) :
    (inducedThreePaths C.graphᶜ (zeroColorVertices c)).card ≤ (leeBadOneEdgeTriples C c).card := by
  rw [zero_class_paths_eq]
  exact card_filter_le _ _

theorem zero_class_path_count_le [LinearOrder V] (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M cmax : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card {v : V // c v = i})
    (hmax : ∀ i, Fintype.card {v : V // c v = i} ≤ cmax)
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) :
    ((inducedThreePaths C.graphᶜ (zeroColorVertices c)).card : ℚ) ≤
      3 * (cmax : ℚ) ^ 2 * (2 * (D : ℚ) + 4 * (M : ℚ) - (Fintype.card V : ℚ)) := by
  have hc := zero_class_card_le_bad C c
  have hc' : ((inducedThreePaths C.graphᶜ (zeroColorVertices c)).card : ℚ) ≤
      (leeBadOneEdgeTriples C c).card := by exact_mod_cast hc
  have hp := physical_lee_triple_counts_le C c hface D M cmax hclass hmax hD hM
  have hn : (0 : ℚ) ≤ ((leeExtraForbiddenTriangles C c).card : ℚ) := by positivity
  linarith only [hc', hp, hn]

#print axioms zero_class_paths_eq
#print axioms zero_class_path_count_le

end
end DLP.PaperC
