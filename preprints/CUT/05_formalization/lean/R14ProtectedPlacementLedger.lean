module

public import R14RootDegreeBudget

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- The protected graph records exactly the old edges and the new
loopless edges. This equality also transports degree estimates. -/
theorem protectEdges_edgeFinset_eq (D : SimpleGraph V)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬e.IsDiag) :
    (protectEdges D E).edgeFinset = D.edgeFinset ∪ E := by
  ext e
  rw [mem_edgeFinset,mem_union,mem_edgeFinset]
  change e ∈ (D ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet ↔
    e ∈ D.edgeSet ∨ e ∈ E
  rw [edgeSet_sup,edgeSet_fromEdgeSet,Set.mem_union,Set.mem_sdiff,Sym2.mem_diagSet,Finset.mem_coe]
  exact or_congr Iff.rfl ⟨And.left,fun h => ⟨h,hE e h⟩⟩

omit [Fintype V] in
/-- Consecutive placements enlarge the same protected graph by union. -/
theorem protectEdges_protectEdges (D : SimpleGraph V) (E F : Finset (Sym2 V)) :
    protectEdges (protectEdges D E) F = protectEdges D (E ∪ F) := by
  simp only [protectEdges,Finset.coe_union,fromEdgeSet_union,sup_assoc]

theorem protected_incidence_count (D : SimpleGraph V) [DecidableRel D.Adj] (w : V) :
    (D.edgeFinset.filter (fun e => w ∈ e)).card = (D.neighborFinset w).card := by
  change _ = D.degree w
  rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter]

/-- Disjoint triangle roots supported on a protected graph are charged
to the degree of that graph. -/
theorem disjoint_root_load_in_protected_graph {I : Type*}
    (D : SimpleGraph V) [DecidableRel D.Adj] (W : Finset I) (root : I → Finset V)
    (hroot : ∀ i ∈ W, (root i).card = 3 ∧ triEdges (root i) ⊆ D.edgeFinset)
    (hdis : (W : Set I).PairwiseDisjoint (triEdges ∘ root)) (w : V) :
    (W.filter (fun i => w ∈ root i)).card ≤ (D.neighborFinset w).card := by
  rw [← protected_incidence_count]
  exact disjoint_root_load_from_degree W root D.edgeFinset hroot hdis w

end
end DLP.Round14

#print axioms DLP.Round14.protectEdges_edgeFinset_eq
#print axioms DLP.Round14.protectEdges_protectEdges
#print axioms DLP.Round14.protected_incidence_count
#print axioms DLP.Round14.disjoint_root_load_in_protected_graph
