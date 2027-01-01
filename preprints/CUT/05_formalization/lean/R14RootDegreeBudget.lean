module

public import R14CataloguePlacement

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle

noncomputable section
open Classical

/-- Charge every triangle root through a vertex to an edge of its
support incident with that vertex, as in the R14 §7 degree ledger.
The index family can represent either catalogue or bank roots. -/
theorem root_load_from_edge_multiplicity {I V : Type*}
    (W : Finset I) (root : I → Finset V) (E : Finset (Sym2 V)) (M : ℕ)
    (hroot : ∀ i ∈ W, (root i).card = 3 ∧ triEdges (root i) ⊆ E)
    (hM : ∀ e ∈ E, (W.filter (fun i => e ∈ triEdges (root i))).card ≤ M) (w : V) :
    (W.filter (fun i => w ∈ root i)).card ≤ (E.filter (fun e => w ∈ e)).card * M := by
  let Ep := E.filter (fun e => w ∈ e)
  let through (e : Sym2 V) := W.filter (fun i => e ∈ triEdges (root i))
  have hcover : W.filter (fun i => w ∈ root i) ⊆ Ep.biUnion through := by
    intro i hi
    obtain ⟨hi,hw⟩ := mem_filter.mp hi
    obtain ⟨hc,hs⟩ := hroot i hi
    obtain ⟨v,hv,hvw⟩ := exists_mem_ne (show 1 < (root i).card by omega) w
    have he : s(w,v) ∈ triEdges (root i) := mem_triEdges.mpr ⟨hw,hv,hvw.symm⟩
    exact mem_biUnion.mpr ⟨s(w,v),mem_filter.mpr ⟨hs he,by simp⟩,mem_filter.mpr ⟨hi,he⟩⟩
  exact (card_le_card hcover).trans (card_biUnion_le_card_mul Ep through M
    (fun e he => hM e (mem_filter.mp he).1))

/-- Pairwise edge-disjoint terminals or interfaces have root load at
most the degree of their supporting protected edge set. -/
theorem disjoint_root_load_from_degree {I V : Type*}
    (W : Finset I) (root : I → Finset V) (E : Finset (Sym2 V))
    (hroot : ∀ i ∈ W, (root i).card = 3 ∧ triEdges (root i) ⊆ E)
    (hdis : (W : Set I).PairwiseDisjoint (triEdges ∘ root)) (w : V) :
    (W.filter (fun i => w ∈ root i)).card ≤ (E.filter (fun e => w ∈ e)).card := by
  have hM (e : Sym2 V) (_ : e ∈ E) : (W.filter (fun i => e ∈ triEdges (root i))).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hei⟩ := mem_filter.mp hi
    obtain ⟨hj,hej⟩ := mem_filter.mp hj
    exact Classical.byContradiction (fun hne => Finset.disjoint_left.mp (hdis hi hj hne) hei hej)
  simpa only [Nat.mul_one] using root_load_from_edge_multiplicity W root E 1 hroot hM w

end
end DLP.Round14

#print axioms DLP.Round14.root_load_from_edge_multiplicity
#print axioms DLP.Round14.disjoint_root_load_from_degree
