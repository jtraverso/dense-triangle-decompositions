module

public import R14AbsorberComposition
public import R14PairPlacement
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- Add a finite set of already allocated edges to the protected graph. -/
def protectEdges (D : SimpleGraph V) (E : Finset (Sym2 V)) : SimpleGraph V :=
  D ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

theorem protectEdges_degree_le (D : SimpleGraph V) [DecidableRel D.Adj]
    (E : Finset (Sym2 V)) {d : ℕ} (hD : ∀ v, (D.neighborFinset v).card ≤ d)
    (v : V) :
    ((protectEdges D E).neighborFinset v).card ≤ d+E.card := by
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hsub : G.edgeFinset ⊆ E := by
    intro e he
    have h := mem_edgeFinset.mp he
    change e ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet at h
    rw [edgeSet_fromEdgeSet,Set.mem_sdiff] at h
    exact h.1
  have hg : (G.neighborFinset v).card ≤ E.card :=
    (G.degree_le_card_edgeFinset v).trans (card_le_card hsub)
  have hsup : (protectEdges D E).neighborFinset v = D.neighborFinset v ∪ G.neighborFinset v := by
    ext u
    simp only [mem_union,mem_neighborFinset]
    rfl
  rw [hsup]
  exact (card_union_le _ _).trans (add_le_add (hD v) hg)

theorem protectEdges_disjoint (D : SimpleGraph V) [DecidableRel D.Adj]
    (E A : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬e.IsDiag)
    (h : Disjoint A (protectEdges D E).edgeFinset) :
    Disjoint A D.edgeFinset ∧ Disjoint A E := by
  have ha : ∀ e ∈ A, e ∉ (protectEdges D E).edgeSet := by
    intro e he
    simpa only [mem_edgeFinset] using Finset.disjoint_left.mp h he
  constructor <;> apply Finset.disjoint_left.mpr <;> intro e he hb
  · apply ha e he
    change e ∈ (D ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet
    rw [edgeSet_sup]
    exact Or.inl (mem_edgeFinset.mp hb)
  · apply ha e he
    change e ∈ (D ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet
    rw [edgeSet_sup,edgeSet_fromEdgeSet,Set.mem_union,Set.mem_sdiff,Sym2.mem_diagSet]
    exact Or.inr ⟨hb,hE e hb⟩

omit [Fintype V] in
theorem triEdges_no_loops (T : Finset V) : ∀ e ∈ triEdges T, ¬e.IsDiag := by
  intro e he
  induction e using Sym2.ind with
  | _ a b => simpa using (mem_triEdges.mp he).2.2

omit [Fintype V] in
theorem transformer_edges_no_loops {C : Complex V} {J P Q : Finset (Sym2 V)}
    (h : IsTransformer (TypedEncoding.host C) (TypedEncoding.types C) J P Q) :
    ∀ e ∈ J, ¬e.IsDiag := by
  obtain ⟨S,hS⟩ := h.2.2.1
  intro e he
  obtain ⟨T,_,heT⟩ := hS.exists_mem (mem_union_left _ he)
  exact triEdges_no_loops T e heT

omit [Fintype V] in
theorem absorber_edges_no_loops {C : Complex V} {J P : Finset (Sym2 V)}
    (h : IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J P) :
    ∀ e ∈ J, ¬e.IsDiag := by
  obtain ⟨S,hS⟩ := h.2.1
  intro e he
  obtain ⟨T,_,heT⟩ := hS.exists_mem he
  exact triEdges_no_loops T e heT

end
end DLP.Round14

#print axioms DLP.Round14.protectEdges_degree_le
#print axioms DLP.Round14.protectEdges_disjoint
