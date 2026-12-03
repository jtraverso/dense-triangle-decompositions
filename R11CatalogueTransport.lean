module

public import R11CatalogueConflicts

@[expose] public section

namespace DLP.Round11
open Finset

noncomputable section
open Classical

/-- Expanding each original edge into its owned physical edges preserves
the union and disjointness of a selected ordinary decomposition. -/
theorem expand_catalogue_partition {I E P : Type*} [DecidableEq E] [DecidableEq P]
    (G : Finset E) (Q : Finset I) (boundary : I → Finset E) (f : E → Finset P)
    (hun : Q.biUnion boundary = G) (hQ : (↑Q : Set I).PairwiseDisjoint boundary)
    (hf : (↑G : Set E).PairwiseDisjoint f) :
    (Q.biUnion (fun T => (boundary T).biUnion f) = G.biUnion f) ∧
      (↑Q : Set I).PairwiseDisjoint (fun T => (boundary T).biUnion f) := by
  constructor
  · ext e
    rw [← hun]
    constructor
    · intro h
      obtain ⟨T,hT,h⟩ := mem_biUnion.mp h
      obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨a,mem_biUnion.mpr ⟨T,hT,ha⟩,h⟩
    · intro h
      obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
      obtain ⟨T,hT,ha⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨T,hT,mem_biUnion.mpr ⟨a,ha,h⟩⟩
  · intro T hT U hU hne
    apply Finset.disjoint_left.mpr
    intro e he h'e
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    obtain ⟨b,hb,h'e⟩ := mem_biUnion.mp h'e
    have haG : a ∈ G := hun ▸ mem_biUnion.mpr ⟨T,hT,ha⟩
    have hbG : b ∈ G := hun ▸ mem_biUnion.mpr ⟨U,hU,hb⟩
    by_cases hab : a = b
    · subst b
      exact Finset.disjoint_left.mp (hQ hT hU hne) ha hb
    · exact Finset.disjoint_left.mp (hf haG hbG hab) he h'e

/-- Each physical edge is still used by at most the original
refinement bound, counting catalogue indices even if sets coincide. -/
theorem expand_catalogue_refinement {I E P : Type*} [DecidableEq E] [DecidableEq P]
    (G : Finset E) (W : Finset I) (boundary : I → Finset E) (f : E → Finset P) (M : ℕ)
    (hW : ∀ T ∈ W, boundary T ⊆ G) (hf : (↑G : Set E).PairwiseDisjoint f)
    (hM : ∀ a ∈ G, (W.filter (fun T => a ∈ boundary T)).card ≤ M) (e : P) :
    (W.filter (fun T => e ∈ (boundary T).biUnion f)).card ≤ M := by
  by_cases h : (W.filter (fun T => e ∈ (boundary T).biUnion f)).Nonempty
  · obtain ⟨T,hT⟩ := h
    obtain ⟨hTW,h⟩ := mem_filter.mp hT
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp h
    have haG := hW T hTW ha
    refine (card_le_card ?_).trans (hM a haG)
    intro U hU
    obtain ⟨hUW,h⟩ := mem_filter.mp hU
    obtain ⟨b,hb,h'e⟩ := mem_biUnion.mp h
    have hba : b = a := by
      by_contra hne
      exact Finset.disjoint_left.mp (hf (hW U hUW hb) haG hne) h'e he
    exact mem_filter.mpr ⟨hUW,hba ▸ hb⟩
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

/-- Original reserve edges stay fixed, while each absorber edge is
replaced by its path. Distinct original edges keep disjoint ownership. -/
theorem physical_route_ownership {V : Type*} (G X : Finset (Sym2 V)) (p : Sym2 V → FourEdgeRoute V)
    (hpaths : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → Disjoint (p e).edges (p f).edges)
    (hX : ∀ e ∈ G, Disjoint (p e).edges X) :
    let f (e : Sym2 V) := if e ∈ G then (p e).edges else {e}
    (↑(G ∪ X) : Set (Sym2 V)).PairwiseDisjoint f := by
  intro f e he e' he' hne
  change Disjoint (f e) (f e')
  by_cases heg : e ∈ G
  · by_cases he'g : e' ∈ G
    · simpa only [f,ite_eq_left heg,ite_eq_left he'g] using hpaths e heg e' he'g hne
    · have he'X := (mem_union.mp he').resolve_left he'g
      simpa only [f,ite_eq_left heg,ite_eq_right he'g] using
        (hX e heg).mono_right (singleton_subset_iff.mpr he'X)
  · by_cases he'g : e' ∈ G
    · have heX := (mem_union.mp he).resolve_left heg
      simpa only [f,ite_eq_right heg,ite_eq_left he'g] using
        ((hX e' he'g).mono_right (singleton_subset_iff.mpr heX)).symm
    · simp [f,heg,he'g,hne]

/-- The expanded demand consists of all routed absorber edges and
exactly the original edges in the selected reserve residual. -/
theorem expanded_residual_edges {V : Type*} (G L : Finset (Sym2 V)) (p : Sym2 V → FourEdgeRoute V)
    (hGL : Disjoint G L) :
    (G ∪ L).biUnion (fun e => if e ∈ G then (p e).edges else {e}) =
      (G.biUnion (fun e => (p e).edges)) ∪ L := by
  ext e
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp h
    by_cases hg : a ∈ G
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a,hg,by simpa only [ite_eq_left hg] using he⟩)
    · have he' : e = a := by simpa [hg] using he
      exact mem_union_right _ (he'.symm ▸ (mem_union.mp ha).resolve_left hg)
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨a,ha,he⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨a,mem_union_left _ ha,by simpa only [ite_eq_left ha] using he⟩
    · have hg : e ∉ G := fun he => Finset.disjoint_left.mp hGL he h
      exact mem_biUnion.mpr ⟨e,mem_union_right _ h,by simp [hg]⟩

end
end DLP.Round11

#print axioms DLP.Round11.expand_catalogue_partition
#print axioms DLP.Round11.expand_catalogue_refinement
#print axioms DLP.Round11.physical_route_ownership
#print axioms DLP.Round11.expanded_residual_edges
