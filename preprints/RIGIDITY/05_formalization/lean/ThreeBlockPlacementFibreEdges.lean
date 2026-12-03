import ThreeBlockPlacementFibrePairs

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] {cell : V → C} {x y a b : C}

def placementFibreEdgeEmbedding (cell : V → C) (x y : C) (hne : x ≠ y) :
    ReserveFibre cell x × ReserveFibre cell y ↪ Sym2 V where
  toFun p := s(p.1.1,p.2.1)
  inj' p q h := by
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    · exact (hne (p.1.2.symm.trans ((congrArg cell h₁).trans q.2.2))).elim

def placementFibreEdges (S : Finset (ReserveFibre cell x × ReserveFibre cell y)) (hne : x ≠ y) :
    Finset (Sym2 V) :=
  S.map (placementFibreEdgeEmbedding cell x y hne)

theorem placement_fibre_edges_as_image (S : Finset (ReserveFibre cell x × ReserveFibre cell y))
    (hne : x ≠ y) :
    placementFibreEdges S hne = (placementFibrePairs S).image (fun p => s(p.1,p.2)) := by
  ext e
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := mem_map.mp he
    exact mem_image.mpr ⟨(p.1.1,p.2.1),mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩
  · intro he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨q,hq,rfl⟩

theorem placement_fibre_edges_disjoint_same
    {S T : Finset (ReserveFibre cell x × ReserveFibre cell y)} (hne : x ≠ y)
    (h : Disjoint S T) :
    Disjoint (placementFibreEdges S hne) (placementFibreEdges T hne) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨p,hp,he⟩ := mem_map.mp he
  obtain ⟨q,hq,hf⟩ := mem_map.mp hf
  have heq := (placementFibreEdgeEmbedding cell x y hne).injective (he.trans hf.symm)
  exact disjoint_left.mp h hp (heq.symm ▸ hq)

theorem placement_fibre_edges_disjoint_pairs [LinearOrder C]
    (S : Finset (ReserveFibre cell x × ReserveFibre cell y))
    (T : Finset (ReserveFibre cell a × ReserveFibre cell b))
    (hxy : x < y) (hab : a < b) (hne : (x,y) ≠ (a,b)) :
    Disjoint (placementFibreEdges S hxy.ne) (placementFibreEdges T hab.ne) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨p,_,he⟩ := mem_map.mp he
  obtain ⟨q,_,hf⟩ := mem_map.mp hf
  have heq : s(p.1.1,p.2.1) = s(q.1.1,q.2.1) := he.trans hf.symm
  rcases Sym2.eq_iff.mp heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact hne (Prod.ext
      (p.1.2.symm.trans ((congrArg cell h₁).trans q.1.2))
      (p.2.2.symm.trans ((congrArg cell h₂).trans q.2.2)))
  · have hx : x = b := p.1.2.symm.trans ((congrArg cell h₁).trans q.2.2)
    have hy : y = a := p.2.2.symm.trans ((congrArg cell h₂).trans q.1.2)
    exact (not_lt_of_ge hab.le) (hx ▸ hy ▸ hxy)

theorem placement_fibre_edges_avoid_used (S : Finset (ReserveFibre cell x × ReserveFibre cell y))
    (hne : x ≠ y) (used : Finset (Sym2 V)) (h : Disjoint S (placementFibreHoles used x y)) :
    Disjoint (placementFibreEdges S hne) used := by
  apply disjoint_left.mpr
  intro e he hu
  obtain ⟨p,hp,rfl⟩ := mem_map.mp he
  exact disjoint_left.mp h hp (mem_filter.mpr ⟨mem_univ _,hu⟩)

#print axioms placement_fibre_edges_as_image
#print axioms placement_fibre_edges_disjoint_same
#print axioms placement_fibre_edges_disjoint_pairs
#print axioms placement_fibre_edges_avoid_used

end

end DLP.PaperC
