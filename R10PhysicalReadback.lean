module

public import R10CompletionLowerBound

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle

noncomputable section
open Classical

variable {V A : Type*} [Fintype V]

/-- The completion step preserves literal readback of the greedy
packing. Each cover-down face uses an edge outside the greedy host,
and the residual reserve is supported entirely outside it. -/
theorem physical_prefix_readback {H : Host V A} {types : Set (Multiset A)}
    (F J : Finset (Sym2 V)) (pre cover reserve : Finset (Finset V))
    (hpre : ∀ T ∈ pre, triEdges T ⊆ F)
    (hcover : ∀ T ∈ cover, ∃ e ∈ triEdges T, e ∉ F)
    (hreserve : IsDecomposition H types J reserve) (hJ : Disjoint J F) :
    ((pre ∪ cover ∪ reserve).image triEdges).filter (· ⊆ F) = pre.image triEdges := by
  ext U
  constructor
  · intro h
    obtain ⟨hi,hF⟩ := mem_filter.mp h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hi
    rcases mem_union.mp hT with hT | hr
    · rcases mem_union.mp hT with hp | hc
      · exact mem_image.mpr ⟨T,hp,rfl⟩
      · obtain ⟨e,he,hn⟩ := hcover T hc
        exact (hn (hF he)).elim
    · have hcard := card_triEdges_three (hreserve.1 T hr).1
      obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (triEdges T).card)
      have hj : e ∈ J := hreserve.2.2 ▸ mem_biUnion.mpr ⟨T,hr,he⟩
      exact (Finset.disjoint_left.mp hJ hj (hF he)).elim
  · intro h
    obtain ⟨T,hp,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨T,mem_union_left _ (mem_union_left _ hp),rfl⟩,hpre T hp⟩

end
end DLP.R10

#print axioms DLP.R10.physical_prefix_readback
