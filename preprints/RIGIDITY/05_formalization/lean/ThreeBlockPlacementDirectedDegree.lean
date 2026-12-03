import ThreeBlockPlacementType
import ThreeBlockRecordDecomposition

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

/-- The directed degree toward one cell counts only edges that go
to that cell. -/
def placementDirectedDegree {V C : Type*} [Fintype V] (cell : V → C)
    (B : Finset (Sym2 V)) (u : V) (y : C) : ℕ :=
  (univ.filter (fun v => cell v = y ∧ s(u,v) ∈ B)).card

/-- Each used edge from a fixed root to a different cell corresponds
to a triangle through that root and that cell. The multiplicity is
one even when earlier placements have used an arbitrary orientation. -/
theorem placement_directed_degree_of_packing {V C I : Type*} [Fintype V]
    (H : Host V I) (F : Set (Multiset I)) (cell : V → C)
    (D : Finset (Finset V)) (hD : IsDecomposition H F (D.biUnion triEdges) D)
    (u : V) (y : C) (hy : cell u ≠ y)
    (hUnique : ∀ T ∈ D, Set.InjOn cell T) :
    placementDirectedDegree cell (D.biUnion triEdges) u y =
      (D.filter (fun T => u ∈ T ∧ ∃ v ∈ T, cell v = y)).card := by
  let left := univ.filter (fun v => cell v = y ∧ s(u,v) ∈ D.biUnion triEdges)
  let right := D.filter (fun T => u ∈ T ∧ ∃ v ∈ T, cell v = y)
  let owner (v : left) := recordOwner D s(u,v.1)
  have hV (v : left) : cell v.1 = y ∧ s(u,v.1) ∈ D.biUnion triEdges :=
    (mem_filter.mp v.2).2
  have hTo (v : left) : owner v ∈ D ∧ s(u,v.1) ∈ triEdges (owner v) :=
    recordOwner_spec (hD.exists_mem (hV v).2)
  have hMap (v : left) : owner v ∈ right := by
    obtain ⟨hu,hv,_⟩ := mem_triEdges.mp (hTo v).2
    exact mem_filter.mpr ⟨(hTo v).1,hu,v.1,hv,(hV v).1⟩
  let f : left → right := fun v => ⟨owner v,hMap v⟩
  have hi : Function.Injective f := by
    intro v w h
    have he : owner v = owner w := congrArg Subtype.val h
    have hv := (mem_triEdges.mp (hTo v).2).2.1
    have hw := (mem_triEdges.mp (hTo w).2).2.1
    exact Subtype.ext (hUnique (owner v) (hTo v).1 hv (he.symm ▸ hw) ((hV v).1.trans (hV w).1.symm))
  have hs : Function.Surjective f := by
    intro T
    obtain ⟨hT,hu,v,hv,hvy⟩ := mem_filter.mp T.2
    have huv : u ≠ v := fun h => hy ((congrArg cell h).trans hvy)
    have he : s(u,v) ∈ triEdges T.1 := mem_triEdges.mpr ⟨hu,hv,huv⟩
    let a : left := ⟨v,mem_filter.mpr ⟨mem_univ _,hvy,mem_biUnion.mpr ⟨T.1,hT,he⟩⟩⟩
    exact ⟨a,Subtype.ext (hD.unique (hTo a).1 hT (hTo a).2 he)⟩
  exact (Fintype.card_coe left).symm.trans
    ((Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).trans (Fintype.card_coe right))

/-- Prefix placement increases a directed degree only by the
contribution of the newly placed packing. -/
theorem placement_directed_degree_union_le {V C : Type*} [Fintype V] (cell : V → C)
    (old new : Finset (Sym2 V)) (u : V) (y : C) :
    placementDirectedDegree cell (old ∪ new) u y ≤
      placementDirectedDegree cell old u y + placementDirectedDegree cell new u y := by
  unfold placementDirectedDegree
  have he : (univ.filter (fun v => cell v = y ∧ s(u,v) ∈ old ∪ new)) =
      (univ.filter (fun v => cell v = y ∧ s(u,v) ∈ old)) ∪
      (univ.filter (fun v => cell v = y ∧ s(u,v) ∈ new)) := by
    ext v
    simp only [mem_union,mem_filter,mem_univ,true_and,and_or_left]
  rw [he]
  exact card_union_le _ _

/-- The table-switch exclusion is the directed degree toward the
other cell. This form agrees with the physical used-edge set. -/
theorem placement_cell_partners_degree {V C : Type*} [Fintype V] (cell : V → C)
    (B : Finset (Sym2 V)) (u : V) (y : C) :
    (placementPartners (placementCellPairs cell B (cell u) y) Prod.snd Prod.fst u).card =
      placementDirectedDegree cell B u y := by
  unfold placementDirectedDegree
  congr 1
  ext v
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hPair,he⟩ := mem_image.mp h
    obtain ⟨hMember,hu⟩ := mem_filter.mp hPair
    obtain ⟨hPhys,_,hy⟩ := mem_filter.mp hMember
    obtain ⟨_,hB⟩ := mem_filter.mp hPhys
    change a = u at hu
    change b = v at he
    subst a
    subst b
    exact mem_filter.mpr ⟨mem_univ _,hy,hB⟩
  · intro h
    obtain ⟨_,hy,hB⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hB⟩,rfl,hy⟩,rfl⟩,rfl⟩

theorem placement_cell_partners_degree_reverse {V C : Type*} [Fintype V] (cell : V → C)
    (B : Finset (Sym2 V)) (u : V) (x : C) :
    (placementPartners (placementCellPairs cell B x (cell u)) Prod.fst Prod.snd u).card =
      placementDirectedDegree cell B u x := by
  unfold placementDirectedDegree
  congr 1
  ext v
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hPair,he⟩ := mem_image.mp h
    obtain ⟨hMember,hu⟩ := mem_filter.mp hPair
    obtain ⟨hPhys,hx,_⟩ := mem_filter.mp hMember
    obtain ⟨_,hB⟩ := mem_filter.mp hPhys
    change b = u at hu
    change a = v at he
    subst b
    subst a
    exact mem_filter.mpr ⟨mem_univ _,hx,by rwa [Sym2.eq_swap]⟩
  · intro h
    obtain ⟨_,hx,hB⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨(v,u),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rwa [Sym2.eq_swap]⟩,hx,rfl⟩,rfl⟩,rfl⟩

#print axioms placement_cell_partners_degree
#print axioms placement_cell_partners_degree_reverse

#print axioms placement_directed_degree_of_packing
#print axioms placement_directed_degree_union_le

end

end DLP.PaperC
