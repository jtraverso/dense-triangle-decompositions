module

public import R10PhysicalGibbs
public import R10PhysicalStarKL

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

theorem star_face_vertices (C : Complex V) (u : V) (t : Face C) (ht : t ∈ faceStar C u) :
    ∃ a b, C.Tri u a b ∧ t.val = {u,a,b} := by
  obtain ⟨a,b,c,_,_,_,hT⟩ := is3Clique_iff.mp (C.face_valid t.val t.property)
  have hu : u ∈ t.val := (mem_filter.mp ht).2
  rw [hT] at hu
  simp only [mem_insert,mem_singleton] at hu
  have finish (v w : V) (h : t.val = {u,v,w}) : C.Tri u v w ∧ t.val = {u,v,w} := by
    refine ⟨?_,h⟩
    change ({u,v,w} : Finset V) ∈ C.faces
    rw [← h]
    exact t.property
  rcases hu with rfl | rfl | rfl
  · exact ⟨b,c,finish b c hT⟩
  · exact ⟨a,c,finish a c (by ext x; simp only [hT,mem_insert,mem_singleton]; tauto)⟩
  · exact ⟨a,b,finish a b (by ext x; simp only [hT,mem_insert,mem_singleton]; tauto)⟩

theorem star_opposite_exists (C : Complex V) (u : V) (t : ↥(faceStar C u)) :
    ∃ e : UnorderedEdge C, t.val.val = insert u e.val.toFinset := by
  obtain ⟨a,b,hT,he⟩ := star_face_vertices C u t.val t.property
  exact ⟨⟨s(a,b),mem_edgeFinset.mpr (C.tri_adj hT).2.2⟩,by
    rw [he,Sym2.toFinset_mk_eq]⟩

/-- A face in a vertex star is determined by the edge opposite its center. -/
def starOpposite (C : Complex V) (u : V) : ↥(faceStar C u) ↪ UnorderedEdge C where
  toFun t := Classical.choose (star_opposite_exists C u t)
  inj' := by
    intro t z h
    have ht := Classical.choose_spec (star_opposite_exists C u t)
    have hz := Classical.choose_spec (star_opposite_exists C u z)
    apply Subtype.ext
    apply Subtype.ext
    exact ht.trans ((congrArg (fun e : UnorderedEdge C => insert u e.val.toFinset) h).trans hz.symm)

theorem starOpposite_spec (C : Complex V) (u : V) (t : ↥(faceStar C u)) :
    t.val.val = insert u (starOpposite C u t).val.toFinset :=
  Classical.choose_spec (star_opposite_exists C u t)

/-- The absolute potential on the edge opposite the center, summed over
the star, is paid for by the global edge budget with multiplicity one. -/
theorem star_opposite_absolute_budget (C : Complex V) (u : V)
    (p : UnorderedEdge C → ℝ) :
    (∑ t ∈ (faceStar C u).attach, |p (starOpposite C u t)|) ≤ ∑ e, |p e| := by
  calc
    _ = ∑ e ∈ (faceStar C u).attach.map (starOpposite C u), |p e| := by
      simp only [sum_map]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

end
end DLP.R10

#print axioms DLP.R10.star_face_vertices
#print axioms DLP.R10.starOpposite_spec
#print axioms DLP.R10.star_opposite_absolute_budget
