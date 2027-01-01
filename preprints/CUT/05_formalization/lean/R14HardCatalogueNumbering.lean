module

public import R14HardCatalogueCardParity

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle

noncomputable section
open Classical

/-- Fix the numbering of the hard entries before making any selection.
Every hard subselection then uses the same numbering. -/
theorem hard_catalogue_numbering {I : Type*} (W : Finset I) (fallback : I) :
    ∃ f : ℕ → I, ((range W.card).image f = W) ∧
      Set.InjOn f (range W.card : Set ℕ) := by
  let e : ↥W ≃ Fin W.card :=
    (Fintype.equivFin ↥W).trans (finCongr (Fintype.card_coe W))
  let f (i : ℕ) : I := if hi : i < W.card then (e.symm ⟨i,hi⟩).val else fallback
  refine ⟨f,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      simpa only [f,dite_eq_left (mem_range.mp hi)] using (e.symm ⟨i,mem_range.mp hi⟩).property
    · intro hx
      let i := e ⟨x,hx⟩
      exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,by simp [f,i]⟩
  · intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have he : e.symm ⟨i,hi'⟩ = e.symm ⟨j,hj'⟩ :=
      Subtype.ext (by simpa only [f,dite_eq_left hi',dite_eq_left hj'] using hij)
    exact congrArg Fin.val (e.symm.injective he)

/-- Transport a hard selector and its ordinary edge partition to the
interval used by the fixed parity bank. -/
theorem number_hard_selector {V : Type} [Fintype V] (C : Complex V)
    (W Q : Finset (Finset V)) (hQ : Q ⊆ W) (h : ℕ)
    (hpar : decompositionParity (hardMark C) Q = (h : ZMod 2))
    (m : ℕ) (f : ℕ → Finset V)
    (hf : (range m).image f = W.filter (fun T => T ∈ hardLayer C 4))
    (hinj : Set.InjOn f (range m : Set ℕ)) :
    ∃ A : Finset ℕ, A ⊆ range m ∧ A.card % 2 = h % 2 ∧
      A.image f = Q.filter (fun T => T ∈ hardLayer C 4) ∧
      A.biUnion (triEdges ∘ f) = (Q.filter (fun T => T ∈ hardLayer C 4)).biUnion triEdges ∧
      ((Q : Set (Finset V)).PairwiseDisjoint triEdges →
        (A : Set ℕ).PairwiseDisjoint (triEdges ∘ f)) := by
  let A := (range m).filter (fun i => f i ∈ Q)
  have hA : A ⊆ range m := filter_subset _ _
  have ha : A.image f = Q.filter (fun T => T ∈ hardLayer C 4) := by
    ext T
    constructor
    · intro hT
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
      have hmem : f i ∈ W.filter (fun T => T ∈ hardLayer C 4) :=
        hf ▸ mem_image_of_mem f (hA hi)
      exact mem_filter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hmem).2⟩
    · intro hT
      obtain ⟨hTQ,hTh⟩ := mem_filter.mp hT
      have hmem : T ∈ (range m).image f := hf.symm ▸ mem_filter.mpr ⟨hQ hTQ,hTh⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hTQ⟩)
  refine ⟨A,hA,?_,ha,?_,?_⟩
  · rw [← card_image_of_injOn (hinj.mono (fun i hi => hA hi)),ha]
    exact (hard_catalogue_card_parity C Q h).mp hpar
  · rw [← ha,image_biUnion,Function.comp_def]
  · intro hdis i hi j hj hij
    exact hdis (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (fun he => hij (hinj (hA hi) (hA hj) he))

end
end DLP.Round14

#print axioms DLP.Round14.hard_catalogue_numbering
#print axioms DLP.Round14.number_hard_selector
