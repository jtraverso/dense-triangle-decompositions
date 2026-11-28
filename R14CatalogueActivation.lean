module

public import RequestProject.TypedTriangle.Absorb

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle

noncomputable section
open Classical

/-- Activate selected catalogue entries, then use a bank mode to
cover the remaining terminals. Unselected ordinary roots may overlap
freely; only the chosen roots must partition the ordinary demand. -/
theorem activate_catalogue_with_bank {V A I : Type*} {H : Host V A} {types : Set (Multiset A)}
    (W Q : Finset I) (hQ : Q ⊆ W) (J root terminal : I → Finset (Sym2 V))
    (B E : Finset (Sym2 V)) (hE : Q.biUnion root = E)
    (hroot : (Q : Set I).PairwiseDisjoint root)
    (hpieces : (W : Set I).PairwiseDisjoint (fun i => J i ∪ terminal i))
    (hsep : ∀ i ∈ W, ∀ j ∈ W, Disjoint (J i ∪ terminal i) (root j))
    (hB : Disjoint B (W.biUnion (fun i => J i ∪ terminal i ∪ root i)))
    (habs : ∀ i ∈ W, IsAbsorber H types (J i) (root i ∪ terminal i))
    {bank : Finset (Finset V)} (hbank : IsDecomposition H types (B ∪ (W \ Q).biUnion terminal) bank) :
    ∃ D, IsDecomposition H types ((B ∪ W.biUnion (fun i => J i ∪ terminal i)) ∪ E) D := by
  let used (i : I) := J i ∪ if i ∈ Q then root i ∪ terminal i else ∅
  have hmode (i : I) (hi : i ∈ W) : ∃ D, IsDecomposition H types (used i) D := by
    by_cases h : i ∈ Q
    · simpa [used,h] using (habs i hi).2.2
    · simpa [used,h] using (habs i hi).2.1
  choose! C hC using hmode
  have hused (i : I) : used i ⊆ J i ∪ terminal i ∪ root i := by
    by_cases hi : i ∈ Q <;> simp [used,hi,union_left_comm,union_comm,union_assoc]
  have hdis (i j : I) (hi : i ∈ W) (hj : j ∈ W) (hne : i ≠ j) : Disjoint (used i) (used j) := by
    have ho (a b : I) : used a ⊆ (J a ∪ terminal a) ∪ (if a ∈ Q then root a else ∅) := by
      by_cases h : a ∈ Q <;> simp [used,h,union_left_comm,union_comm,union_assoc]
    apply Finset.disjoint_of_subset_left (ho i j)
    apply Finset.disjoint_of_subset_right (ho j i)
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hpieces hi hj hne,?_⟩,
      disjoint_union_right.mpr ⟨?_,?_⟩⟩
    · by_cases h : j ∈ Q <;> simp [h,hsep i hi j hj]
    · by_cases h : i ∈ Q <;> simp [h,(hsep j hj i hi).symm]
    · by_cases h : i ∈ Q <;> by_cases h' : j ∈ Q <;> simp [h,h']
      exact hroot h h' hne
  have hcat := isDecomposition_biUnion W used C hC (fun i hi j hj hne => hdis i j hi hj hne)
  have hDis : Disjoint (B ∪ (W \ Q).biUnion terminal) (W.biUnion used) := by
    apply disjoint_union_left.mpr
    constructor
    · apply hB.mono_right
      intro e he
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨i,hi,hused i he⟩
    · apply Finset.disjoint_left.mpr
      intro e he hf
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      obtain ⟨j,hj,hf⟩ := mem_biUnion.mp hf
      obtain ⟨hi,hiQ⟩ := mem_sdiff.mp hi
      by_cases h : i = j
      · subst j
        have hf' : e ∈ J i := by simpa [used,hiQ] using hf
        exact Finset.disjoint_left.mp (habs i hi).1 hf' (mem_union_right _ he)
      · have h' := hused j hf
        rcases mem_union.mp h' with h' | h'
        · exact Finset.disjoint_left.mp (hpieces hi hj h) (mem_union_right _ he) h'
        · exact Finset.disjoint_left.mp (hsep i hi j hj) (mem_union_right _ he) h'
  have heq : (B ∪ (W \ Q).biUnion terminal) ∪ W.biUnion used =
      (B ∪ W.biUnion (fun i => J i ∪ terminal i)) ∪ E := by
    ext e
    simp only [mem_union,mem_biUnion,mem_sdiff,← hE]
    constructor
    · rintro ((h | ⟨i,⟨hi,_⟩,h⟩) | ⟨i,hi,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨i,hi,Or.inr h⟩)
      · by_cases hiQ : i ∈ Q
        · simp only [used,if_pos hiQ,mem_union] at h
          exact h.elim (fun h => Or.inl (Or.inr ⟨i,hi,Or.inl h⟩))
            (fun h => h.elim (fun h => Or.inr ⟨i,hiQ,h⟩) (fun h => Or.inl (Or.inr ⟨i,hi,Or.inr h⟩)))
        · simp only [used,if_neg hiQ,union_empty] at h
          exact Or.inl (Or.inr ⟨i,hi,Or.inl h⟩)
    · rintro ((h | ⟨i,hi,hj | ht⟩) | ⟨i,hi,hr⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨i,hi,mem_union_left _ hj⟩
      · by_cases hiQ : i ∈ Q
        · exact Or.inr ⟨i,hi,by simp [used,hiQ,ht]⟩
        · exact Or.inl (Or.inr ⟨i,⟨hi,hiQ⟩,ht⟩)
      · exact Or.inr ⟨i,hQ hi,by simp [used,hi,hr]⟩
  exact ⟨bank ∪ W.biUnion C,heq ▸ hbank.union hcat hDis⟩

end
end DLP.Round14

#print axioms DLP.Round14.activate_catalogue_with_bank
