module

public import R14UniformBankModes
public import Mathlib.Data.Finset.Sum

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle IntegralAudit

noncomputable section
open Classical

private theorem disjoint_slot_families {I J E : Type*} (A : Finset I) (B : Finset J)
    (f : I → Finset E) (g : J → Finset E)
    (hf : (A : Set I).PairwiseDisjoint f) (hg : (B : Set J).PairwiseDisjoint g)
    (hfg : ∀ i ∈ A, ∀ j ∈ B, Disjoint (f i) (g j)) :
    (A.disjSum B : Set (I ⊕ J)).PairwiseDisjoint (Sum.elim f g) := by
  intro i hi j hj hne
  rcases i with i | i <;> rcases j with j | j
  · exact hf (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj) (fun h => hne (congrArg Sum.inl h))
  · exact hfg i (inl_mem_disjSum.mp hi) j (inr_mem_disjSum.mp hj)
  · exact (hfg j (inl_mem_disjSum.mp hj) i (inr_mem_disjSum.mp hi)).symm
  · exact hg (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj) (fun h => hne (congrArg Sum.inr h))

/-- All local and global bank disjointness obligations follow from the
protected root graph and the pairwise disjoint newly placed gadgets. -/
theorem uniform_modes_of_protected_bank_pairs {V A : Type*} {H : Host V A} {types : Set (Multiset A)}
    (m h : ℕ) (hh : h ≤ m) (t v : ℕ → Finset (Sym2 V))
    (J : (ℕ × Finset (Fin 3)) → Finset (Sym2 V)) (E : Finset (Sym2 V)) :
    let n := bankLength m h
    let T := bankTerminalSlots m h
    let I := Ico 1 n
    let S := bankCellSlots m h
    let p (i : ℕ) := ((S i).powersetCard 2).biUnion (fun U => J (i,U))
    let root (i : ℕ) : Fin 3 → Finset (Sym2 V) := ![t i,v i,v (i+1)]
    (∀ i ∈ T, t i ⊆ E) → (∀ i ∈ I, v i ⊆ E) →
    (T : Set ℕ).PairwiseDisjoint t → (I : Set ℕ).PairwiseDisjoint v →
    (∀ i ∈ T, ∀ j ∈ I, Disjoint (t i) (v j)) →
    (bankPairIndices m h : Set (ℕ × Finset (Fin 3))).PairwiseDisjoint J →
    (∀ i ∈ range n, ∀ U ∈ (S i).powersetCard 2, Disjoint (J (i,U)) E) →
    (∀ i ∈ range n, ∀ U ∈ (S i).powersetCard 2, IsAbsorber H types (J (i,U)) (U.biUnion (root i))) →
    ∀ Q ⊆ range m, Q.card % 2 = h % 2 →
      ∃ F, IsDecomposition H types (((range n).biUnion p ∪ I.biUnion v) ∪
        (bankRequests m h Q).biUnion t) F := by
  intro n T I S p root ht hv hT hI hTI hJ hJE hAbs
  let rootTag (i : ℕ) : Fin 3 → ℕ ⊕ ℕ := ![Sum.inr i,Sum.inl i,Sum.inl (i+1)]
  let readRoot : ℕ ⊕ ℕ → Finset (Sym2 V) := Sum.elim v t
  have htag (i : ℕ) (hi : i ∈ range n) (j : Fin 3) (hj : j ∈ S i) : rootTag i j ∈ I.disjSum T := by
    have hi' := mem_range.mp hi
    change i < bankLength m h at hi'
    simp only [S,bankCellSlots,mem_filter,mem_univ,true_and] at hj
    rcases hj with ⟨rfl,hj⟩ | ⟨rfl,hj⟩ | ⟨rfl,hj⟩
    · exact inr_mem_disjSum.mpr hj
    · exact inl_mem_disjSum.mpr (mem_Ico.mpr ⟨hj,hi'⟩)
    · exact inl_mem_disjSum.mpr (mem_Ico.mpr ⟨by omega,hj⟩)
  have hinj (i : ℕ) : Function.Injective (rootTag i) := by
    intro j k he
    fin_cases j <;> fin_cases k <;> simp [rootTag] at he ⊢
  have hread (i : ℕ) (j : Fin 3) : readRoot (rootTag i j) = root i j := by
    fin_cases j <;> rfl
  have hroots : (I.disjSum T : Set (ℕ ⊕ ℕ)).PairwiseDisjoint readRoot :=
    disjoint_slot_families I T v t hI hT (fun j hj i hi => (hTI i hi j hj).symm)
  have hreadE (k : ℕ ⊕ ℕ) (hk : k ∈ I.disjSum T) : readRoot k ⊆ E := by
    rcases k with k | k
    · exact hv k (inl_mem_disjSum.mp hk)
    · exact ht k (inr_mem_disjSum.mp hk)
  have hpair (i : ℕ) (hi : i ∈ range n) (U : Finset (Fin 3)) (hU : U ∈ (S i).powersetCard 2) :
      (i,U) ∈ bankPairIndices m h :=
    mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hU⟩
  have hpDis : (range n : Set ℕ).PairwiseDisjoint p := by
    intro i hi j hj hij
    apply (disjoint_biUnion_left _ _ _).mpr
    intro U hU
    apply (disjoint_biUnion_right _ _ _).mpr
    intro W hW
    exact hJ (hpair i hi U hU) (hpair j hj W hW) (fun e => hij (congrArg Prod.fst e))
  have hpSep (i : ℕ) (hi : i ∈ range n) (k : ℕ ⊕ ℕ) (hk : k ∈ I.disjSum T) :
      Disjoint (p i) (readRoot k) :=
    (disjoint_biUnion_left _ _ _).mpr (fun U hU => (hJE i hi U hU).mono_right (hreadE k hk))
  refine uniform_modes_of_installed_bank m h hh t v (fun i U => J (i,U)) ?_ ?_ ?_ hAbs
    (disjoint_slot_families (range n) (I.disjSum T) p readRoot hpDis hroots hpSep)
  · intro i hi j hj k hk hne
    change Disjoint (root i j) (root i k)
    rw [← hread i j,← hread i k]
    exact hroots (htag i hi j hj) (htag i hi k hk) (fun e => hne (hinj i e))
  · intro i hi U hU W hW hne
    exact hJ (hpair i hi U hU) (hpair i hi W hW) (fun e => hne (congrArg Prod.snd e))
  · intro i hi U hU j hj
    apply (hJE i hi U hU).mono_right
    change root i j ⊆ E
    rw [← hread i j]
    exact hreadE _ (htag i hi j hj)

end
end DLP.Round14

#print axioms DLP.Round14.uniform_modes_of_protected_bank_pairs
