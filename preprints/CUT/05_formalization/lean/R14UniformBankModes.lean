module

public import R14BankPairBudget

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle IntegralAudit

noncomputable section
open Classical

/-- The fixed bank geometry works for every selector of the prescribed
parity. Disjointness is required only once, for all installed roots. -/
theorem uniform_modes_of_installed_bank {V A : Type*} {H : Host V A} {types : Set (Multiset A)}
    (m h : ℕ) (hh : h ≤ m) (u v : ℕ → Finset (Sym2 V))
    (J : ℕ → Finset (Fin 3) → Finset (Sym2 V)) :
    let n := bankLength m h
    let S := bankCellSlots m h
    let p (i : ℕ) := ((S i).powersetCard 2).biUnion (J i)
    let root (i : ℕ) : Fin 3 → Finset (Sym2 V) := ![u i,v i,v (i+1)]
    (∀ i ∈ range n, (S i : Set (Fin 3)).PairwiseDisjoint (root i)) →
    (∀ i ∈ range n, ((S i).powersetCard 2 : Set (Finset (Fin 3))).PairwiseDisjoint (J i)) →
    (∀ i ∈ range n, ∀ U ∈ (S i).powersetCard 2, ∀ j ∈ S i, Disjoint (J i U) (root i j)) →
    (∀ i ∈ range n, ∀ U ∈ (S i).powersetCard 2, IsAbsorber H types (J i U) (U.biUnion (root i))) →
    (↑((range n).disjSum ((Ico 1 n).disjSum (bankTerminalSlots m h))) :
      Set (ℕ ⊕ (ℕ ⊕ ℕ))).PairwiseDisjoint (Sum.elim p (Sum.elim v u)) →
    ∀ Q ⊆ range m, Q.card % 2 = h % 2 →
      ∃ F, IsDecomposition H types (((range n).biUnion p ∪ (Ico 1 n).biUnion v) ∪
        (bankRequests m h Q).biUnion u) F := by
  intro n S p root hroot hJ hsep habs hdis Q hQ hpar
  have hterminal (i : ℕ) (hi : i ∈ bankRequests m h Q) : (0 : Fin 3) ∈ S i := by
    exact mem_filter.mpr ⟨mem_univ _,Or.inl ⟨rfl,bank_requests_subset_terminal_slots m h Q hi⟩⟩
  have hleft (i : ℕ) (_ : i ∈ range n) (hi : i ≠ 0) : (1 : Fin 3) ∈ S i :=
    mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl ⟨rfl,by omega⟩)⟩
  have hright (i : ℕ) (hi : i ∈ range n) (hi' : i+1 ≠ n) : (2 : Fin 3) ∈ S i := by
    have hi := mem_range.mp hi
    change i+1 ≠ bankLength m h at hi'
    change i < bankLength m h at hi
    exact mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inr ⟨rfl,by omega⟩)⟩
  refine bank_mode_from_installed_pairs m h hh Q hQ hpar u v S J
    hroot hJ hsep habs hterminal hleft hright (hdis.subset ?_)
  intro j hj
  rcases j with j | (j | j)
  · simpa only [mem_coe, inl_mem_disjSum] using hj
  · simpa only [mem_coe, inr_mem_disjSum, inl_mem_disjSum] using hj
  · simp only [mem_coe,inr_mem_disjSum] at hj ⊢
    exact bank_requests_subset_terminal_slots m h Q hj

end
end DLP.Round14

#print axioms DLP.Round14.uniform_modes_of_installed_bank
