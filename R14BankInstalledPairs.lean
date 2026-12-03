module

public import R14PhysicalBankChain
public import R14OrderedBankCell

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle IntegralAudit

noncomputable section
open Classical

/-- Take the global bank mode directly from the absorbers installed for
the available root pairs of each cell. -/
theorem bank_mode_from_installed_pairs {V A : Type*} {H : Host V A} {types : Set (Multiset A)}
    (m h : ℕ) (hh : h ≤ m) (Q : Finset ℕ) (hQ : Q ⊆ range m)
    (hpar : Q.card % 2 = h % 2) (u v : ℕ → Finset (Sym2 V))
    (S : ℕ → Finset (Fin 3)) (J : ℕ → Finset (Fin 3) → Finset (Sym2 V)) :
    let n := bankLength m h
    let p (i : ℕ) := ((S i).powersetCard 2).biUnion (J i)
    let root (i : ℕ) : Fin 3 → Finset (Sym2 V) := ![u i,v i,v (i+1)]
    (∀ i ∈ range n, ((S i : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (root i)) →
    (∀ i ∈ range n, (↑((S i).powersetCard 2) : Set (Finset (Fin 3))).PairwiseDisjoint (J i)) →
    (∀ i ∈ range n, ∀ U ∈ (S i).powersetCard 2, ∀ j ∈ S i, Disjoint (J i U) (root i j)) →
    (∀ i ∈ range n, ∀ U ∈ (S i).powersetCard 2, IsAbsorber H types (J i U) (U.biUnion (root i))) →
    (∀ i ∈ bankRequests m h Q, (0 : Fin 3) ∈ S i) →
    (∀ i ∈ range n, i ≠ 0 → (1 : Fin 3) ∈ S i) →
    (∀ i ∈ range n, i+1 ≠ n → (2 : Fin 3) ∈ S i) →
    (↑((range n).disjSum ((Ico 1 n).disjSum (bankRequests m h Q))) :
      Set (ℕ ⊕ (ℕ ⊕ ℕ))).PairwiseDisjoint (Sum.elim p (Sum.elim v u)) →
    ∃ F, IsDecomposition H types ((range n).biUnion p ∪ (Ico 1 n).biUnion v ∪
      (bankRequests m h Q).biUnion u) F := by
  intro n p root hroot hJ hsep habs hterm hleft hright hdis
  refine bank_physical_mode m h hh Q hQ hpar p u v hdis ?_
  intro i hi a b d ha hb hd hpar
  have h₀ : a = true → (0 : Fin 3) ∈ S i := fun h => hterm i (ha h)
  have h₁ : b = true → (1 : Fin 3) ∈ S i :=
    fun h => hleft i hi (fun e => Bool.noConfusion (h.symm.trans (hb e)))
  have h₂ : d = true → (2 : Fin 3) ∈ S i :=
    fun h => hright i hi (fun e => Bool.noConfusion (h.symm.trans (hd e)))
  exact bank_cell_mode_ordered (S i) (root i) (J i) (hroot i hi) (hJ i hi)
    (hsep i hi) (habs i hi) a b d h₀ h₁ h₂ hpar

end
end DLP.Round14

#print axioms DLP.Round14.bank_mode_from_installed_pairs
