module

public import R14CatalogueActivation
public import R14ParityBankChain

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle IntegralAudit

noncomputable section
open Classical

/-- Use the bank mode in R14 §7 to activate the hard catalogue entries.
The optional dummy terminal is part of the fixed reserve for every mode. -/
theorem activate_hard_catalogue_with_bank {V A : Type*} {H : Host V A}
    {types : Set (Multiset A)}
    (m h : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ range m)
    (J root terminal : ℕ → Finset (Sym2 V)) (P E : Finset (Sym2 V))
    (hE : Q.biUnion root = E) (hroot : (Q : Set ℕ).PairwiseDisjoint root)
    (hpieces : (range m : Set ℕ).PairwiseDisjoint (fun i => J i ∪ terminal i))
    (hsep : ∀ i ∈ range m, ∀ j ∈ range m, Disjoint (J i ∪ terminal i) (root j))
    (habs : ∀ i ∈ range m, IsAbsorber H types (J i) (root i ∪ terminal i))
    {bank : Finset (Finset V)}
    (hbank : IsDecomposition H types (P ∪ (bankRequests m h Q).biUnion terminal) bank) :
    let B := P ∪ (if (m-h)%2 = 1 then terminal m else ∅)
    Disjoint B ((range m).biUnion (fun i => J i ∪ terminal i ∪ root i)) →
    ∃ D, IsDecomposition H types ((B ∪ (range m).biUnion (fun i => J i ∪ terminal i)) ∪ E) D := by
  intro B hB
  have hBmode : IsDecomposition H types (B ∪ ((range m) \ Q).biUnion terminal) bank := by
    dsimp only [B]
    unfold bankRequests at hbank
    rw [union_biUnion] at hbank
    by_cases hd : (m-h)%2 = 1
    · simpa [hd,union_assoc,union_left_comm,union_comm] using hbank
    · simpa [hd] using hbank
  have hinst : instDecidableEqNat = Classical.decEq ℕ := Subsingleton.elim _ _
  rw [hinst] at hBmode
  exact activate_catalogue_with_bank (range m) Q hQ J root terminal _ E hE hroot
    hpieces hsep hB habs hBmode

end
end DLP.Round14

#print axioms DLP.Round14.activate_hard_catalogue_with_bank
