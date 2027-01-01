module

public import R14ParityBankCell
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle IntegralAudit

noncomputable section
open Classical

/-- Read the installed mode of a cell using the ordered terminal, left
interface and right interface slots of the physical chain. -/
theorem bank_cell_mode_ordered {V A : Type*} {H : Host V A} {types : Set (Multiset A)}
    (S : Finset (Fin 3)) (root : Fin 3 → Finset (Sym2 V)) (J : Finset (Fin 3) → Finset (Sym2 V))
    (hroot : (S : Set (Fin 3)).PairwiseDisjoint root)
    (hJ : (S.powersetCard 2 : Set (Finset (Fin 3))).PairwiseDisjoint J)
    (hsep : ∀ U ∈ S.powersetCard 2, ∀ i ∈ S, Disjoint (J U) (root i))
    (habs : ∀ U ∈ S.powersetCard 2, IsAbsorber H types (J U) (U.biUnion root))
    (a b d : Bool) (ha : a = true → 0 ∈ S) (hb : b = true → 1 ∈ S) (hd : d = true → 2 ∈ S)
    (hpar : bit a + bit b + bit d = 0 ∨ bit a + bit b + bit d = 2) :
    ∃ F, IsDecomposition H types ((S.powersetCard 2).biUnion J ∪ (if a then root 0 else ∅) ∪
      (if b then root 1 else ∅) ∪ (if d then root 2 else ∅)) F := by
  let flags : Fin 3 → Bool := ![a,b,d]
  have havail (i : Fin 3) : flags i = true → i ∈ S := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
  have hsum : (∑ i, bit (flags i)) = 0 ∨ (∑ i, bit (flags i)) = 2 := by
    rw [Fin.sum_univ_three]
    exact hpar
  obtain ⟨F,hF⟩ := bank_cell_mode_bits S root J hroot hJ hsep habs flags havail hsum
  have huniv : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [huniv,biUnion_insert,biUnion_insert,singleton_biUnion] at hF
  exact ⟨F,by simpa only [union_assoc, show flags 0 = a from rfl, show flags 1 = b from rfl,
    show flags 2 = d from rfl] using hF⟩

end
end DLP.Round14

#print axioms DLP.Round14.bank_cell_mode_ordered
