module

public import R11CatalogueModes
public import DLP.IntegralAudit.ParityLedger

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle Round11

noncomputable section
open Classical

/-- A cell with a gadget for each pair can cover zero or two of its
roots. All modes cover the same private edges, and the root and
gadget indices may be arbitrary finite types. -/
theorem bank_cell_mode {V A I : Type*} {H : Host V A} {types : Set (Multiset A)}
    (S : Finset I) (root : I → Finset (Sym2 V)) (J : Finset I → Finset (Sym2 V))
    (hroot : (S : Set I).PairwiseDisjoint root)
    (hJ : (S.powersetCard 2 : Set (Finset I)).PairwiseDisjoint J)
    (hsep : ∀ U ∈ S.powersetCard 2, ∀ i ∈ S, Disjoint (J U) (root i))
    (habs : ∀ U ∈ S.powersetCard 2, IsAbsorber H types (J U) (U.biUnion root))
    (T : Finset I) (hTS : T ⊆ S) (hT : T.card = 0 ∨ T.card = 2) :
    ∃ F, IsDecomposition H types ((S.powersetCard 2).biUnion J ∪ T.biUnion root) F := by
  have hsep' (U : Finset I) (hU : U ∈ S.powersetCard 2) (Q : Finset I) (hQ : Q ∈ S.powersetCard 2) :
      Disjoint (J U) (Q.biUnion root) := by
    apply Finset.disjoint_left.mpr
    intro e he hQe
    obtain ⟨i,hi,hie⟩ := mem_biUnion.mp hQe
    exact Finset.disjoint_left.mp (hsep U hU i ((mem_powersetCard.mp hQ).1 hi)) he hie
  obtain ⟨C,_,_,hC⟩ := routed_catalogue_fixed_modes (S.powersetCard 2) id root J hJ hsep' habs
  have hroot' : (T : Set I).PairwiseDisjoint root := hroot.subset (fun _ h => hTS h)
  rcases hT with h | h
  · have hT' := card_eq_zero.mp h
    subst T
    -- The empty selector activates no pair.
    obtain ⟨F,_,hF⟩ := hC ∅ ∅ (empty_subset _) (by simp) (by simp) (by simp)
    exact ⟨F,by simpa using hF⟩
  · have hm : T ∈ S.powersetCard 2 := mem_powersetCard.mpr ⟨hTS,h⟩
    obtain ⟨F,_,hF⟩ := hC T {T} (singleton_subset_iff.mpr hm) (by simp) (by simp) hroot'
    exact ⟨F,hF⟩

/-- Read the terminal, left-interface and right-interface flags of
R14 §7 as the selector of an installed cell. Unavailable slots must
have a false flag. -/
theorem bank_cell_mode_bits {V A : Type*} {H : Host V A} {types : Set (Multiset A)}
    (S : Finset (Fin 3)) (root : Fin 3 → Finset (Sym2 V)) (J : Finset (Fin 3) → Finset (Sym2 V))
    (hroot : (S : Set (Fin 3)).PairwiseDisjoint root)
    (hJ : (S.powersetCard 2 : Set (Finset (Fin 3))).PairwiseDisjoint J)
    (hsep : ∀ U ∈ S.powersetCard 2, ∀ i ∈ S, Disjoint (J U) (root i))
    (habs : ∀ U ∈ S.powersetCard 2, IsAbsorber H types (J U) (U.biUnion root))
    (b : Fin 3 → Bool) (hslots : ∀ i, b i = true → i ∈ S)
    (hpar : (∑ i, IntegralAudit.bit (b i)) = 0 ∨ (∑ i, IntegralAudit.bit (b i)) = 2) :
    ∃ F, IsDecomposition H types ((S.powersetCard 2).biUnion J ∪
      (univ : Finset (Fin 3)).biUnion (fun i => if b i then root i else ∅)) F := by
  let T := (univ : Finset (Fin 3)).filter (fun i => b i = true)
  have hTS : T ⊆ S := fun i hi => hslots i (mem_filter.mp hi).2
  have hc : T.card = ∑ i, IntegralAudit.bit (b i) := by
    simp [T,IntegralAudit.bit,sum_boole]
  obtain ⟨F,hF⟩ := bank_cell_mode S root J hroot hJ hsep habs T hTS (hc.symm ▸ hpar)
  refine ⟨F,?_⟩
  have heq : T.biUnion root = (univ : Finset (Fin 3)).biUnion (fun i => if b i then root i else ∅) := by
    ext e
    simp only [T,mem_biUnion,mem_filter,mem_univ,true_and]
    refine ⟨?_,?_⟩
    · rintro ⟨i,hi,he⟩
      exact ⟨i,by simpa [hi] using he⟩
    · rintro ⟨i,he⟩
      cases hi : b i
      · simp [hi] at he
      · exact ⟨i,hi,by simpa [hi] using he⟩
  exact heq ▸ hF

end
end DLP.Round14

#print axioms DLP.Round14.bank_cell_mode
#print axioms DLP.Round14.bank_cell_mode_bits
