module

public import RequestProject.TypedTriangle.Absorb

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle

noncomputable section
open Classical

variable {V I : Type*} {H : Host V I} {F : Set (Multiset I)}

/-- Replace the partner root of a pair gadget with its private absorber.
The resulting absorber pays for the pair gadget and the partner edges. -/
theorem absorb_pair_via_partner {J A P Q : Finset (Sym2 V)}
    (hJ : IsAbsorber H F J (P ∪ Q)) (hA : IsAbsorber H F A Q)
    (hJA : Disjoint J A) (hAP : Disjoint A P) (hPQ : Disjoint P Q) :
    IsAbsorber H F (J ∪ (A ∪ Q)) P ∧
      (J ∪ (A ∪ Q)).card = J.card+A.card+Q.card := by
  obtain ⟨hJr,⟨D₀,hD₀⟩,⟨D₁,hD₁⟩⟩ := hJ
  obtain ⟨hAQ,⟨S₀,hS₀⟩,⟨S₁,hS₁⟩⟩ := hA
  obtain ⟨hJP,hJQ⟩ := disjoint_union_right.mp hJr
  have hsep := disjoint_union_right.mpr ⟨hJA,hJQ⟩
  refine ⟨⟨?_,⟨_,hD₀.union hS₁ hsep⟩,⟨D₁ ∪ S₀,?_⟩⟩,?_⟩
  · exact disjoint_union_left.mpr ⟨hJP,disjoint_union_left.mpr ⟨hAP,hPQ.symm⟩⟩
  · rw [show J ∪ (A ∪ Q) ∪ P = (J ∪ (P ∪ Q)) ∪ A by ac_rfl]
    apply hD₁.union hS₀
    exact disjoint_union_left.mpr ⟨hJA,disjoint_union_left.mpr ⟨hAP.symm,hAQ.symm⟩⟩
  · rw [card_union_of_disjoint hsep,card_union_of_disjoint hAQ,Nat.add_assoc]

/-- Two private pair gadgets with a common partner yield the two modes
of a transformer. Each mode covers the common root once. -/
theorem pair_gadgets_transform {J K P Q R : Finset (Sym2 V)}
    (hJ : IsAbsorber H F J (P ∪ Q)) (hK : IsAbsorber H F K (Q ∪ R))
    (hJK : Disjoint J K) (hJR : Disjoint J R) (hKP : Disjoint K P)
    (hPQ : Disjoint P Q) (hQR : Disjoint Q R) :
    IsTransformer H F (J ∪ K ∪ Q) P R ∧
      (J ∪ K ∪ Q).card = J.card+K.card+Q.card := by
  obtain ⟨hJr,⟨D₀,hD₀⟩,⟨D₁,hD₁⟩⟩ := hJ
  obtain ⟨hKr,⟨S₀,hS₀⟩,⟨S₁,hS₁⟩⟩ := hK
  obtain ⟨hJP,hJQ⟩ := disjoint_union_right.mp hJr
  obtain ⟨hKQ,hKR⟩ := disjoint_union_right.mp hKr
  refine ⟨⟨?_,?_,⟨D₁ ∪ S₀,?_⟩,⟨D₀ ∪ S₁,?_⟩⟩,?_⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hJP,hKP⟩,hPQ.symm⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hJR,hKR⟩,hQR⟩
  · rw [show J ∪ K ∪ Q ∪ P = (J ∪ (P ∪ Q)) ∪ K by ac_rfl]
    exact hD₁.union hS₀
      (disjoint_union_left.mpr ⟨hJK,disjoint_union_left.mpr ⟨hKP.symm,hKQ.symm⟩⟩)
  · rw [show J ∪ K ∪ Q ∪ R = J ∪ (K ∪ (Q ∪ R)) by ac_rfl]
    exact hD₀.union hS₁
      (disjoint_union_right.mpr ⟨hJK,disjoint_union_right.mpr ⟨hJQ,hJR⟩⟩)
  · rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hJQ,hKQ⟩),
      card_union_of_disjoint hJK]

/-- A transformer sends the partner of a pair gadget to the second
external root. The first mode consumes the partner in the transformer
and the second consumes it in the pair gadget. -/
theorem absorb_pair_via_transformer {J A P Q R : Finset (Sym2 V)}
    (hJ : IsAbsorber H F J (P ∪ Q)) (hA : IsTransformer H F A Q R)
    (hJA : Disjoint J A) (hJR : Disjoint J R) (hAP : Disjoint A P)
    (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R) :
    IsAbsorber H F (J ∪ (A ∪ Q)) (P ∪ R) ∧
      (J ∪ (A ∪ Q)).card = J.card+A.card+Q.card := by
  obtain ⟨hJr,⟨D₀,hD₀⟩,⟨D₁,hD₁⟩⟩ := hJ
  obtain ⟨hAQ,hAR,⟨S₀,hS₀⟩,⟨S₁,hS₁⟩⟩ := hA
  obtain ⟨hJP,hJQ⟩ := disjoint_union_right.mp hJr
  have hsep := disjoint_union_right.mpr ⟨hJA,hJQ⟩
  refine ⟨⟨?_,⟨_,hD₀.union hS₀ hsep⟩,⟨D₁ ∪ S₁,?_⟩⟩,?_⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hJP,hJR⟩,
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hAP,hAR⟩,
        disjoint_union_right.mpr ⟨hPQ.symm,hQR⟩⟩⟩
  · rw [show J ∪ (A ∪ Q) ∪ (P ∪ R) = (J ∪ (P ∪ Q)) ∪ (A ∪ R) by ac_rfl]
    apply hD₁.union hS₁
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hJA,hJR⟩,
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hAP.symm,hPR⟩,
        disjoint_union_right.mpr ⟨hAQ.symm,hQR⟩⟩⟩
  · rw [card_union_of_disjoint hsep,card_union_of_disjoint hAQ,Nat.add_assoc]

end
end DLP.Round14

#print axioms DLP.Round14.absorb_pair_via_partner
#print axioms DLP.Round14.pair_gadgets_transform
#print axioms DLP.Round14.absorb_pair_via_transformer
