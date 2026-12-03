module

public import R14HardCatalogueCardParity
public import R11OrdinaryOmni

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle Round11

noncomputable section
open Classical

/-- In the index-two case the basal ordinary selection fixes the
parity of every compatible residual's ordinary selection. -/
theorem fixed_catalogue_parity_of_index_two {V : Type} [Fintype V]
    (C : Complex V) {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order) (hnt : Nontrivial (LatticeQuotient C))
    (W : Finset (Finset V)) (X O : Finset (Sym2 V)) (hOX : Disjoint O X)
    (hselect : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
        (TypedEncoding.types (ordinaryComplex C)) (O ∪ R) Q) :
    ∃ h ≤ (W.filter (fun T => T ∈ hardLayer C 4)).card,
      ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
        ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
          (TypedEncoding.types (ordinaryComplex C)) (O ∪ R) Q ∧
            decompositionParity (hardMark C) Q = (h : ZMod 2) := by
  obtain ⟨Q₀,hQ₀,hbase⟩ := hselect ∅ (empty_subset _) (isPhysical_empty _ _)
  rw [union_empty] at hbase
  let h := (Q₀.filter (fun T => T ∈ hardLayer C 4)).card
  have hh : h ≤ (W.filter (fun T => T ∈ hardLayer C 4)).card := by
    apply card_le_card
    intro T hT
    obtain ⟨hT,hHard⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨hQ₀ hT,hHard⟩
  have hp₀ : decompositionParity (hardMark C) Q₀ = (h : ZMod 2) :=
    (hard_catalogue_card_parity C Q₀ h).mpr rfl
  refine ⟨h,hh,?_⟩
  intro R hRX hR
  obtain ⟨Q,hQ,hOrd⟩ := hselect R hRX hR
  have hp := compatible_residual_hard_parity C hd h₁ h₂ hreg hn hnt
    (hOX.mono_right hRX) hR hbase hOrd
  exact ⟨Q,hQ,hOrd,hp.trans hp₀⟩

/-- In the switch case fix even parity with the same added edges and
the same two available switch modes for every compatible residual. -/
theorem fixed_catalogue_parity_with_switch {V : Type} [Fintype V] (C : Complex V)
    (W S₀ S₁ : Finset (Finset V)) (X O P : Finset (Sym2 V)) (hsep : Disjoint (O ∪ X) P)
    (h₀ : IsDecomposition (TypedEncoding.host (ordinaryComplex C))
      (TypedEncoding.types (ordinaryComplex C)) P S₀)
    (h₁ : IsDecomposition (TypedEncoding.host (ordinaryComplex C))
      (TypedEncoding.types (ordinaryComplex C)) P S₁)
    (hbit : decompositionParity (hardMark C) S₀ - decompositionParity (hardMark C) S₁ = 1)
    (hselect : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
        (TypedEncoding.types (ordinaryComplex C)) (O ∪ R) Q) :
    ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ Q ⊆ W ∪ S₀ ∪ S₁, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
        (TypedEncoding.types (ordinaryComplex C)) ((O ∪ P) ∪ R) Q ∧
          decompositionParity (hardMark C) Q = 0 := by
  intro R hRX hR
  obtain ⟨Q,hQ,hOrd⟩ := hselect R hRX hR
  have hdis : Disjoint (O ∪ R) P := hsep.mono_left (union_subset_union_right hRX)
  obtain ⟨T,hT,hD,hpar⟩ := select_switch_parity hOrd h₀ h₁ hdis (hardMark C) hbit 0
  exact ⟨T,hT.trans (union_subset_union_left (union_subset_union_left hQ)),
    by simpa only [union_right_comm] using hD,hpar⟩

end
end DLP.Round14

#print axioms DLP.Round14.fixed_catalogue_parity_of_index_two
#print axioms DLP.Round14.fixed_catalogue_parity_with_switch
