module

public import R14FixedCatalogueParity
public import R11CatalogueConflicts

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round11

noncomputable section
open Classical

/-- The graph chosen before taking the sparse reserve. In the switch
case its two ordinary modes are fixed at the same time. -/
def ProtectedCatalogueSwitch {V : Type} [Fintype V] (C : Complex V) (G : Finset (Sym2 V)) : Prop :=
  (G = ∅ ∧ ((hardLayer C 4).Nonempty → Nontrivial (LatticeQuotient C))) ∨
    ∃ S₀ S₁ : Finset (Finset V),
      IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) G S₀ ∧
      IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) G S₁ ∧
      decompositionParity (hardMark C) S₀ - decompositionParity (hardMark C) S₁ = 1

/-- R14 fixes an ordinary switch, if needed, before selecting X. -/
theorem choose_protected_catalogue_switch {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order) :
    ∃ G : Finset (Sym2 V), G ⊆ C.graph.edgeFinset ∧ G.card ≤ 103854^2 ∧ ProtectedCatalogueSwitch C G := by
  by_cases hHard : (hardLayer C 4).Nonempty
  · by_cases hnt : Nontrivial (LatticeQuotient C)
    · exact ⟨∅,empty_subset _,by simp,Or.inl ⟨rfl,fun _ => hnt⟩⟩
    · have hs : Subsingleton (LatticeQuotient C) := not_nontrivial_iff_subsingleton.mp hnt
      obtain ⟨G,S₀,S₁,_,h₀,h₁,hpar,_,_,hG⟩ := hard_odd_physical_switch C hd h₂ hreg hn hs hHard
      refine ⟨G,?_,hG,Or.inr ⟨S₀,S₁,h₀,h₁,hpar⟩⟩
      intro e he
      obtain ⟨T,hT,heT⟩ := h₀.exists_mem he
      have ha := triEdges_subset_edges (h₀.1 T hT) heT
      exact mem_edgeFinset.mpr (mem_filter.mp ha).2
  · exact ⟨∅,empty_subset _,by simp,Or.inl ⟨rfl,fun hh => (hHard hh).elim⟩⟩

/-- A single ordinary decomposition adds at most one occurrence of
any edge to the fixed catalogue. -/
private theorem decomposition_multiplicity {V : Type} [Fintype V] (C : Complex V)
    (J : Finset (Sym2 V)) (F : Finset (Finset V))
    (hF : IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) J F)
    (e : Sym2 V) : (catalogueThrough F e).card ≤ 1 := by
  rw [card_le_one]
  intro T hT U hU
  obtain ⟨hT,heT⟩ := mem_filter.mp hT
  obtain ⟨hU,heU⟩ := mem_filter.mp hU
  exact Classical.byContradiction (fun hne => Finset.disjoint_left.mp (hF.2.1 hT hU hne) heT heU)

/-- Augment the ordinary catalogue with the fixed switch modes. Across
all three cases of R14 §7 this yields one prescribed hard parity. -/
theorem fix_ordinary_catalogue_parity {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 54*10^9 ≤ C.order) (W : Finset (Finset V)) (X O G : Finset (Sym2 V))
    (hSW : ProtectedCatalogueSwitch C G) (hOX : Disjoint O X) (hSep : Disjoint (O ∪ X) G)
    (hEdges : O ∪ X ⊆ C.graph.edgeFinset)
    (M : ℕ) (hW : ∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ O ∪ X)
    (hM : ∀ e, (catalogueThrough W e).card ≤ M)
    (hSelect : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
        (TypedEncoding.types (ordinaryComplex C)) (O ∪ R) Q) :
    ∃ W' : Finset (Finset V),
      (∀ T ∈ W', T ∈ C.graph.cliqueFinset 3 ∧ triEdges T ⊆ (O ∪ G) ∪ X) ∧
      (∀ e, (catalogueThrough W' e).card ≤ M+2) ∧
      ∃ h ≤ (W'.filter (fun T => T ∈ hardLayer C 4)).card,
        ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
          ∃ Q ⊆ W', IsDecomposition (TypedEncoding.host (ordinaryComplex C))
            (TypedEncoding.types (ordinaryComplex C)) ((O ∪ G) ∪ R) Q ∧
              decompositionParity (hardMark C) Q = (h : ZMod 2) := by
  have hT (T : Finset V) (hT : T ∈ W) : T ∈ C.graph.cliqueFinset 3 := by
    apply mem_cliqueFinset_iff.mpr
    refine ⟨?_,(hW T hT).1⟩
    intro a ha b hb hab
    exact mem_edgeFinset.mp (hEdges ((hW T hT).2 (mem_triEdges.mpr ⟨ha,hb,hab⟩)))
  have hWE (T : Finset V) (hT' : T ∈ W) : triEdges T ⊆ (O ∪ G) ∪ X := by
    rw [union_right_comm]
    exact (hW T hT').2.trans subset_union_left
  rcases hSW with ⟨rfl,hBit⟩ | ⟨S₀,S₁,h₀,h₁',hBit⟩
  · refine ⟨W,fun T hT' => ⟨hT T hT',hWE T hT'⟩,fun e => (hM e).trans (by omega),?_⟩
    simp only [union_empty]
    by_cases hh : (hardLayer C 4).Nonempty
    · exact fixed_catalogue_parity_of_index_two C hd h₁ h₂ hreg hn (hBit hh) W X O hOX hSelect
    · refine ⟨0,Nat.zero_le _,?_⟩
      intro R hR hRc
      obtain ⟨Q,hQ,hD⟩ := hSelect R hR hRc
      have hQ' : Q.filter (fun T => T ∈ hardLayer C 4) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T hT
        exact hh ⟨T,(mem_filter.mp hT).2⟩
      exact ⟨Q,hQ,hD,(hard_catalogue_card_parity C Q 0).mpr (by simp [hQ'])⟩
  · refine ⟨W ∪ S₀ ∪ S₁,?_,?_,0,Nat.zero_le _,?_⟩
    · intro T hT'
      rcases mem_union.mp hT' with hT' | hT'
      · rcases mem_union.mp hT' with hT' | hT'
        · exact ⟨hT T hT',hWE T hT'⟩
        · exact ⟨(TypedEncoding.isAllowed_iff (ordinaryComplex C) T).mp (h₀.1 T hT'),
            fun e he => mem_union_left _ (mem_union_right _ (h₀.subset hT' he))⟩
      · exact ⟨(TypedEncoding.isAllowed_iff (ordinaryComplex C) T).mp (h₁'.1 T hT'),
          fun e he => mem_union_left _ (mem_union_right _ (h₁'.subset hT' he))⟩
    · intro e
      have ha := decomposition_multiplicity C G S₀ h₀ e
      have hb := decomposition_multiplicity C G S₁ h₁' e
      have hu (F K : Finset (Finset V)) : catalogueThrough (F ∪ K) e = catalogueThrough F e ∪ catalogueThrough K e := by
        ext T
        simp only [catalogueThrough,mem_filter,mem_union]
        tauto
      rw [hu,hu]
      exact (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) le_rfl).trans (by
        have he := hM e
        omega))
    · simpa only [Nat.cast_zero] using fixed_catalogue_parity_with_switch C W S₀ S₁ X O G hSep h₀ h₁' hBit hSelect

end
end DLP.Round14

#print axioms DLP.Round14.choose_protected_catalogue_switch
#print axioms DLP.Round14.fix_ordinary_catalogue_parity
