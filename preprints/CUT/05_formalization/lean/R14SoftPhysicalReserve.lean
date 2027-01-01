module

public import R14ProtectedPlacementLedger
public import R11CatalogueModes
public import R11OrdinaryOmni

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round11

noncomputable section
open Classical

/-- If every catalogue entry is soft, the fixed reserve is installed
by the single absorbers of R14 §7. No bank slots are required. -/
theorem installed_reserve_of_soft_catalogue {V : Type} [Fintype V] (C : Complex V)
    (hn : 0 < C.order) (W : Finset (Finset V)) (hW : W ⊆ absorbableLayer C 4)
    (X O : Finset (Sym2 V)) (hOX : Disjoint O X)
    (hselect : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
        (TypedEncoding.types (ordinaryComplex C)) (O ∪ R) Q)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hXD : X ⊆ D.edgeFinset) (hOD : O ⊆ D.edgeFinset) (hWD : W.biUnion triEdges ⊆ D.edgeFinset)
    (hR : ∀ w, (W.filter (fun T => w ∈ T)).card ≤ R)
    (hcap : 72*W.card ≤ K*B) (hsmall : (B : ℝ)+d+36*(R+K)+36 ≤ C.order/10^9) :
    ∃ A : Finset (Sym2 V), Disjoint A X ∧ A ⊆ edges (TypedEncoding.host C) ∧
      (∀ w, ((X ∪ A).filter (fun e => w ∈ e)).card ≤ d+36*(R+K)) ∧
      ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
        ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F := by
  obtain ⟨S,hS,hSdis,hSdeg⟩ := place_soft_catalogue C hn W hW D d R K B hK hD hR hcap hsmall
  let Ps := W.biUnion S
  let A := O ∪ Ps
  have hsep (T : Finset V) (hT : T ∈ W) (U : Finset V) (hU : U ∈ W) :
      Disjoint (S T) ((triEdges U).biUnion (fun e => {e})) := by
    rw [biUnion_singleton_eq_self]
    exact (hS T hT).2.1.mono_right (fun e he => hWD (mem_biUnion.mpr ⟨U,hU,he⟩))
  have hAbs (T : Finset V) (hT : T ∈ W) :
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (S T)
        ((triEdges T).biUnion (fun e => {e})) := by
    rw [biUnion_singleton_eq_self]
    exact (hS T hT).2.2
  obtain ⟨_,_,_,hModes⟩ := routed_catalogue_fixed_modes W triEdges (fun e => {e}) S hSdis hsep hAbs
  have hsMode (P : Finset (Sym2 V)) :
      (P : Set (Sym2 V)).PairwiseDisjoint (fun e => ({e} : Finset (Sym2 V))) := by
    intro e _ f _ hef
    simpa using hef
  have hmode : ∀ L ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) L →
      ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ L) F := by
    intro L hL hLc
    obtain ⟨Q,hQ,hQm⟩ := hselect L hL hLc
    obtain ⟨F,_,hF⟩ := hModes (O ∪ L) Q hQ hQm.2.2 hQm.2.1 (hsMode _)
    rw [biUnion_singleton_eq_self] at hF
    exact ⟨F,by simpa only [A,Ps,union_assoc,union_left_comm,union_comm] using hF⟩
  have hPsAvoid : Disjoint Ps D.edgeFinset :=
    (disjoint_biUnion_left _ _ _).mpr (fun T hT => (hS T hT).2.1)
  have hPsLoop (e : Sym2 V) (he : e ∈ Ps) : ¬e.IsDiag := by
    obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
    exact absorber_edges_no_loops (hS T hT).2.2 e he
  refine ⟨A,disjoint_union_left.mpr ⟨hOX,hPsAvoid.mono_right hXD⟩,?_,?_,hmode⟩
  · obtain ⟨F,hF⟩ := hmode ∅ (empty_subset _) (isPhysical_empty _ _)
    intro e he
    obtain ⟨T,hT,heT⟩ := hF.exists_mem (mem_union_left _ he)
    exact triEdges_subset_edges (hF.1 T hT) heT
  · intro w
    have hsub : X ∪ A ⊆ (protectEdges D Ps).edgeFinset := by
      intro e he
      rw [protectEdges_edgeFinset_eq D Ps hPsLoop]
      have he' : e ∈ D.edgeSet ∨ e ∈ Ps := by
        simp only [A,mem_union] at he
        rcases he with he | he | he
        · exact Or.inl (mem_edgeFinset.mp (hXD he))
        · exact Or.inl (mem_edgeFinset.mp (hOD he))
        · exact Or.inr he
      rcases he' with he' | he'
      · apply mem_union_left
        letI : DecidableRel D.Adj := fun a b => Classical.propDecidable (D.Adj a b)
        exact mem_edgeFinset.mpr he'
      · exact mem_union_right _ he'
    exact (card_le_card (filter_subset_filter _ hsub)).trans
      ((protected_incidence_count (protectEdges D Ps) w).le.trans (hSdeg w))

end
end DLP.Round14

#print axioms DLP.Round14.installed_reserve_of_soft_catalogue
