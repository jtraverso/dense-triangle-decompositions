module

public import R11OrdinaryTwelveAbsorber
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph TypedTriangle Trades

noncomputable section
open Classical

variable {V : Type} [Fintype V]

private theorem ordinary_decomposition_mono (C' C : Complex V) (h : C'.graph ≤ C.graph)
    {E : Finset (Sym2 V)} {F : Finset (Finset V)}
    (hF : IsDecomposition (TypedEncoding.host (ordinaryComplex C'))
      (TypedEncoding.types (ordinaryComplex C')) E F) :
    IsDecomposition (TypedEncoding.host (ordinaryComplex C))
      (TypedEncoding.types (ordinaryComplex C)) E F := by
  refine ⟨?_,hF.2⟩
  intro T hT
  have ht := (TypedEncoding.isAllowed_iff (ordinaryComplex C') T).mp (hF.1 T hT)
  have hc := (mem_cliqueFinset_iff.mp ht)
  exact (TypedEncoding.isAllowed_iff (ordinaryComplex C) T).mpr
    (mem_cliqueFinset_iff.mpr ⟨hc.isClique.mono h,hc.card_eq⟩)

set_option maxHeartbeats 2200000 in
/-- An ordinary catalogue-cycle absorber avoids a sparse protected
graph. Its prescribed root stays in the auxiliary skeleton even when
already protected, and the private edges are disjoint from it. -/
theorem ordinary_catalogue_absorber_avoiding (C : Complex V) {d₁ : ℝ} {n : ℕ}
    (hN : 0 < C.order) (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hn : n = 3 ∨ n = 6 ∨ n = 9 ∨ n = 12) (L : Fin n ↪ V)
    (hL : ∀ i, C.graph.Adj (L i) (L (finRotate n i)))
    (S : Finset V) (hS : ∀ i, L i ∈ S) (D : SimpleGraph V) [DecidableRel D.Adj]
    (d : ℕ) (hD : ∀ v, (D.neighborFinset v).card ≤ d)
    (hs : (S.card : ℝ)+45+4*d ≤ (1-4*d₁)*C.order) :
    let P := (univ : Finset (Fin n)).image (fun i => s(L i,L (finRotate n i)))
    ∃ A : Finset (Sym2 V), A.card ≤ 12*n ∧ Disjoint A D.edgeFinset ∧
      IsAbsorber (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) A P ∧
      ∃ W : Finset V, S ⊆ W ∧ W.card ≤ S.card+45 ∧
        (∀ e ∈ A, ∀ v ∈ e, v ∈ W) ∧ (∀ e ∈ A, ∃ v ∈ e, v ∉ S) ∧
        ∀ e ∈ A, ∀ v ∈ e, v ∈ S → ∃ i, v = L i := by
  intro P
  let cut := D.edgeFinset \ P
  let C' : Complex V := ⟨C.graph.deleteEdges (cut : Set (Sym2 V)),∅,by simp⟩
  let δ : ℝ := d₁+d/C.order
  have horder : C'.order = C.order := rfl
  have hf : (d/C.order)*C.order = d := div_mul_cancel₀ _ hN.ne'
  have hmono : C'.graph ≤ C.graph := fun _ _ he => (deleteEdges_adj.mp he).1
  have hd' (v : V) : (1-δ)*C'.order ≤ C'.degree v := by
    have hsub : C.nbrs v ⊆ C'.nbrs v ∪ D.neighborFinset v := by
      intro u hu
      by_cases huD : D.Adj v u
      · exact mem_union_right _ (by simpa only [mem_neighborFinset] using huD)
      · apply mem_union_left _
        rw [Complex.mem_nbrs]
        change (C.graph.deleteEdges (cut : Set (Sym2 V))).Adj v u
        refine deleteEdges_adj.mpr ⟨(C.mem_nbrs).mp hu,?_⟩
        intro he
        exact huD (mem_edgeFinset.mp (mem_sdiff.mp he).1)
    have hcard : (C.nbrs v).card ≤ (C'.nbrs v).card + d :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (hD v) _))
    have hdif : C.degree v ≤ C'.degree v + d := by
      unfold Complex.degree
      exact_mod_cast hcard
    rw [horder]
    dsimp only [δ]
    nlinarith only [hd v,hdif,hf]
  have hL' (i) : C'.graph.Adj (L i) (L (finRotate n i)) := by
    refine deleteEdges_adj.mpr ⟨hL i,?_⟩
    intro he
    exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  have hs' : (S.card : ℝ)+45 ≤ (1-4*δ)*C'.order := by
    rw [horder]
    dsimp only [δ]
    nlinarith only [hf,hs]
  obtain ⟨A,hA,hab,W,hW,hc,hWv,hnew,hroot⟩ := ordinary_catalogue_cycle_absorber_support C' hd' hn L hL' S hS hs'
  obtain ⟨hAP,⟨F₀,hF₀⟩,⟨F₁,hF₁⟩⟩ := hab
  have hsep : Disjoint A D.edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e he hD'
    obtain ⟨T,hT,heT⟩ := hF₀.exists_mem he
    have heC : e ∈ C'.graph.edgeFinset := mem_edgeFinset.mpr
      (mem_filter.mp (triEdges_subset_edges (hF₀.1 T hT) heT)).2
    have hnP : e ∉ P := fun h => Finset.disjoint_left.mp hAP he h
    induction e using Sym2.ind with
    | _ u v =>
      have heC' : C'.graph.Adj u v := mem_edgeFinset.mp heC
      exact (deleteEdges_adj.mp heC').2 (mem_sdiff.mpr ⟨hD',hnP⟩)
  exact ⟨A,hA,hsep,⟨hAP,⟨F₀,ordinary_decomposition_mono C' C hmono hF₀⟩,
    ⟨F₁,ordinary_decomposition_mono C' C hmono hF₁⟩⟩,W,hW,hc,hWv,hnew,hroot⟩

end
end DLP.Round11

#print axioms DLP.Round11.ordinary_catalogue_absorber_avoiding
