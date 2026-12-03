module

public import R11OrdinaryCatalogueBudget
public import R11RefinedEdgeBridge

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph TypedTriangle RefinedAbsorption RefinedAbsorption.Original2024

noncomputable section
open Classical

set_option maxHeartbeats 1800000 in
/-- Use the complete-skeleton refined theorem and install its output
over the ordinary triangles of the actual DLP skeleton. Every
permitted-lattice-compatible reserve subset admits an ordinary
selector in the same fixed catalogue. -/
theorem ordinary_omni_on_dlp_skeleton :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ : ℝ}, 0 < C.order →
        (∀ v, (1-d₁)*C.order ≤ C.degree v) → 637*d₁ ≤ 137 →
        ∀ (P : SimpleGraph (Fin n)) [DecidableRel P.Adj]
          (X : Finset (Sym2 (Fin n))) (d R : ℕ) (Dx : ℝ),
          X ⊆ P.edgeFinset → X ⊆ C.graph.edgeFinset →
          (∀ v, (P.neighborFinset v).card ≤ d) →
          (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ Dx) →
          Dx ≤ (n : ℝ)/M → 1 ≤ ε*n → M*max Dx (budget n 2) ≤ (R : ℝ) →
          100000*((M : ℝ)+1)*((d : ℝ)+R+1) ≤ C.order/100 →
          ∃ J : Finset (Sym2 (Fin n)), ∃ W : Finset (Finset (Fin n)),
            Disjoint J P.edgeFinset ∧ J ⊆ C.graph.edgeFinset ∧
            (∀ v, (J.filter (fun e => v ∈ e)).card ≤ 30000*(M+1)*(d+R+1)) ∧
            (∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ J ∪ X) ∧
            (∀ e, (catalogueThrough W e).card ≤ M+2) ∧
            ∀ L ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) L →
              ∃ Q ⊆ W, TypedTriangle.IsDecomposition (TypedEncoding.host (ordinaryComplex C))
                (TypedEncoding.types (ordinaryComplex C)) (J ∪ L) Q := by
  obtain ⟨M,hM,ε,hε,hOrd⟩ := ordinary_refined_catalogue_complete
  refine ⟨M,hM,ε,hε,?_⟩
  intro n C d₁ hn hd hcoef P _ X d R Dx hXP hXC hP hX hDx hN hR hsmall
  have hXnd (e : Sym2 (Fin n)) (he : e ∈ X) : ¬e.IsDiag :=
    C.graph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hXC he))
  obtain ⟨hXtop,hXdeg⟩ := refined_reserve_input X Dx hXnd hX
  obtain ⟨A,W,Q,hO,hRef,hA⟩ := hOrd n (X.image Sym2.toFinset) Dx hXtop hXdeg hDx hN
  obtain ⟨G,_,hGX,hG,hW,hRef,hGdeg,hSelect⟩ := refined_catalogue_physical X hXnd A W Q M hO hRef
  have hinst : instDecidableEqFin n = Classical.decEq (Fin n) := Subsingleton.elim _ _
  rw [hinst] at hW hRef
  have hGrad (v : Fin n) : (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))).degree v ≤ R := by
    have hEq : (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))).edgeFinset = G := by
      ext e
      rw [mem_edgeFinset,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
      exact ⟨fun h => h.1,fun h => ⟨h,hG e h⟩⟩
    rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,hEq,hGdeg]
    have h := (hA {v} (by simp)).trans hR
    exact_mod_cast h
  have hGradAny (v : Fin n) (i : Fintype ((SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))).neighborSet v)) :
      @SimpleGraph.degree (Fin n) (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))) v i ≤ R := by
    convert hGrad v using 1
    exact congrArg
      (fun j : Fintype ((SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))).neighborSet v) =>
        @SimpleGraph.degree (Fin n) (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))) v j)
      (Subsingleton.elim _ _)
  obtain ⟨J,W',hJP,hJC,hdegree,hW',hRef',hFinish⟩ := install_sparse_ordinary_catalogue C hn hd hcoef
    P G X W hGX hXP hXC hG hW d R M hP (fun v => hGradAny v _) hRef hsmall
  refine ⟨J,W',hJP,hJC,?_,?_,hRef',?_⟩
  · intro v
    convert hdegree v using 1
    apply congrArg Finset.card
    ext e
    simp only [mem_filter]
  · intro T hT
    refine ⟨(hW' T hT).1,?_⟩
    intro e he
    simpa only [mem_union] using (hW' T hT).2 he
  · intro L hL hPhys
    obtain ⟨hmass,hdegree⟩ := compatible_residual_divisible C L hPhys
    have hdegree' (v : Fin n) : 2 ∣ (L.filter (fun e => v ∈ e)).card := by
      convert hdegree v using 1
      apply congrArg Finset.card
      ext e
      simp only [mem_filter]
    obtain ⟨F,hF,hEq,hDis⟩ := hSelect L hL hmass hdegree'
    have h := by
      letI : DecidableEq (Fin n) := Classical.decEq _
      have hEq' : F.biUnion triEdges = G ∪ L := by
        ext e
        simpa only [mem_union,mem_biUnion] using Iff.of_eq (congrArg (fun S : Finset (Sym2 (Fin n)) => e ∈ S) hEq)
      exact hFinish L hL F hF hEq' hDis
    obtain ⟨D,hD,hdecomp⟩ := h
    refine ⟨D,hD,?_⟩
    convert hdecomp using 1
    ext e
    simp only [mem_union]

end
end DLP.Round11

#print axioms DLP.Round11.ordinary_omni_on_dlp_skeleton
