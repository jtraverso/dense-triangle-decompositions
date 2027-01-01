module

public import R14NeighbourChoice
public import R14AbsorberComposition
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem graph_of_loopless_edges (E : Finset (Sym2 V))
    (h : ∀ e ∈ E, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeFinset = E := by
  ext e
  rw [mem_edgeFinset,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
  exact ⟨And.left,fun he => ⟨he,h e he⟩⟩

omit [Fintype V] [DecidableEq V] in
private theorem triEdges_loopless (T : Finset V) :
    ∀ e ∈ triEdges T, ¬ e.IsDiag := by
  intro e h
  induction e using Sym2.ind with
  | _ a b => simpa using (mem_triEdges.mp h).2.2

omit [Fintype V] [DecidableEq V] in
private theorem absorber_edges_loopless {C : Complex V} {J P : Finset (Sym2 V)}
    (h : IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J P) :
    ∀ e ∈ J, ¬ e.IsDiag := by
  obtain ⟨D,hD⟩ := h.2.1
  intro e he
  obtain ⟨T,_,heT⟩ := hD.exists_mem he
  exact triEdges_loopless T e heT

private theorem neighbour_placement_budget (C : Complex V) (D : SimpleGraph V)
    [DecidableRel D.Adj] (S T : Finset V) {d : ℕ} (hn : 0 < C.order)
    (hT : T.card = 3) (hD : ∀ v, (D.neighborFinset v).card ≤ d)
    (hsmall : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9) :
    ((T.card*((S ∪ T.biUnion (fun v => D.neighborFinset v)).card*
        Fintype.card V+D.edgeFinset.card) : ℕ) : ℝ) < C.order^2/100000 ∧
      ((S.card+4*d : ℕ) : ℝ) < C.order/10000 := by
  have hN : (T.biUnion (fun v => D.neighborFinset v)).card ≤ 3*d := calc
    _ ≤ ∑ v ∈ T, (D.neighborFinset v).card := card_biUnion_le
    _ ≤ ∑ _ ∈ T, d := sum_le_sum (fun v _ => hD v)
    _ = _ := by simp [hT]
  have hW : (S ∪ T.biUnion (fun v => D.neighborFinset v)).card ≤ S.card+3*d :=
    (card_union_le _ _).trans (Nat.add_le_add_left hN _)
  have hE : 2*D.edgeFinset.card ≤ Fintype.card V*d := calc
    _ = ∑ v, D.degree v := D.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _ : V, d := sum_le_sum (fun v _ => hD v)
    _ = _ := by simp
  have hWr : ((S ∪ T.biUnion (fun v => D.neighborFinset v)).card : ℝ) ≤ S.card+3*d := by
    exact_mod_cast hW
  have hEr : 2*(D.edgeFinset.card : ℝ) ≤ C.order*d := by
    unfold Complex.order
    exact_mod_cast hE
  push_cast at hsmall ⊢
  have hprod := mul_le_mul_of_nonneg_right hsmall hn.le
  have hprodW := mul_le_mul_of_nonneg_right hWr hn.le
  have hSd : 0 ≤ (S.card : ℝ)*C.order := by positivity
  have hn2 : 0 < C.order*C.order := mul_pos hn hn
  constructor
  · rw [hT]
    change (3 : ℝ)*(((S ∪ T.biUnion (fun v => D.neighborFinset v)).card : ℝ)*
      C.order+D.edgeFinset.card) < C.order^2/100000
    nlinarith only [hprod,hprodW,hEr,hSd,hn2]
  · have hS : 0 ≤ (S.card : ℝ) := by positivity
    linarith only [hsmall,hS,hn]

/-- R14 Lemma 14.1. The degree allowance reserves nine edges per remaining
layer. Vertices of the fixed root may already be capped. -/
theorem layer_single_absorber (C : Complex V) (hn : 0 < C.order) (j : ℕ)
    (T : Finset V) (hT : T ∈ absorbableLayer C j)
    (D : SimpleGraph V) [DecidableRel D.Adj] (S : Finset V) (d : ℕ)
    (hD : ∀ v, (D.neighborFinset v).card ≤ d)
    (hsmall : ((S.card+d+9*j : ℕ) : ℝ) ≤ C.order/10^9) :
    ∃ A : Finset (Sym2 V), A.card ≤ 9*j ∧ Disjoint A D.edgeFinset ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A (triEdges T) ∧
      (∀ e ∈ A, ∀ v ∈ e, v ∈ T ∨ v ∉ S) := by
  induction j generalizing T D d with
  | zero =>
      have hface : T ∈ C.faces := hT
      refine ⟨∅,by simp,by simp,⟨by simp,⟨∅,?_⟩,⟨{T},?_⟩⟩,by simp⟩
      · exact ⟨by simp,by simp,by simp⟩
      · simp only [empty_union]
        refine ⟨?_,?_,by simp⟩
        · intro R hR
          obtain rfl := mem_singleton.mp hR
          exact (TypedEncoding.isAllowed_iff C _).mpr hface
        · intro R hR R' hR' hne
          exact (hne ((mem_singleton.mp hR).trans (mem_singleton.mp hR').symm)).elim
  | succ j ih =>
      by_cases hold : T ∈ absorbableLayer C j
      · have hs : ((S.card+d+9*j : ℕ) : ℝ) ≤ C.order/10^9 := calc
          _ ≤ ((S.card+d+9*(j+1) : ℕ) : ℝ) := by
            exact_mod_cast (show S.card+d+9*j ≤ S.card+d+9*(j+1) by omega)
          _ ≤ _ := hsmall
        obtain ⟨A,hcard,hAD,hA,hv⟩ := ih T hold D d hD hs
        exact ⟨A,by omega,hAD,hA,hv⟩
      · let U := robustPartners C T ∩ absorbableLayer C j
        change T ∈ absorbableLayer C j ∪ (C.graph.cliqueFinset 3).filter
          (fun R => C.order^2/100000 ≤ ((robustPartners C R ∩ absorbableLayer C j).card : ℝ)) at hT
        have hnew := mem_filter.mp ((mem_union.mp hT).resolve_left hold)
        have hT3 := (mem_cliqueFinset_iff.mp hnew.1).card_eq
        have hU : C.order^2/100000 ≤ (U.card : ℝ) := hnew.2
        have hs : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9 := calc
          _ ≤ ((S.card+d+9*(j+1) : ℕ) : ℝ) := by
            exact_mod_cast (show S.card+d ≤ S.card+d+9*(j+1) by omega)
          _ ≤ _ := hsmall
        obtain ⟨hbudget,hwitness⟩ := neighbour_placement_budget C D S T hn hT3 hD hs
        obtain ⟨Q,hQ,J,hJcard,hJD,hQD,hTQ,hJ,hQv,hJv⟩ :=
          place_robust_neighbour_vertices C D T U S d inter_subset_left hD
            (by exact_mod_cast hbudget.trans_le hU) hwitness
        let E := J ∪ triEdges T
        let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
        let D' := D ⊔ G
        letI : DecidableRel D'.Adj := Classical.decRel _
        have hE : G.edgeFinset = E :=
          graph_of_loopless_edges E (fun e he => (mem_union.mp he).elim
            (absorber_edges_loopless hJ e) (triEdges_loopless T e))
        have hTedges : (triEdges T).card = 3 := card_triEdges_three hT3
        have hEcard : G.edgeFinset.card ≤ 9 := by
          rw [hE]
          exact (card_union_le _ _).trans (by rw [hJcard,hTedges])
        have hD' (v : V) : (D'.neighborFinset v).card ≤ d+9 := by
          have hG : (G.neighborFinset v).card ≤ 9 :=
            (G.degree_le_card_edgeFinset v).trans hEcard
          have hsup : D'.neighborFinset v = D.neighborFinset v ∪ G.neighborFinset v := by
            ext u
            simp [D',mem_neighborFinset]
          rw [hsup]
          exact (card_union_le _ _).trans (Nat.add_le_add (hD v) hG)
        have hs' : ((S.card+(d+9)+9*j : ℕ) : ℝ) ≤ C.order/10^9 := by
          convert hsmall using 1 <;> push_cast <;> ring
        obtain ⟨A,hAcard,hAD',hA,hAv⟩ :=
          ih Q (mem_inter.mp hQ).2 D' (d+9) hD' hs'
        have hAavoid : Disjoint A (D.edgeFinset ∪ E) := by
          apply Finset.disjoint_left.mpr
          intro e heA heE
          have heD' : e ∉ D'.edgeSet := by
            simpa only [mem_edgeFinset] using Finset.disjoint_left.mp hAD' heA
          apply heD'
          change e ∈ (D ⊔ G).edgeSet
          rw [edgeSet_sup,Set.mem_union]
          rcases mem_union.mp heE with heD | heG
          · exact Or.inl (mem_edgeFinset.mp heD)
          · exact Or.inr (mem_edgeFinset.mp (hE.symm ▸ heG))
        obtain ⟨hAD,hAE⟩ := disjoint_union_right.mp hAavoid
        obtain ⟨hAJ,hAT⟩ := disjoint_union_right.mp hAE
        let unionC (K L : Finset (Sym2 V)) : Finset (Sym2 V) :=
          letI : DecidableEq V := Classical.decEq V
          K ∪ L
        have hUnion (K L : Finset (Sym2 V)) : unionC K L = K ∪ L := by
          ext e
          simp only [unionC,mem_union]
        have hJc : IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J
            (unionC (triEdges T) (triEdges Q)) := by
          rw [hUnion]
          exact hJ
        obtain ⟨habs,hcard⟩ := absorb_pair_via_partner hJc hA hAJ.symm hAT hTQ
        change IsAbsorber _ _ (unionC J (unionC A (triEdges Q))) (triEdges T) at habs
        change (unionC J (unionC A (triEdges Q))).card = J.card+A.card+(triEdges Q).card at hcard
        simp only [hUnion] at habs hcard
        have hQedges : (triEdges Q).card = 3 :=
          card_triEdges_three (mem_cliqueFinset_iff.mp
            (absorbableLayer_subset_cliques C j (mem_inter.mp hQ).2)).card_eq
        refine ⟨J ∪ (A ∪ triEdges Q),?_,?_,habs,?_⟩
        · rw [hcard,hJcard,hQedges]
          omega
        · exact disjoint_union_left.mpr ⟨hJD,disjoint_union_left.mpr ⟨hAD,hQD⟩⟩
        · intro e he v hv
          rcases mem_union.mp he with he | he
          · exact hJv e he v hv
          · rcases mem_union.mp he with he | he
            · exact (hAv e he v hv).elim (hQv v) Or.inr
            · apply hQv v
              induction e using Sym2.ind with
              | _ a b =>
                obtain ⟨ha,hb,_⟩ := mem_triEdges.mp he
                exact (Sym2.mem_iff.mp hv).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)

end
end DLP.Round14

#print axioms DLP.Round14.layer_single_absorber
