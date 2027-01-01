module

public import R11OrdinaryCatalogueAssembly

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type} [Fintype V]

private theorem graph_edge_count (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d) : 2*D.edgeFinset.card ≤ Fintype.card V*d := by
  calc
    _ = 2*(@SimpleGraph.edgeFinset V D D.fintypeEdgeSet).card :=
      congrArg (fun f : Fintype D.edgeSet => 2*(@SimpleGraph.edgeFinset V D f).card) (Subsingleton.elim _ _)
    _ = ∑ w : V, D.degree w := D.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _w : V, d := sum_le_sum (fun w _ => hD w)
    _ = _ := by simp

set_option maxHeartbeats 2400000 in
/-- Uniform routing and absorber budgets for a refined input of
sufficiently small maximum degree. The degree of the resulting
private graph is linear in the two input degrees. -/
theorem install_sparse_ordinary_catalogue (C : Complex V) {d₁ : ℝ}
    (hN : 0 < C.order) (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u) (hd₁ : 637*d₁ ≤ 137)
    (D : SimpleGraph V) [DecidableRel D.Adj] (G X : Finset (Sym2 V)) (W : Finset (Finset V))
    (hGX : Disjoint G X) (hX : X ⊆ D.edgeFinset) (hXC : X ⊆ C.graph.edgeFinset)
    (hG : ∀ e ∈ G, ¬e.IsDiag) (hW : ∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ G ∪ X)
    (d R M : ℕ) (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w ≤ R)
    (hM : ∀ e ∈ G ∪ X, (catalogueThrough W e).card ≤ M)
    (hsmall : 100000*((M : ℝ)+1)*((d : ℝ)+R+1) ≤ C.order/100) :
    ∃ J : Finset (Sym2 V), ∃ catalogue : Finset (Finset V),
      Disjoint J D.edgeFinset ∧ J ⊆ C.graph.edgeFinset ∧
      (∀ w, (J.filter (fun e => w ∈ e)).card ≤ 30000*(M+1)*(d+R+1)) ∧
      (∀ T ∈ catalogue, T.card = 3 ∧ triEdges T ⊆ J ∪ X) ∧
      (∀ e, (catalogueThrough catalogue e).card ≤ M + 2) ∧
      ∀ L ⊆ X, ∀ Q ⊆ W, Q.biUnion triEdges = G ∪ L →
        (↑Q : Set (Finset V)).PairwiseDisjoint triEdges →
        ∃ F ⊆ catalogue, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
          (TypedEncoding.types (ordinaryComplex C)) (J ∪ L) F := by
  let n := Fintype.card V
  let K := 12*(R+1)
  let K' := 120*M*(d+R+1)+1
  let B' := n/8+1
  have hGcard : 2*G.card ≤ n*R := by
    let G' := SimpleGraph.fromEdgeSet (G : Set (Sym2 V))
    have hGfin : @SimpleGraph.edgeFinset V G' G'.fintypeEdgeSet = G := by
      ext e
      change e ∈ @Set.toFinset (Sym2 V) G'.edgeSet G'.fintypeEdgeSet ↔ e ∈ G
      rw [@Set.mem_toFinset (Sym2 V) G'.edgeSet G'.fintypeEdgeSet e]
      change e ∈ (fromEdgeSet (G : Set (Sym2 V))).edgeSet ↔ e ∈ G
      rw [edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
      exact ⟨fun h => h.1,fun h => ⟨h,hG e h⟩⟩
    calc
      _ = 2*(@SimpleGraph.edgeFinset V G' G'.fintypeEdgeSet).card :=
        congrArg (fun E : Finset (Sym2 V) => 2*E.card) hGfin.symm
      _ = ∑ w : V, G'.degree w := G'.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _w : V, R := sum_le_sum (fun w _ => hR w)
      _ = _ := by simp [n]
  have hXcard : 2*X.card ≤ n*d :=
    (Nat.mul_le_mul_left 2 (card_le_card hX)).trans (graph_edge_count D d hD)
  have hWcard := catalogue_size_from_refinement (G ∪ X) W M hW hM
  obtain ⟨B,hB,hcap⟩ := catalogue_route_capacity G R hG hR
  change (B : ℝ) ≤ C.order/8+1 at hB
  have hB' : (B' : ℝ) ≤ C.order/8+1 := by
    have hn : 8*B' ≤ n+8 := by dsimp [B']; omega
    have h : 8*(B' : ℝ) ≤ C.order+8 := by unfold Complex.order; exact_mod_cast hn
    linarith
  have hcap' : 45*W.card ≤ K'*B' := by
    have h := Nat.mul_le_mul_right M (card_union_le G X)
    have hd : 2*(G.card+X.card) ≤ n*(d+R) := by
      calc
        _ = 2*G.card+2*X.card := by ring
        _ ≤ n*R+n*d := Nat.add_le_add hGcard hXcard
        _ = _ := by ring
    have hn : n ≤ 8*B' := by dsimp [B']; omega
    have h' := Nat.mul_le_mul_right M (Nat.mul_le_mul_right (d+R) hn)
    have hm := Nat.mul_le_mul_right M hd
    have hc : 2*(45*W.card) ≤ 2*(K'*B') := by
      have hs := Nat.mul_le_mul_left 30 (hWcard.trans h)
      have hs' : 2*(45*W.card) ≤ 30*((G.card+X.card)*M) := by omega
      have h₂ : 30*((G.card+X.card)*M) ≤ 15*((n*(d+R))*M) := by nlinarith only [hm]
      have h₃ : 15*((n*(d+R))*M) ≤ 120*M*(d+R)*B' := by nlinarith only [h']
      have hK'' : 120*M*(d+R) ≤ K' :=
        (Nat.mul_le_mul_left (120*M) (Nat.le_succ (d+R))).trans (Nat.le_succ _)
      have h₄ : 120*M*(d+R)*B' ≤ 2*(K'*B') :=
        (Nat.mul_le_mul_right B' hK'').trans (by omega)
      exact hs'.trans (h₂.trans (h₃.trans h₄))
    omega
  have hm : (89/637 : ℝ) ≤ 1-4*d₁ := by linarith
  have hmargin := mul_le_mul_of_nonneg_right hm C.order_nonneg
  have hk : (K : ℝ) = 12*((R : ℝ)+1) := by dsimp [K]; push_cast; ring
  have hk' : (K' : ℝ) = 120*(M : ℝ)*((d : ℝ)+R+1)+1 := by dsimp [K']; push_cast; ring
  have hbudget : 12*(M : ℝ)+2*((d : ℝ)+R+2*K)+5 ≤ C.order/100 := by
    apply le_trans _ hsmall
    rw [hk]
    nlinarith only [show (0 : ℝ) ≤ M by positivity,show (0 : ℝ) ≤ d by positivity,
      show (0 : ℝ) ≤ R by positivity,show 0 ≤ (M : ℝ)*d by positivity,show 0 ≤ (M : ℝ)*R by positivity]
  have hbudget' : 58+4*((d : ℝ)+R+2*K+144*(((d : ℝ)+R+2*K)*M+K')) ≤ C.order/100 := by
    apply le_trans _ hsmall
    rw [hk,hk']
    nlinarith only [show (0 : ℝ) ≤ M by positivity,show (0 : ℝ) ≤ d by positivity,
      show (0 : ℝ) ≤ R by positivity,show 0 ≤ (M : ℝ)*d by positivity,show 0 ≤ (M : ℝ)*R by positivity]
  obtain ⟨J,F,hDJ,hJ,hdeg,hF,href,hfinish⟩ := install_ordinary_refined_catalogue C hN hd D G X W hGX hX hXC hG hW
    d R M K B K' B' (by dsimp [K]; omega) (by dsimp [K']; omega) hD hR hM hcap hcap'
    (by change (B : ℝ)+12*M+2*((d : ℝ)+R+2*K)+4 < _; linarith)
    (by change (B' : ℝ)+57+4*((d : ℝ)+R+2*K+144*(((d : ℝ)+R+2*K)*M+K')) ≤ _; linarith)
  refine ⟨J,F,hDJ,hJ,?_,hF,href,hfinish⟩
  intro w
  refine (hdeg w).trans ?_
  have hh : (d : ℝ)+R+2*K+144*(((d : ℝ)+R+2*K)*M+K') ≤ 30000*((M : ℝ)+1)*((d : ℝ)+R+1) := by
    rw [hk,hk']
    nlinarith only [show (0 : ℝ) ≤ M by positivity,show (0 : ℝ) ≤ d by positivity,
      show (0 : ℝ) ≤ R by positivity,show 0 ≤ (M : ℝ)*d by positivity,show 0 ≤ (M : ℝ)*R by positivity]
  exact_mod_cast hh

end
end DLP.Round11

#print axioms DLP.Round11.install_sparse_ordinary_catalogue
