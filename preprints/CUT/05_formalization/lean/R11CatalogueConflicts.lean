module

public import R11CappedRouting
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.Round11
open Finset TypedTriangle

noncomputable section
open Classical

variable {V : Type*}

def catalogueThrough (W : Finset (Finset V)) (e : Sym2 V) : Finset (Finset V) :=
  W.filter (fun T => e ∈ triEdges T)

def catalogueRoots (W : Finset (Finset V)) (e : Sym2 V) : Finset V :=
  (catalogueThrough W e).biUnion id

def catalogueConflicts (W : Finset (Finset V)) (e : Sym2 V) : Finset (Sym2 V) :=
  (catalogueThrough W e).biUnion triEdges

theorem catalogue_conflicts_symmetric (W : Finset (Finset V)) (e f : Sym2 V)
    (h : f ∈ catalogueConflicts W e) : e ∈ catalogueConflicts W f := by
  obtain ⟨T,hT,hf⟩ := mem_biUnion.mp h
  obtain ⟨hTW,he⟩ := mem_filter.mp hT
  exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hTW,hf⟩,he⟩

/-- Refinement controls both the forbidden original vertices and the
number of earlier paths whose auxiliary vertices must be avoided. -/
theorem catalogue_route_exclusions (W : Finset (Finset V)) (e : Sym2 V) (C : ℕ)
    (hthree : ∀ T ∈ W, T.card = 3) (hC : (catalogueThrough W e).card ≤ C) :
    (catalogueRoots W e).card ≤ 3*C ∧ (catalogueConflicts W e).card ≤ 3*C := by
  constructor
  · exact (card_biUnion_le_card_mul _ _ 3
      (fun T hT => (hthree T (mem_filter.mp hT).1).le)).trans
      ((Nat.mul_le_mul_right 3 hC).trans (Nat.mul_comm C 3).le)
  · exact (card_biUnion_le_card_mul _ _ 3
      (fun T hT => (card_triEdges_three (hthree T (mem_filter.mp hT).1)).le)).trans
      ((Nat.mul_le_mul_right 3 hC).trans (Nat.mul_comm C 3).le)

/-- Double-count the three edges of each ordinary catalogue entry.
This bounds the total number of local absorbers that must be placed. -/
theorem catalogue_size_from_refinement (E : Finset (Sym2 V)) (W : Finset (Finset V)) (M : ℕ)
    (hW : ∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ E)
    (hM : ∀ e ∈ E, (catalogueThrough W e).card ≤ M) : 3*W.card ≤ E.card*M := by
  have hi (T : Finset V) (hT : T ∈ W) :
      (∑ e ∈ E, if e ∈ triEdges T then (1 : ℕ) else 0) = 3 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hW T hT).2]
    simp [card_triEdges_three (hW T hT).1]
  calc
    _ = ∑ _ ∈ W, (3 : ℕ) := by simp [mul_comm]
    _ = ∑ T ∈ W, ∑ e ∈ E, if e ∈ triEdges T then (1 : ℕ) else 0 :=
      sum_congr rfl (fun T hT => (hi T hT).symm)
    _ = ∑ e ∈ E, ∑ T ∈ W, if e ∈ triEdges T then (1 : ℕ) else 0 := sum_comm
    _ ≤ ∑ _ ∈ E, M := by
      apply sum_le_sum
      intro e he
      rw [← sum_filter]
      simpa [catalogueThrough] using hM e he
    _ = _ := by simp

variable [Fintype V]

private theorem edge_finset_from_nondiagonal (G : Finset (Sym2 V)) (hG : ∀ e ∈ G, ¬e.IsDiag) :
    (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).edgeFinset = G := by
  ext e
  rw [SimpleGraph.mem_edgeFinset,SimpleGraph.edgeSet_fromEdgeSet,Set.mem_sdiff]
  exact ⟨fun h => h.1,fun h => ⟨h,hG e h⟩⟩

private theorem oriented_endpoint_count (G : Finset (Sym2 V)) (u v : Sym2 V → V)
    (hG : ∀ e ∈ G, ¬e.IsDiag) (hends : ∀ e ∈ G, s(u e,v e) = e) (w : V) :
    (∑ e ∈ G, ((if w = u e then 1 else 0) + (if w = v e then 1 else 0))) =
      (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w := by
  calc
    _ = ∑ e ∈ G, (if w ∈ e then 1 else 0) := by
      apply sum_congr rfl
      intro e he
      have hne : u e ≠ v e := by
        intro h
        have hh := hG e he
        rw [← hends e he,h] at hh
        simp at hh
      have hh : w ∈ s(u e,v e) ↔ w = u e ∨ w = v e := Sym2.mem_iff
      have hmem : w ∈ e ↔ w = u e ∨ w = v e := by simpa only [hends e he] using hh
      by_cases hu : w = u e <;> by_cases hv : w = v e <;> simp_all [hmem]
    _ = (G.filter (fun e => w ∈ e)).card := by rw [← sum_filter]; simp
    _ = _ := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree,SimpleGraph.incidenceFinset_eq_filter,
        edge_finset_from_nondiagonal G hG]

/-- Final degree bound after installing all routes of the catalogue. -/
theorem protected_catalogue_routes_degree (D : SimpleGraph V) [DecidableRel D.Adj]
    (G : Finset (Sym2 V)) (p : Sym2 V → FourEdgeRoute V) (d R K : ℕ)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hG : ∀ e ∈ G, ¬e.IsDiag)
    (hR : ∀ w, (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w ≤ R)
    (hends : ∀ e ∈ G, s((p e).u,(p e).v) = e)
    (haux : ∀ w, (∑ e ∈ G, (p e).auxUses w) ≤ K) (w : V) :
    ((Round14.protectEdges D (G.biUnion fun e => (p e).edges)).neighborFinset w).card ≤ d+R+2*K := by
  exact (protected_routes_degree D G p w).trans (Nat.add_le_add
    (Nat.add_le_add (hD w) ((oriented_endpoint_count G (fun e => (p e).u) (fun e => (p e).v)
      hG hends w).le.trans (hR w))) (Nat.mul_le_mul_left _ (haux w)))

/-- The cap `12(R+1)` consumes at most one eighth of the vertices,
up to rounding, when the ordinary edge graph has maximum degree `R`. -/
theorem catalogue_route_capacity (G : Finset (Sym2 V)) (R : ℕ) (hG : ∀ e ∈ G, ¬e.IsDiag)
    (hdeg : ∀ w, (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w ≤ R) :
    ∃ B : ℕ, (B : ℝ) ≤ (Fintype.card V : ℝ)/8+1 ∧ 3*G.card ≤ 12*(R+1)*B := by
  let N := Fintype.card V
  let B := N/8+1
  refine ⟨B,?_,?_⟩
  · have h : 8*B ≤ N+8 := by dsimp only [B]; omega
    have hr : 8*(B : ℝ) ≤ (N : ℝ)+8 := by exact_mod_cast h
    linarith
  · let J := SimpleGraph.fromEdgeSet (G : Set (Sym2 V))
    have hs : 2*G.card ≤ N*R := by
      calc
        _ = 2*J.edgeFinset.card := congrArg (fun Q : Finset (Sym2 V) => 2*Q.card)
          (edge_finset_from_nondiagonal G hG).symm
        _ = 2*(@SimpleGraph.edgeFinset V J J.fintypeEdgeSet).card :=
          congrArg (fun f : Fintype J.edgeSet => 2*(@SimpleGraph.edgeFinset V J f).card) (Subsingleton.elim _ _)
        _ = ∑ w : V, J.degree w := (J.sum_degrees_eq_twice_card_edges).symm
        _ ≤ ∑ _ : V, R := sum_le_sum (fun w _ => hdeg w)
        _ = _ := by simp [N]
    have hN : N ≤ 8*B := by dsimp only [B]; omega
    have hR := Nat.mul_le_mul_right R hN
    nlinarith only [hs,hR,Nat.zero_le B]

set_option maxHeartbeats 1700000 in
/-- Apply capped routing to the actual edge set underlying a refined
ordinary catalogue, using its refinement to control path conflicts. -/
theorem route_refined_catalogue_edges (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (D : SimpleGraph V) [DecidableRel D.Adj] (G : Finset (Sym2 V)) (W : Finset (Finset V))
    (hG : ∀ e ∈ G, ¬e.IsDiag) (hthree : ∀ T ∈ W, T.card = 3)
    (d R K B M : ℕ) (hK : 0 < K) (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hGdeg : ∀ w, (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w ≤ R)
    (hM : ∀ e ∈ G, (catalogueThrough W e).card ≤ M) (hcap : 3*G.card ≤ K*B)
    (hspace : (B : ℝ)+12*M+2*(d+R+2*K)+4 < (1-4*d₁)*C.order) :
    ∃ p : Sym2 V → FourEdgeRoute V,
      (∀ e ∈ G, s((p e).u,(p e).v) = e ∧ [(p e).u,(p e).x,(p e).y,(p e).z,(p e).v].Nodup ∧
        (p e).edges ⊆ C.graph.edgeFinset ∧ Disjoint (p e).edges D.edgeFinset ∧ Disjoint (p e).aux (catalogueRoots W e)) ∧
      (∀ e ∈ G, ∀ f ∈ G, e ≠ f → Disjoint (p e).edges (p f).edges) ∧
      (∀ e ∈ G, ∀ f ∈ G, e ≠ f → f ∈ catalogueConflicts W e → Disjoint (p e).aux (p f).aux) ∧
      (∀ w, (∑ e ∈ G, (p e).auxUses w) ≤ K) := by
  have hrep (e : Sym2 V) : ∃ u v : V, s(u,v) = e := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨u,v,rfl⟩
  choose u v hu using hrep
  have hends (e : Sym2 V) (he : e ∈ G) : u e ≠ v e := by
    intro h
    have hh := hG e he
    rw [← hu e,h] at hh
    simp at hh
  obtain ⟨p,hp,hd,hc,hq⟩ := capped_four_edge_routes C hdegree D G u v
    (catalogueRoots W) (catalogueConflicts W) (catalogue_conflicts_symmetric W)
    d R K B (3*M) (3*M) hK hD
    (fun w => (oriented_endpoint_count G u v hG (fun e _ => hu e) w).le.trans (hGdeg w)) hends
    (fun e he => (catalogue_route_exclusions W e M hthree (hM e he)).1)
    (fun e he => (catalogue_route_exclusions W e M hthree (hM e he)).2) hcap
    (by push_cast; linarith)
  refine ⟨p,?_,hd,hc,hq⟩
  intro e he
  obtain ⟨h₁,h₂,h⟩ := hp e he
  exact ⟨by rw [h₁,h₂,hu], h⟩

end
end DLP.Round11

#print axioms DLP.Round11.catalogue_conflicts_symmetric
#print axioms DLP.Round11.catalogue_route_exclusions
#print axioms DLP.Round11.catalogue_size_from_refinement
#print axioms DLP.Round11.protected_catalogue_routes_degree
#print axioms DLP.Round11.catalogue_route_capacity
#print axioms DLP.Round11.route_refined_catalogue_edges
