module

public import R11CatalogueAbsorberFamily
public import R11CatalogueModes
public import R11RoutedTriangle

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type} [Fintype V]

set_option maxHeartbeats 3600000 in
/-- Route the ordinary absorber edges and install a fixed catalogue
of ordinary triangles for every selected residual. The reserve edges
retain their original labels, and every selector uses the same private
edges. The output also controls the degree of those edges. -/
theorem install_ordinary_refined_catalogue (C : Complex V) {d₁ : ℝ}
    (hN : 0 < C.order) (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (D : SimpleGraph V) [DecidableRel D.Adj] (G X : Finset (Sym2 V)) (W : Finset (Finset V))
    (hGX : Disjoint G X) (hX : X ⊆ D.edgeFinset) (hXC : X ⊆ C.graph.edgeFinset)
    (hG : ∀ e ∈ G, ¬e.IsDiag) (hW : ∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ G ∪ X)
    (d R M K B K' B' : ℕ) (hK : 0 < K) (hK' : 0 < K')
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w ≤ R)
    (hM : ∀ e ∈ G ∪ X, (catalogueThrough W e).card ≤ M)
    (hcap : 3*G.card ≤ K*B) (hcap' : 45*W.card ≤ K'*B')
    (hspace : (B : ℝ)+12*M+2*(d+R+2*K)+4 < (1-4*d₁)*C.order)
    (hspace' : (B' : ℝ)+57+4*((d+R+2*K)+144*((d+R+2*K)*M+K')) ≤ (1-4*d₁)*C.order) :
    ∃ J : Finset (Sym2 V), ∃ catalogue : Finset (Finset V),
      Disjoint J D.edgeFinset ∧ J ⊆ C.graph.edgeFinset ∧
      (∀ w, (J.filter (fun e => w ∈ e)).card ≤ d+R+2*K+144*((d+R+2*K)*M+K')) ∧
      (∀ T ∈ catalogue, T.card = 3 ∧ triEdges T ⊆ J ∪ X) ∧
      (∀ e, (catalogueThrough catalogue e).card ≤ M + 2) ∧
      ∀ L ⊆ X, ∀ Q ⊆ W, Q.biUnion triEdges = G ∪ L →
        (↑Q : Set (Finset V)).PairwiseDisjoint triEdges →
        ∃ F ⊆ catalogue, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
          (TypedEncoding.types (ordinaryComplex C)) (J ∪ L) F := by
  obtain ⟨p,hp,hpaths,hconf,hquota⟩ := route_refined_catalogue_edges C hd D G W hG
    (fun T hT => (hW T hT).1) d R K B M hK hD hR (fun e he => hM e (mem_union_left _ he)) hcap hspace
  let routes := G.biUnion (fun e => (p e).edges)
  let used := Round14.protectEdges D routes
  let f (e : Sym2 V) := if e ∈ G then (p e).edges else {e}
  have hroutes : routes ⊆ C.graph.edgeFinset := by
    intro e he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    exact (hp a ha).2.2.1 he
  have hroutesUsed : routes ⊆ used.edgeFinset := by
    intro e he
    rw [mem_edgeFinset,show used = D ⊔ fromEdgeSet (routes : Set (Sym2 V)) from rfl,
      edgeSet_sup,Set.mem_union,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
    exact Or.inr ⟨he,C.graph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hroutes he))⟩
  have hDused : D.edgeFinset ⊆ used.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (edgeSet_mono (le_sup_left : D ≤ used) (mem_edgeFinset.mp he))
  have hXused := hX.trans hDused
  have hf : (↑(G ∪ X) : Set (Sym2 V)).PairwiseDisjoint f :=
    physical_route_ownership G X p hpaths (fun e he => (hp e he).2.2.2.1.mono_right hX)
  have hused := protected_catalogue_routes_degree D G p d R K hD hG hR
    (fun e he => (hp e he).1) hquota
  have hcycle (T : Finset V) (hT : T ∈ W) := routed_catalogue_triangle C G W p T hT (hW T hT).1
    (fun e he hg => hXC ((mem_union.mp ((hW T hT).2 he)).resolve_left hg))
    (fun e he => ⟨(hp e he).1,(hp e he).2.1,(hp e he).2.2.1,(hp e he).2.2.2.2⟩) hconf
  have hex (T : Finset V) : ∃ a : Σ n : ℕ, Fin n ↪ V, T ∈ W →
      (a.1 = 3 ∨ a.1 = 6 ∨ a.1 = 9 ∨ a.1 = 12) ∧
      (∀ j, C.graph.Adj (a.2 j) (a.2 (finRotate a.1 j))) ∧
      univ.image (fun j => s(a.2 j,a.2 (finRotate a.1 j))) = (triEdges T).biUnion f := by
    by_cases hT : T ∈ W
    · obtain ⟨n,hn,l,hl,hb⟩ := hcycle T hT
      exact ⟨⟨n,l⟩,fun _ => ⟨hn,hl,hb⟩⟩
    · exact ⟨⟨0,⟨Fin.elim0,fun j => j.elim0⟩⟩,fun h => (hT h).elim⟩
  choose a ha using hex
  let n (T : Finset V) := (a T).1
  let l (T : Finset V) : Fin (n T) ↪ V := (a T).2
  let root (T : Finset V) := univ.image (l T)
  let P (T : Finset V) := univ.image (fun j => s(l T j,l T (finRotate (n T) j)))
  have hboundary (T : Finset V) (hT : T ∈ W) : P T = (triEdges T).biUnion f := (ha T hT).2.2
  have hP (T : Finset V) (hT : T ∈ W) : P T ⊆ used.edgeFinset := by
    rw [show P T = (triEdges T).biUnion f from hboundary T hT]
    intro e he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    by_cases h : a ∈ G
    · exact hroutesUsed (mem_biUnion.mpr ⟨a,h,by simpa only [f,ite_eq_left h] using he⟩)
    · have haX := (mem_union.mp ((hW T hT).2 ha)).resolve_left h
      have hea : e = a := by simpa [f,h] using he
      exact hea.symm ▸ hXused haX
  have hinc (T : Finset V) (_ : T ∈ W) (w : V) (hw : w ∈ root T) : ∃ e ∈ P T, w ∈ e := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact ⟨_,mem_image.mpr ⟨j,mem_univ _,rfl⟩,by simp⟩
  have href (e : Sym2 V) : (W.filter (fun T => e ∈ P T)).card ≤ M := by
    have heq : W.filter (fun T => e ∈ P T) = W.filter (fun T => e ∈ (triEdges T).biUnion f) :=
      filter_congr (fun T hT => by rw [hboundary T hT])
    rw [heq]
    exact expand_catalogue_refinement (G ∪ X) W triEdges f M (fun T hT => (hW T hT).2) hf hM e
  have hroot (w : V) : (W.filter (fun T => w ∈ root T)).card ≤ (d+R+2*K)*M := by
    refine (catalogue_vertex_root_bound W used.edgeFinset root P M w hP
      (fun T hT => hinc T hT w) (fun e _ => href e)).trans (Nat.mul_le_mul_right M ?_)
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]
    exact hused w
  obtain ⟨J,aux,hJ,hdis,haux⟩ := place_catalogue_absorber_family C hN hd W n l
    (fun T hT => (ha T hT).1) (fun T hT => (ha T hT).2.1) used
    (d+R+2*K) ((d+R+2*K)*M) K' B' hK' hused hroot hcap' (by push_cast; exact hspace')
  have hsep (T : Finset V) (hT : T ∈ W) (U : Finset V) (hU : U ∈ W) :
      Disjoint (J T) ((triEdges U).biUnion f) :=
    (hJ T hT).2.2.1.mono_right ((hboundary U hU) ▸ hP U hU)
  have hAbs (T : Finset V) (hT : T ∈ W) : IsAbsorber
      (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C))
      (J T) ((triEdges T).biUnion f) := (hboundary T hT) ▸ (hJ T hT).2.2.2.1
  obtain ⟨catalogue,hcatSupport,hcatRef,hcat⟩ := routed_catalogue_fixed_modes W triEdges f J hdis hsep hAbs
  refine ⟨W.biUnion J ∪ routes,catalogue,?_,?_,?_,?_,?_,?_⟩
  · apply disjoint_union_left.mpr
    constructor <;> apply Finset.disjoint_left.mpr <;> intro e he heD
    · obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
      exact Finset.disjoint_left.mp (hJ T hT).2.2.1 he (hDused heD)
    · obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
      exact Finset.disjoint_left.mp (hp a ha).2.2.2.1 he heD
  · apply union_subset _ hroutes
    intro e he
    obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
    obtain ⟨S,hS⟩ := (hAbs T hT).2.1
    obtain ⟨U,hU,heU⟩ := hS.exists_mem he
    have h := triEdges_subset_edges (hS.1 U hU) heU
    unfold TypedTriangle.edges at h
    exact mem_edgeFinset.mpr (mem_filter.mp h).2
  · intro w
    let D' := Round14.protectEdges used (W.biUnion J)
    have hsubset : W.biUnion J ∪ routes ⊆ D'.edgeFinset := by
      intro e he
      rw [mem_edgeFinset,show D' = used ⊔ fromEdgeSet (W.biUnion J : Set (Sym2 V)) from rfl,
        edgeSet_sup,Set.mem_union,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
      rcases mem_union.mp he with he | he
      · obtain ⟨T,hT,he'⟩ := mem_biUnion.mp he
        exact Or.inr ⟨he,Round14.absorber_edges_no_loops (hAbs T hT) e he'⟩
      · exact Or.inl (mem_edgeFinset.mp (hroutesUsed he))
    refine (card_le_card (filter_subset_filter _ hsubset)).trans ?_
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]
    exact (protected_absorber_degree used W J root aux 144 w (fun T hT => (hJ T hT).1)
      (fun T hT => (hJ T hT).2.2.2.2)).trans
      (Nat.add_le_add (hused w) (Nat.mul_le_mul_left _ (Nat.add_le_add (hroot w) (haux w))))
  · intro T hT
    refine ⟨(hcatSupport T hT).1,?_⟩
    intro e he
    obtain ⟨U,hU,he⟩ := mem_biUnion.mp ((hcatSupport T hT).2 he)
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨U,hU,he⟩))
    · obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
      by_cases h : a ∈ G
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨a,h,by simpa [f,h] using he⟩))
      · have haX := (mem_union.mp ((hW U hU).2 ha)).resolve_left h
        have hea : e = a := by simpa [f,h] using he
        exact mem_union_right _ (hea.symm ▸ haX)
  · intro e
    have hj : (W.filter (fun U => e ∈ J U)).card ≤ 1 := by
      rw [card_le_one]
      intro T hT U hU
      obtain ⟨hT,heT⟩ := mem_filter.mp hT
      obtain ⟨hU,heU⟩ := mem_filter.mp hU
      by_contra hne
      exact Finset.disjoint_left.mp (hdis hT hU hne) heT heU
    have hp := expand_catalogue_refinement (G ∪ X) W triEdges f M (fun T hT => (hW T hT).2) hf hM e
    unfold catalogueThrough
    exact (hcatRef e).trans (by omega)
  · intro L hL Q hQ hun hpart
    have hGL : G ∪ L ⊆ G ∪ X := by
      intro e he
      exact mem_union.mpr ((mem_union.mp he).imp id (fun h => hL h))
    have hfL : (↑(G ∪ L) : Set (Sym2 V)).PairwiseDisjoint f :=
      fun _ he _ he' hne => hf (hGL he) (hGL he') hne
    obtain ⟨F,hF,hmode'⟩ := hcat (G ∪ L) Q hQ hun hpart hfL
    refine ⟨F,hF,?_⟩
    rw [expanded_residual_edges G L p (hGX.mono_right hL),← union_assoc] at hmode'
    exact hmode'

end
end DLP.Round11

#print axioms DLP.Round11.install_ordinary_refined_catalogue
