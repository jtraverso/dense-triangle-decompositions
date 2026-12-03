module

public import R11ExpandedCatalogueCycle
public import R14SwitchTriangleSlots

@[expose] public section

namespace DLP.Round11
open Finset TypedTriangle SimpleGraph Round14

noncomputable section
open Classical

variable {V : Type} [Fintype V]

private def FourEdgeRoute.reverse (p : FourEdgeRoute V) : FourEdgeRoute V :=
  ⟨p.v,p.z,p.y,p.x,p.u⟩

private theorem FourEdgeRoute.reverse_edges (p : FourEdgeRoute V) : p.reverse.edges = p.edges := by
  ext e
  simp only [FourEdgeRoute.reverse,FourEdgeRoute.edges,mem_insert,mem_singleton]
  rw [Sym2.eq_swap (a := p.v) (b := p.z),Sym2.eq_swap (a := p.z) (b := p.y),
    Sym2.eq_swap (a := p.y) (b := p.x),Sym2.eq_swap (a := p.x) (b := p.u)]
  tauto

private theorem FourEdgeRoute.reverse_aux (p : FourEdgeRoute V) : p.reverse.aux = p.aux := by
  ext e
  simp only [FourEdgeRoute.reverse,FourEdgeRoute.aux,mem_insert,mem_singleton]
  tauto

private theorem orient_four_edge_route (p : FourEdgeRoute V) (u v : V) (he : s(p.u,p.v) = s(u,v))
    (hp : [p.u,p.x,p.y,p.z,p.v].Nodup) :
    ∃ q : FourEdgeRoute V, q.u = u ∧ q.v = v ∧ [q.u,q.x,q.y,q.z,q.v].Nodup ∧
      q.aux = p.aux ∧ q.edges = p.edges := by
  rcases Sym2.eq_iff.mp he with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact ⟨p,hu,hv,hp,rfl,rfl⟩
  · refine ⟨p.reverse,hv,hu,?_,p.reverse_aux,p.reverse_edges⟩
    simpa only [FourEdgeRoute.reverse,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append] using
      (List.nodup_reverse.mpr hp)

set_option maxHeartbeats 2200000 in
/-- The cycles needed for the ordinary catalogue come from the routed
edge sets themselves, with orientations chosen separately in each
triangle. Preserved reserve edges contribute a single step each. -/
theorem routed_catalogue_triangle (C : Complex V) (G : Finset (Sym2 V)) (W : Finset (Finset V))
    (p : Sym2 V → FourEdgeRoute V) (T : Finset V) (hT : T ∈ W) (hthree : T.card = 3)
    (hpreserved : ∀ e ∈ triEdges T, e ∉ G → e ∈ C.graph.edgeFinset)
    (hp : ∀ e ∈ G, s((p e).u,(p e).v) = e ∧ [(p e).u,(p e).x,(p e).y,(p e).z,(p e).v].Nodup ∧
      (p e).edges ⊆ C.graph.edgeFinset ∧ Disjoint (p e).aux (catalogueRoots W e))
    (hd : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → f ∈ catalogueConflicts W e → Disjoint (p e).aux (p f).aux) :
    ∃ n : ℕ, (n = 3 ∨ n = 6 ∨ n = 9 ∨ n = 12) ∧ ∃ L : Fin n ↪ V,
      (∀ j, C.graph.Adj (L j) (L (finRotate n j))) ∧
      univ.image (fun j => s(L j,L (finRotate n j))) =
        (triEdges T).biUnion (fun e => if e ∈ G then (p e).edges else {e}) := by
  let x := triangleVertexSlots T hthree
  let e (i : Fin 3) := (triangleEdgeSlots T hthree i).val
  have he (i : Fin 3) : e i = s(x i,x (finRotate 3 i)) := rfl
  have het (i : Fin 3) : e i ∈ triEdges T := (triangleEdgeSlots T hthree i).property
  let m : TriangleRouteMask := (decide (e 0 ∈ G),decide (e 1 ∈ G),decide (e 2 ∈ G))
  have hm (i : Fin 3) : m.active i = true ↔ e i ∈ G := by
    fin_cases i <;> simp [m,TriangleRouteMask.active]
  have ho (i : Fin 3) : ∃ q : FourEdgeRoute V, m.active i = true →
      q.u = x i ∧ q.v = x (finRotate 3 i) ∧ [q.u,q.x,q.y,q.z,q.v].Nodup ∧
        q.aux = (p (e i)).aux ∧ q.edges = (p (e i)).edges := by
    by_cases h : m.active i = true
    · have hi := (hm i).mp h
      obtain ⟨q,hq⟩ := orient_four_edge_route (p (e i)) _ _ ((hp _ hi).1.trans (he i)) (hp _ hi).2.1
      exact ⟨q,fun _ => hq⟩
    · exact ⟨p (e i),fun hh => (h hh).elim⟩
  choose q hq using ho
  have hroot (i : Fin 3) : T ⊆ catalogueRoots W (e i) := by
    intro u hu
    exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hT,het i⟩,hu⟩
  obtain ⟨L,hL⟩ := expanded_catalogue_cycle m x q T (triangleVertexSlots_mem T hthree) (by
    intro i hi
    obtain ⟨hu,hv,hn,ha,_⟩ := hq i hi
    exact ⟨hu,hv,hn,ha ▸ ((hp _ ((hm i).mp hi)).2.2.2.mono_right (hroot i))⟩) (by
    intro i j hij hi hj
    have hne : e i ≠ e j := fun hh => hij ((triangleEdgeSlots T hthree).injective (Subtype.ext hh))
    have hcon : e j ∈ catalogueConflicts W (e i) :=
      mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨hT,het i⟩,het j⟩
    rw [(hq i hi).2.2.2.1,(hq j hj).2.2.2.1]
    exact hd _ ((hm i).mp hi) _ ((hm j).mp hj) hne hcon)
  have heq : univ.image (fun j => s(L j,L (finRotate m.length j))) =
      (triEdges T).biUnion (fun a => if a ∈ G then (p a).edges else {a}) := by
    rw [hL]
    have hbranch (i : Fin 3) : (if m.active i then (q i).edges else {s(x i,x (finRotate 3 i))}) =
        if e i ∈ G then (p (e i)).edges else {e i} := by
      by_cases hi : m.active i = true
      · simp only [ite_eq_left hi,ite_eq_left ((hm i).mp hi),(hq i hi).2.2.2.2]
      · have hi' : e i ∉ G := fun h => hi ((hm i).mpr h)
        rw [ite_eq_right hi,ite_eq_right hi',he]
    simp only [hbranch]
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨e i,het i,hi⟩
    · intro ha
      obtain ⟨f,hf,ha⟩ := mem_biUnion.mp ha
      obtain ⟨i,hi⟩ := (triangleEdgeSlots T hthree).surjective ⟨f,hf⟩
      have he' : e i = f := congrArg Subtype.val hi
      exact mem_biUnion.mpr ⟨i,mem_univ _,he'.symm ▸ ha⟩
  refine ⟨m.length,triangle_route_mask_length m,L,?_,heq⟩
  intro i
  have h : s(L i,L (finRotate m.length i)) ∈ (triEdges T).biUnion
      (fun a => if a ∈ G then (p a).edges else {a}) := heq ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨a,ha,he'⟩ := mem_biUnion.mp h
  by_cases haG : a ∈ G
  · rw [ite_eq_left haG] at he'
    exact mem_edgeFinset.mp ((hp a haG).2.2.1 he')
  · rw [ite_eq_right haG,mem_singleton] at he'
    have h := hpreserved a ha haG
    rw [← he'] at h
    exact mem_edgeFinset.mp h

end
end DLP.Round11

#print axioms DLP.Round11.routed_catalogue_triangle
