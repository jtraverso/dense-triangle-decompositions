module

public import R14SwitchRouteDisjoint
public import R11OrdinaryTransformer

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle
open DLP.Round11

noncomputable section
open Classical

variable {V : Type} [Fintype V]

def switchWedgeEdges (u v a : V) : Finset (Sym2 V) := {s(u,a),s(v,a)}

omit [Fintype V] in
theorem switchWedge_vertex_support {u v a : V} {e : Sym2 V}
    (he : e ∈ switchWedgeEdges u v a) {z : V} (hz : z ∈ e) : z = u ∨ z = v ∨ z = a := by
  simp only [switchWedgeEdges,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hz <;> rcases hz with rfl | rfl <;> simp

omit [Fintype V] in
theorem switchRoute_outer_aux {u v : V} {p : V × V × V} {e : Sym2 V}
    (he : e ∈ switchRouteEdges u v p) : ∃ z ∈ e, z = p.2.1 ∨ z = p.2.2 := by
  simp only [switchRouteEdges,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨p.2.1,by simp,Or.inl rfl⟩
  · exact ⟨p.2.1,by simp,Or.inl rfl⟩
  · exact ⟨p.2.2,by simp,Or.inr rfl⟩
  · exact ⟨p.2.2,by simp,Or.inr rfl⟩

omit [Fintype V] in
theorem switchWedge_route_disjoint {u v : V} {p : V × V × V}
    (h : [u,v,p.1,p.2.1,p.2.2].Nodup) :
    Disjoint (switchWedgeEdges u v p.1) (switchRouteEdges u v p) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at h
  obtain ⟨⟨_,_,hub,huc⟩,⟨_,hvb,hvc⟩,⟨hab,hac⟩,_⟩ := h
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨z,hz,hz'⟩ := switchRoute_outer_aux hf
  rcases hz' with rfl | rfl
  · exact (switchWedge_vertex_support he hz).elim (fun hh => hub hh.symm) (fun h =>
      h.elim (fun hh => hvb hh.symm) (fun hh => hab hh.symm))
  · exact (switchWedge_vertex_support he hz).elim (fun hh => huc hh.symm) (fun h =>
      h.elim (fun hh => hvc hh.symm) (fun hh => hac hh.symm))

theorem ordinary_singleton_mode (C : Complex V) (T : Finset V) (h : C.graph.IsNClique 3 T) :
    IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C))
      (triEdges T) {T} := by
  refine ⟨?_,?_,by simp⟩
  · intro U hU
    obtain rfl := mem_singleton.mp hU
    exact (TypedEncoding.isAllowed_iff (ordinaryComplex C) _).mpr (mem_cliqueFinset_iff.mpr h)
  · simp

/-- The two local families replace one original edge by its route,
keeping the wedge as a common interface. -/
theorem switch_subdivision_modes (C : Complex V) {u v : V} {p : V × V × V}
    (hn : [u,v,p.1,p.2.1,p.2.2].Nodup)
    (hI : C.graph.IsNClique 3 ({u,v,p.1} : Finset V))
    (hII₀ : C.graph.IsNClique 3 ({u,p.1,p.2.1} : Finset V))
    (hII₁ : C.graph.IsNClique 3 ({v,p.1,p.2.2} : Finset V)) :
    let H := TypedEncoding.host (ordinaryComplex C)
    let F := TypedEncoding.types (ordinaryComplex C)
    let P := switchWedgeEdges u v p.1
    let Q := switchRouteEdges u v p
    IsDecomposition H F ({s(u,v)} ∪ P) {{u,v,p.1}} ∧
      IsDecomposition H F (P ∪ Q) (({{u,p.1,p.2.1}} : Finset (Finset V)) ∪ {{v,p.1,p.2.2}}) := by
  intro H F P Q
  obtain ⟨h₁,h₂,hdis⟩ := switch_subdivision_boundaries hn
  have h₂' : triEdges ({u,p.1,p.2.1} : Finset V) ∪ triEdges ({v,p.1,p.2.2} : Finset V) = P ∪ Q := by
    rw [h₂]
    dsimp only [P,Q,switchWedgeEdges,switchRouteEdges]
    rw [Sym2.eq_swap (a := p.2.1) (b := p.1),Sym2.eq_swap (a := p.2.2) (b := v)]
  refine ⟨?_,?_⟩
  · have hh := ordinary_singleton_mode C _ hI
    rw [h₁] at hh
    exact hh
  · rw [← h₂']
    exact (ordinary_singleton_mode C _ hII₀).union (ordinary_singleton_mode C _ hII₁) hdis

omit [Fintype V] in
/-- Reversing a matched route exchanges its outer auxiliary vertices.
The two local triangle families themselves are identical as sets. -/
theorem switch_subdivision_modes_reverse (u v : V) (p : V × V × V) :
    ({{v,u,p.1}} : Finset (Finset V)) = {{u,v,p.1}} ∧
      (({{v,p.1,p.2.2}} : Finset (Finset V)) ∪ {{u,p.1,p.2.1}}) =
        (({{u,p.1,p.2.1}} : Finset (Finset V)) ∪ {{v,p.1,p.2.2}}) := by
  exact ⟨congrArg singleton (insert_comm v u {p.1}),union_comm _ _⟩

end
end DLP.Round14

#print axioms DLP.Round14.switchWedge_route_disjoint
#print axioms DLP.Round14.switch_subdivision_modes
#print axioms DLP.Round14.switch_subdivision_modes_reverse
