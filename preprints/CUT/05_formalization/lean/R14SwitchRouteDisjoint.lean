module

public import R14SwitchExpandedCycle

@[expose] public section

namespace DLP.Round14
open Finset

noncomputable section
open Classical

variable {V : Type}

theorem switchRoute_has_aux {u v : V} {p : V × V × V} {e : Sym2 V}
    (he : e ∈ switchRouteEdges u v p) : ∃ x ∈ e, x ∈ subdivisionAux p := by
  simp only [switchRouteEdges,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨p.2.1,by simp,by simp [subdivisionAux]⟩
  · exact ⟨p.2.1,by simp,by simp [subdivisionAux]⟩
  · exact ⟨p.1,by simp,by simp [subdivisionAux]⟩
  · exact ⟨p.2.2,by simp,by simp [subdivisionAux]⟩

theorem switchRoute_vertex_support {u v : V} {p : V × V × V} {e : Sym2 V}
    (he : e ∈ switchRouteEdges u v p) {x : V} (hx : x ∈ e) :
    x = u ∨ x = v ∨ x ∈ subdivisionAux p := by
  simp only [switchRouteEdges,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hx <;>
    rcases hx with rfl | rfl <;> simp [subdivisionAux]

/-- Different assigned routes share no physical edge. Root endpoints
may repeat across routes since every routed edge has an auxiliary. -/
theorem switch_routes_disjoint {u v u' v' : V} {p q : V × V × V} (S : Finset V)
    (hu : u' ∈ S) (hv : v' ∈ S)
    (hp : Disjoint (subdivisionAux p) S)
    (hpq : Disjoint (subdivisionAux p) (subdivisionAux q)) :
    Disjoint (switchRouteEdges u v p) (switchRouteEdges u' v' q) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨x,hxe,hx⟩ := switchRoute_has_aux he
  rcases switchRoute_vertex_support hf hxe with rfl | rfl | hxq
  · exact Finset.disjoint_left.mp hp hx hu
  · exact Finset.disjoint_left.mp hp hx hv
  · exact Finset.disjoint_left.mp hpq hx hxq

end
end DLP.Round14

#print axioms DLP.Round14.switch_routes_disjoint
