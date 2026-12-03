module

public import R14SwitchExpandedCycle

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph

noncomputable section
open Classical

variable {V K : Type} [Fintype V]

/-- Connect one triangle occurrence to its three assigned routes.
Matched routes can be used in either orientation without changing
their physical edge sets. -/
theorem switch_cycle_of_assigned_routes (C : Complex V) (x : Fin 3 ↪ V)
    (S W : Finset V) (hx : ∀ i, x i ∈ S) (hSW : S ⊆ W)
    (u v : K → V) (p : K → V × V × V) (q : Fin 3 ↪ K)
    (hlabel : ∀ i, s(x i,x (finRotate 3 i)) = s(u (q i),v (q i)))
    (hp : ∀ i : Fin 3, subdivisionAux (p (q i)) ⊆ W ∧ Disjoint (subdivisionAux (p (q i))) S ∧
      [u (q i),v (q i),(p (q i)).1,(p (q i)).2.1,(p (q i)).2.2].Nodup ∧
      C.graph.IsNClique 3 ({u (q i),(p (q i)).1,(p (q i)).2.1} : Finset V) ∧
      C.graph.IsNClique 3 ({v (q i),(p (q i)).1,(p (q i)).2.2} : Finset V))
    (hd : ∀ i j : Fin 3, i ≠ j → Disjoint (subdivisionAux (p (q i))) (subdivisionAux (p (q j)))) :
    ∃ L : Fin 12 ↪ V, (∀ j, L j ∈ W) ∧
      (∀ j, C.graph.Adj (L j) (L (finRotate 12 j))) ∧
      twelveCycleEdges L = univ.biUnion (fun i => switchRouteEdges (u (q i)) (v (q i)) (p (q i))) := by
  let pp (i : Fin 3) :=
    if x i = u (q i) then p (q i) else ((p (q i)).1,(p (q i)).2.2,(p (q i)).2.1)
  have hright (i : Fin 3) (hh : x i = u (q i)) : x (finRotate 3 i) = v (q i) := by
    rcases Sym2.eq_iff.mp (hlabel i) with ⟨_,h⟩ | ⟨_,h'⟩
    · exact h
    · have hneq : ∀ j : Fin 3, j ≠ finRotate 3 j := by decide
      exact (x.injective.ne (hneq i) (hh.trans h'.symm)).elim
  have haux (i : Fin 3) : subdivisionAux (pp i) = subdivisionAux (p (q i)) := by
    unfold pp
    split_ifs
    · rfl
    · ext z
      simp only [subdivisionAux,mem_insert,mem_singleton]
      tauto
  have hparts (i : Fin 3) :
      subdivisionAux (pp i) ⊆ W ∧ Disjoint (subdivisionAux (pp i)) S ∧
      [x i,x (finRotate 3 i),(pp i).1,(pp i).2.1,(pp i).2.2].Nodup ∧
      C.graph.IsNClique 3 ({x i,(pp i).1,(pp i).2.1} : Finset V) ∧
      C.graph.IsNClique 3 ({x (finRotate 3 i),(pp i).1,(pp i).2.2} : Finset V) := by
    obtain ⟨hsub,hdis,hnd,hl,hr⟩ := hp i
    rw [haux]
    refine ⟨hsub,hdis,?_⟩
    by_cases hh : x i = u (q i)
    · simpa only [pp,ite_eq_left hh,hh,hright i hh] using And.intro hnd (And.intro hl hr)
    · obtain ⟨hl',hr'⟩ := (Sym2.eq_iff.mp (hlabel i)).resolve_left (fun h => hh h.1)
      simp only [pp,ite_eq_right hh,hl',hr']
      have hperm : [v (q i),u (q i),(p (q i)).1,(p (q i)).2.2,(p (q i)).2.1].Perm
          [u (q i),v (q i),(p (q i)).1,(p (q i)).2.1,(p (q i)).2.2] := by
        apply List.Perm.trans (List.Perm.swap _ _ _)
        exact (((List.Perm.swap _ _ []).cons _).cons _).cons _
      exact ⟨hperm.nodup_iff.mpr hnd,hr,hl⟩
  have hroute (i : Fin 3) :
      switchRouteEdges (x i) (x (finRotate 3 i)) (pp i) = switchRouteEdges (u (q i)) (v (q i)) (p (q i)) := by
    by_cases hh : x i = u (q i)
    · simp only [pp,ite_eq_left hh,hh,hright i hh]
    · obtain ⟨hl',hr'⟩ := (Sym2.eq_iff.mp (hlabel i)).resolve_left (fun h => hh h.1)
      simpa only [pp,ite_eq_right hh,hl',hr'] using switchRouteEdges_reverse (u (q i)) (v (q i)) (p (q i))
  obtain ⟨L,hLW,hLa,hLe⟩ := switch_expanded_twelve_cycle C x pp S W hx hSW hparts
    (fun i j hij => by rw [haux i,haux j]; exact hd i j hij)
  refine ⟨L,hLW,hLa,?_⟩
  rw [hLe]
  exact biUnion_congr rfl (fun i _ => hroute i)

end
end DLP.Round14

#print axioms DLP.Round14.switch_cycle_of_assigned_routes
