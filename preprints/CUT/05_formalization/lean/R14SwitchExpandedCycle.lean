module

public import R14SwitchSubdivisionFamily
public import R14SwitchAbsorberFamily
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type} [Fintype V]

/-- The edge set of the oriented route through the three auxiliary
vertices; the central auxiliary is the first coordinate of p. -/
def switchRouteEdges (u v : V) (p : V × V × V) : Finset (Sym2 V) :=
  {s(u,p.2.1),s(p.2.1,p.1),s(p.1,p.2.2),s(p.2.2,v)}

omit [Fintype V] in
theorem switchRouteEdges_reverse (u v : V) (p : V × V × V) :
    switchRouteEdges v u (p.1,p.2.2,p.2.1) = switchRouteEdges u v p := by
  ext e
  simp only [switchRouteEdges,mem_insert,mem_singleton]
  rw [Sym2.eq_swap (a := v) (b := p.2.2),Sym2.eq_swap (a := p.2.2) (b := p.1),
    Sym2.eq_swap (a := p.1) (b := p.2.1),Sym2.eq_swap (a := p.2.1) (b := u)]
  tauto

private def cycleSlot (u : V) (p : V × V × V) (j : Fin 4) : V :=
  ![u,p.2.1,p.1,p.2.2] j

private def blockNext (i : Fin 3) (j : Fin 4) : Fin 3 × Fin 4 :=
  if j = 3 then (finRotate 3 i,0) else (i,finRotate 4 j)

private theorem block_rotation : ∀ (i : Fin 3) (j : Fin 4),
    finProdFinEquiv.symm (finRotate 12 (finProdFinEquiv (i,j))) = blockNext i j := by
  decide

omit [Fintype V] in
private theorem cycleSlot_at_aux {u : V} {p : V × V × V} {j : Fin 4} (h : j ≠ 0) :
    cycleSlot u p j ∈ subdivisionAux p := by
  fin_cases j <;> simp_all [cycleSlot,subdivisionAux]

omit [Fintype V] in
private theorem cycleSlot_injective {u v : V} {p : V × V × V}
    (h : [u,v,p.1,p.2.1,p.2.2].Nodup) : Function.Injective (cycleSlot u p) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
    and_true] at h
  obtain ⟨⟨_,hua,hub,huc⟩,_,⟨hab,hac⟩,hbc⟩ := h
  have hbc' : p.2.1 ≠ p.2.2 := hbc.1
  have hab' : p.1 ≠ p.2.1 := hab
  have hac' : p.1 ≠ p.2.2 := hac
  have huc' : u ≠ p.2.2 := huc
  have hua' : u ≠ p.1 := hua
  have hub' : u ≠ p.2.1 := hub
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cycleSlot,hub',hua',huc',hab',hac',hbc',
    hub'.symm,hua'.symm,huc'.symm,hab'.symm,hac'.symm,hbc'.symm]

set_option maxHeartbeats 1200000 in
/-- Three consistently oriented subdivisions of an ordinary triangle
give a simple twelve-cycle with exactly the three routed edge sets.
The occupied set already contains every vertex of the new cycle. -/
theorem switch_expanded_twelve_cycle (C : Complex V) (x : Fin 3 ↪ V)
    (p : Fin 3 → V × V × V) (S W : Finset V)
    (hx : ∀ i, x i ∈ S) (hSW : S ⊆ W)
    (hp : ∀ i, subdivisionAux (p i) ⊆ W ∧ Disjoint (subdivisionAux (p i)) S ∧
      [x i,x (finRotate 3 i),(p i).1,(p i).2.1,(p i).2.2].Nodup ∧
      C.graph.IsNClique 3 ({x i,(p i).1,(p i).2.1} : Finset V) ∧
      C.graph.IsNClique 3 ({x (finRotate 3 i),(p i).1,(p i).2.2} : Finset V))
    (hd : ∀ i j, i ≠ j → Disjoint (subdivisionAux (p i)) (subdivisionAux (p j))) :
    ∃ L : Fin 12 ↪ V, (∀ j, L j ∈ W) ∧
      (∀ j, C.graph.Adj (L j) (L (finRotate 12 j))) ∧
      twelveCycleEdges L = univ.biUnion (fun i => switchRouteEdges (x i) (x (finRotate 3 i)) (p i)) := by
  let f (ij : Fin 3 × Fin 4) := cycleSlot (x ij.1) (p ij.1) ij.2
  have hfinj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    by_cases hik : i = k
    · subst k
      exact Prod.ext rfl (cycleSlot_injective (hp i).2.2.1 h)
    · exfalso
      by_cases hj : j = 0 <;> by_cases hl : l = 0
      · subst j
        subst l
        exact hik (x.injective h)
      · subst j
        change x i = cycleSlot (x k) (p k) l at h
        exact Finset.disjoint_left.mp (hp k).2.1 (cycleSlot_at_aux hl) (h ▸ hx i)
      · subst l
        change cycleSlot (x i) (p i) j = x k at h
        exact Finset.disjoint_left.mp (hp i).2.1 (cycleSlot_at_aux hj) (h.symm ▸ hx k)
      · change cycleSlot (x i) (p i) j = cycleSlot (x k) (p k) l at h
        have hkl : cycleSlot (x k) (p k) l ∈ subdivisionAux (p k) := cycleSlot_at_aux hl
        exact Finset.disjoint_left.mp (hd i k hik) (cycleSlot_at_aux hj) (h.symm ▸ hkl)
  let fEmb : Fin 3 × Fin 4 ↪ V := ⟨f,hfinj⟩
  let idx : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv
  let L : Fin 12 ↪ V := idx.symm.toEmbedding.trans fEmb
  have hL (i : Fin 3) (j : Fin 4) : L (idx (i,j)) = f (i,j) := by
    simp [L,fEmb]
  have hNext (i : Fin 3) (j : Fin 4) :
      L (finRotate 12 (idx (i,j))) = f (blockNext i j) := by
    change f (finProdFinEquiv.symm (finRotate 12 (finProdFinEquiv (i,j)))) = _
    rw [block_rotation]
  refine ⟨L,?_,?_,?_⟩
  · intro j
    obtain ⟨⟨i,j⟩,rfl⟩ := idx.surjective j
    rw [hL]
    by_cases h : j = 0
    · subst j
      exact hSW (hx i)
    · exact (hp i).1 (cycleSlot_at_aux h)
  · intro j
    obtain ⟨⟨i,j⟩,rfl⟩ := idx.surjective j
    rw [hL,hNext]
    have ⟨_,hub,hab⟩ := is3Clique_triple_iff.mp (hp i).2.2.2.1
    have ⟨_,hvc,hac⟩ := is3Clique_triple_iff.mp (hp i).2.2.2.2
    fin_cases j
    · exact hub
    · exact hab.symm
    · exact hac
    · exact hvc.symm
  · ext e
    simp only [twelveCycleEdges,mem_image,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨⟨i,j⟩,rfl⟩ := idx.surjective j
      rw [hL,hNext]
      refine ⟨i,?_⟩
      fin_cases j <;> simp [switchRouteEdges,f,cycleSlot,blockNext]
    · rintro ⟨i,hi⟩
      simp only [switchRouteEdges,mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨idx (i,0),by rw [hL,hNext]; rfl⟩
      · exact ⟨idx (i,1),by rw [hL,hNext]; rfl⟩
      · exact ⟨idx (i,2),by rw [hL,hNext]; rfl⟩
      · exact ⟨idx (i,3),by rw [hL,hNext]; rfl⟩

end
end DLP.Round14

#print axioms DLP.Round14.switchRouteEdges_reverse
#print axioms DLP.Round14.switch_expanded_twelve_cycle
