module

public import R14SwitchCycleRouting
public import R14SwitchRouteDisjoint

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph

noncomputable section
open Classical

variable {V I J : Type} [Fintype V] [Fintype I] [Fintype J]

set_option maxHeartbeats 1600000 in
/-- Route the two matched sides of a signed incidence relation. A route
is built once for each matched side index. On either sign, the expanded
cycles partition exactly the same physical edge set. -/
theorem switch_routed_sides (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (S : Finset V) (x : I → Fin 3 ↪ V) (y : J → Fin 3 ↪ V)
    (hx : ∀ i t, x i t ∈ S) (hy : ∀ j t, y j t ∈ S)
    (hxAdj : ∀ i t, C.graph.Adj (x i t) (x i (finRotate 3 t)))
    (matchSides : I × Fin 3 ≃ J × Fin 3)
    (hmatch : ∀ b : I × Fin 3, let a := matchSides b
      s(y a.1 a.2,y a.1 (finRotate 3 a.2)) = s(x b.1 b.2,x b.1 (finRotate 3 b.2)))
    (hspace : (S.card : ℝ)+3*Fintype.card (I × Fin 3)+4 < (1-4*d₁)*C.order) :
    ∃ L : I → Fin 12 ↪ V, ∃ R : J → Fin 12 ↪ V, ∃ W : Finset V,
      S ⊆ W ∧ W.card ≤ S.card+3*Fintype.card (I × Fin 3) ∧
      (∀ i t, L i t ∈ W ∧ C.graph.Adj (L i t) (L i (finRotate 12 t))) ∧
      (∀ j t, R j t ∈ W ∧ C.graph.Adj (R j t) (R j (finRotate 12 t))) ∧
      (∀ i i', i ≠ i' → Disjoint (twelveCycleEdges (L i)) (twelveCycleEdges (L i'))) ∧
      (∀ j j', j ≠ j' → Disjoint (twelveCycleEdges (R j)) (twelveCycleEdges (R j'))) ∧
      univ.biUnion (fun i => twelveCycleEdges (L i)) = univ.biUnion (fun j => twelveCycleEdges (R j)) ∧
      ∃ p : I × Fin 3 → V × V × V,
        let u (b : I × Fin 3) := x b.1 b.2
        let v (b : I × Fin 3) := x b.1 (finRotate 3 b.2)
        let K (b : I × Fin 3) := switchRouteEdges (u b) (v b) (p b)
        (∀ b, subdivisionAux (p b) ⊆ W ∧ Disjoint (subdivisionAux (p b)) S ∧
          [u b,v b,(p b).1,(p b).2.1,(p b).2.2].Nodup ∧
          C.graph.IsNClique 3 ({u b,v b,(p b).1} : Finset V) ∧
          C.graph.IsNClique 3 ({u b,(p b).1,(p b).2.1} : Finset V) ∧
          C.graph.IsNClique 3 ({v b,(p b).1,(p b).2.2} : Finset V)) ∧
        (∀ a b, a ≠ b → Disjoint (subdivisionAux (p a)) (subdivisionAux (p b))) ∧
        (∀ i, twelveCycleEdges (L i) = univ.biUnion (fun t => K (i,t))) ∧
        (∀ j, twelveCycleEdges (R j) = univ.biUnion (fun t => K (matchSides.symm (j,t)))) := by
  let u (b : I × Fin 3) := x b.1 b.2
  let v (b : I × Fin 3) := x b.1 (finRotate 3 b.2)
  obtain ⟨p,W,hSW,hW,hparts,hdis⟩ := switch_subdivision_family C hd S univ u v
    (fun ⟨i,t⟩ _ => hxAdj i t) (by simpa using hspace)
  let K (b : I × Fin 3) := switchRouteEdges (u b) (v b) (p b)
  have hK (a b : I × Fin 3) (hab : a ≠ b) : Disjoint (K a) (K b) :=
    switch_routes_disjoint S (hx b.1 b.2) (hx b.1 (finRotate 3 b.2))
      (hparts a (mem_univ a)).2.1 (hdis a (mem_univ a) b (mem_univ b) hab)
  let tL (i : I) : Fin 3 ↪ (I × Fin 3) := ⟨fun t => (i,t),fun a b h => congrArg Prod.snd h⟩
  let tR (j : J) : Fin 3 ↪ (I × Fin 3) :=
    (⟨fun t => (j,t),fun a b h => congrArg Prod.snd h⟩ : Fin 3 ↪ (J × Fin 3)).trans
      matchSides.symm.toEmbedding
  have hLL (i : I) :
      ∃ A : Fin 12 ↪ V, (∀ t, A t ∈ W) ∧
        (∀ t, C.graph.Adj (A t) (A (finRotate 12 t))) ∧
        twelveCycleEdges A = univ.biUnion (fun t => K (i,t)) := by
    exact switch_cycle_of_assigned_routes C (x i) S W (hx i) hSW u v p (tL i)
      (fun _ => rfl) (fun t =>
        ⟨(hparts (i,t) (mem_univ _)).1,(hparts (i,t) (mem_univ _)).2.1,
          (hparts (i,t) (mem_univ _)).2.2.1,(hparts (i,t) (mem_univ _)).2.2.2.2.1,
          (hparts (i,t) (mem_univ _)).2.2.2.2.2⟩)
      (fun t t' h => hdis _ (mem_univ _) _ (mem_univ _) ((tL i).injective.ne h))
  have hRR (j : J) :
      ∃ A : Fin 12 ↪ V, (∀ t, A t ∈ W) ∧
        (∀ t, C.graph.Adj (A t) (A (finRotate 12 t))) ∧
        twelveCycleEdges A = univ.biUnion (fun t => K (matchSides.symm (j,t))) := by
    refine switch_cycle_of_assigned_routes C (y j) S W (hy j) hSW u v p (tR j) ?_ ?_ ?_
    · intro t
      have hh := hmatch (matchSides.symm (j,t))
      change s(y j t,y j (finRotate 3 t)) =
        s(u (matchSides.symm (j,t)),v (matchSides.symm (j,t)))
      simpa only [Equiv.apply_symm_apply,u,v] using hh
    · intro t
      have hh := hparts (tR j t) (mem_univ _)
      exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
    · intro t t' h
      exact hdis _ (mem_univ _) _ (mem_univ _) ((tR j).injective.ne h)
  choose L hLW hLa hLe using hLL
  choose R hRW hRa hRe using hRR
  refine ⟨L,R,W,hSW,by simpa using hW,fun i t => ⟨hLW i t,hLa i t⟩,
    fun j t => ⟨hRW j t,hRa j t⟩,?_,?_,?_,?_⟩
  · intro i i' h
    rw [hLe,hLe]
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp he
    obtain ⟨t',_,ht'⟩ := mem_biUnion.mp he'
    exact Finset.disjoint_left.mp (hK (i,t) (i',t') (fun h' => h (congrArg Prod.fst h'))) ht ht'
  · intro j j' h
    rw [hRe,hRe]
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp he
    obtain ⟨t',_,ht'⟩ := mem_biUnion.mp he'
    exact Finset.disjoint_left.mp (hK _ _ (matchSides.symm.injective.ne
      (fun h' => h (congrArg Prod.fst h')))) ht ht'
  · ext e
    simp only [hLe,hRe,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨i,t,he⟩
      let a := matchSides (i,t)
      refine ⟨a.1,a.2,?_⟩
      change e ∈ K (matchSides.symm a)
      simp only [a,Equiv.symm_apply_apply]
      exact he
    · rintro ⟨j,t,he⟩
      exact ⟨(matchSides.symm (j,t)).1,(matchSides.symm (j,t)).2,he⟩
  · exact ⟨p,fun b => hparts b (mem_univ b),
      fun a b h => hdis a (mem_univ a) b (mem_univ b) h,hLe,hRe⟩

end
end DLP.Round14

#print axioms DLP.Round14.switch_routed_sides
