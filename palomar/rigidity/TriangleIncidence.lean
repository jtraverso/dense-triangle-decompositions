module

public import DLP.Trades
public import RequestProject.TypedTriangle.Packing
public import S11BoundaryTarget

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle DLP.S11BoundaryTarget
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V]

/-- The edges present in a graph among the vertices of a triple. -/
def presentTripleEdges (G : SimpleGraph V) (T : Finset V) : Finset (Sym2 V) :=
  triEdges T ∩ G.edgeFinset

theorem mem_presentTripleEdges (G : SimpleGraph V) (T : Finset V) {e : Sym2 V} :
    e ∈ presentTripleEdges G T ↔ e ∈ triEdges T ∧ e ∈ G.edgeFinset :=
  mem_inter

theorem card_presentTripleEdges_of_clique (G : SimpleGraph V) {T : Finset V}
    (hT : G.IsNClique 3 T) : (presentTripleEdges G T).card = 3 := by
  have hs : triEdges T ⊆ G.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, huv⟩ := mem_triEdges.mp he
      exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hT.isClique hu hv huv))
  unfold presentTripleEdges
  rw [inter_eq_left.mpr hs, card_triEdges_three hT.card_eq]

/-- The third vertices of triples in a prescribed family rooted at one pair. -/
def tripleApexes (S : Finset (Finset V)) (u v : V) : Finset V :=
  univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset V) ∈ S)

private theorem tripleApexes_card (S : Finset (Finset V)) (hS : ∀ T ∈ S, T.card = 3)
    {u v : V} (huv : u ≠ v) :
    (tripleApexes S u v).card = (S.filter (fun T => u ∈ T ∧ v ∈ T)).card := by
  refine card_bij (fun w _ => ({u, v, w} : Finset V)) ?_ ?_ ?_
  · intro w hw
    have hw' := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨hw'.2.2, by simp⟩
  · intro a ha b _ hab
    obtain ⟨hau, hav, _⟩ := (mem_filter.mp ha).2
    have hm : a ∈ ({u, v, b} : Finset V) := hab ▸ (by simp : a ∈ ({u, v, a} : Finset V))
    simpa [hau, hav] using hm
  · intro T hT
    obtain ⟨hs, hu, hv⟩ := mem_filter.mp hT
    let P : Finset V := {u, v}
    have hP : P ⊆ T := by simp [P, insert_subset_iff, hu, hv]
    have hcard : (T \ P).card = 1 := by
      rw [card_sdiff_of_subset hP, hS T hs]
      simp [P, card_pair huv]
    obtain ⟨w, hw⟩ := card_eq_one.mp hcard
    have hw' : w ∈ T \ P := by rw [hw]; simp
    have hn : w ≠ u ∧ w ≠ v := by simpa [P] using (mem_sdiff.mp hw').2
    have hun := sdiff_union_of_subset hP
    rw [hw] at hun
    have heq : ({u, v, w} : Finset V) = T := by
      rw [← hun]
      ext z
      simp [P, or_comm]
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, hn.1, hn.2, heq.symm ▸ hs⟩, heq⟩

private theorem ordered_triple_edge_card [LinearOrder V] (G : SimpleGraph V) (T : Finset V) :
    (univ.filter (fun e : GraphEdge G => edgeLeft G e ∈ T ∧ edgeRight G e ∈ T)).card =
      (presentTripleEdges G T).card := by
  refine card_bij (fun e _ => s(edgeLeft G e, edgeRight G e)) ?_ ?_ ?_
  · intro e he
    obtain ⟨hu, hv⟩ := (mem_filter.mp he).2
    have ha := edge_adj G e
    exact (mem_presentTripleEdges G T).mpr
      ⟨mem_triEdges.mpr ⟨hu, hv, ha.ne⟩, mem_edgeFinset.mpr (G.mem_edgeSet.mpr ha)⟩
  · intro e _ f _ he
    rcases Sym2.eq_iff.mp he with hd | hs
    · exact Subtype.ext (Prod.ext hd.1 hd.2)
    · have hlt : edgeLeft G f < edgeRight G f := f.property.1
      rw [← hs.1, ← hs.2] at hlt
      exact False.elim (lt_asymm e.property.1 hlt)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨ht, he⟩ := (mem_presentTripleEdges G T).mp he
      obtain ⟨hu, hv, huv⟩ := mem_triEdges.mp ht
      have ha := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨⟨(u,v), h, ha⟩, mem_filter.mpr ⟨mem_univ _, hu, hv⟩, rfl⟩
      · exact ⟨⟨(v,u), h, ha.symm⟩, mem_filter.mpr ⟨mem_univ _, hv, hu⟩, Sym2.eq_swap⟩

/-- Count the incidences between triples and present edges either by the
triple or by the third vertex at a fixed, once-oriented edge. -/
theorem triangle_incidence_sum [LinearOrder V] (G : SimpleGraph V)
    (S : Finset (Finset V)) (hS : ∀ T ∈ S, T.card = 3) :
    (∑ T ∈ S, (presentTripleEdges G T).card) =
      ∑ u : V, ∑ v : V, if u < v ∧ G.Adj u v then (tripleApexes S u v).card else 0 := by
  calc
    _ = ∑ T ∈ S, ∑ e : GraphEdge G,
          if edgeLeft G e ∈ T ∧ edgeRight G e ∈ T then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro T _
      simp only [sum_boole, Nat.cast_id, ordered_triple_edge_card]
    _ = ∑ e : GraphEdge G, ∑ T ∈ S,
          if edgeLeft G e ∈ T ∧ edgeRight G e ∈ T then (1 : ℕ) else 0 := sum_comm
    _ = ∑ e : GraphEdge G, (tripleApexes S (edgeLeft G e) (edgeRight G e)).card := by
      apply sum_congr rfl
      intro e _
      simp only [sum_boole, Nat.cast_id, tripleApexes_card S hS (edge_adj G e).ne]
      apply congrArg Finset.card
      ext T
      simp only [mem_filter]
    _ = _ := by
      rw [graphEdge_sum G (fun u v => (tripleApexes S u v).card)]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases hlt : u < v <;> by_cases ha : G.Adj u v <;> simp [hlt, ha]

#print axioms triangle_incidence_sum

end
end DLP.PaperC
