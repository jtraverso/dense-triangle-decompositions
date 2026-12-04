module

public import TriangleIncidence
public import PhysicalLeeGlobal

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle Structural SlackTransfer.LeeFamily
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V]

/-- The triples of zero Lee color sum with exactly one present edge. -/
def leeBadOneEdgeTriples (C : Complex V) (c : V → Fin 4) : Finset (Finset V) :=
  (univ.powersetCard 3).filter fun T =>
    (∑ w ∈ T, color (c w)) = 0 ∧ (presentTripleEdges C.graph T).card = 1

/-- The forbidden graph triangles whose Lee color sum is nonzero. -/
def leeExtraForbiddenTriangles (C : Complex V) (c : V → Fin 4) : Finset (Finset V) :=
  (C.graph.cliqueFinset 3).filter fun T => T ∉ C.faces ∧ (∑ w ∈ T, color (c w)) ≠ 0

private theorem leeExtraForbidden_isClique (C : Complex V) (c : V → Fin 4)
    {T : Finset V} (hT : T ∈ leeExtraForbiddenTriangles C c) : C.graph.IsNClique 3 T :=
  mem_cliqueFinset_iff.mp (mem_filter.mp hT).1

private theorem one_present_edge_other_sides_missing (G : SimpleGraph V) {u v w : V}
    (huv : G.Adj u v) (huw : u ≠ w) (hvw : v ≠ w)
    (hcard : (presentTripleEdges G ({u, v, w} : Finset V)).card = 1) :
    ¬G.Adj u w ∧ ¬G.Adj v w := by
  let E := presentTripleEdges G ({u, v, w} : Finset V)
  change E.card = 1 at hcard
  have hm (a b : V) (ha : a ∈ ({u, v, w} : Finset V))
      (hb : b ∈ ({u, v, w} : Finset V)) (h : G.Adj a b) : s(a,b) ∈ E :=
    (mem_presentTripleEdges G _).mpr
      ⟨mem_triEdges.mpr ⟨ha, hb, h.ne⟩, mem_edgeFinset.mpr (G.mem_edgeSet.mpr h)⟩
  obtain ⟨e, he⟩ := card_eq_one.mp hcard
  have hroot : s(u,v) = e := mem_singleton.mp (he ▸ hm u v (by simp) (by simp) huv)
  constructor
  · intro ha
    have he' : s(u,w) = s(u,v) :=
      (mem_singleton.mp (he ▸ hm u w (by simp) (by simp) ha)).trans hroot.symm
    rcases Sym2.eq_iff.mp he' with h | h
    · exact hvw h.2.symm
    · exact huv.ne h.1
  · intro ha
    have he' : s(v,w) = s(u,v) :=
      (mem_singleton.mp (he ▸ hm v w (by simp) (by simp) ha)).trans hroot.symm
    rcases Sym2.eq_iff.mp he' with h | h
    · exact huv.ne h.1.symm
    · exact huw h.2.symm

private theorem leeBadOneEdge_apex_subset (C : Complex V) (c : V → Fin 4)
    {u v : V} (huv : C.graph.Adj u v) :
    let K := univ.filter (fun w : V => c w = leeCompletion (c u) (c v))
    tripleApexes (leeBadOneEdgeTriples C c) u v ⊆ (K \ C.nbrs u) ∩ (K \ C.nbrs v) := by
  intro K w hw
  obtain ⟨hwu, hwv, ht⟩ := (mem_filter.mp hw).2
  obtain ⟨hs, hone⟩ := (mem_filter.mp ht).2
  have hsum : color (c u) + color (c v) + color (c w) = 0 := by
    simpa [sum_insert, huv.ne, hwu.symm, hwv.symm, add_assoc] using hs
  have hcolor := (color_sum_zero_iff_lee_completion (c u) (c v) (c w)).mp hsum
  have hK : w ∈ K := mem_filter.mpr ⟨mem_univ _, hcolor⟩
  obtain ⟨ha, hb⟩ := one_present_edge_other_sides_missing C.graph huv hwu.symm hwv.symm hone
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hK, fun h => ha (C.mem_nbrs.mp h)⟩,
    mem_sdiff.mpr ⟨hK, fun h => hb (C.mem_nbrs.mp h)⟩⟩

private theorem leeExtraForbidden_apex_subset (C : Complex V) (c : V → Fin 4) (u v : V) :
    let K := univ.filter (fun w : V => c w = leeCompletion (c u) (c v))
    tripleApexes (leeExtraForbiddenTriangles C c) u v ⊆ C.missing u v \ K := by
  intro K w hw
  obtain ⟨hwu, hwv, ht⟩ := (mem_filter.mp hw).2
  obtain ⟨hc, hforbidden, hs⟩ := mem_filter.mp ht
  obtain ⟨huv, huw, hvw⟩ := is3Clique_triple_iff.mp (mem_cliqueFinset_iff.mp hc)
  have hm : w ∈ C.missing u v := by
    apply mem_sdiff.mpr ⟨C.mem_common.mpr ⟨huw, hvw⟩, ?_⟩
    exact fun hw => hforbidden (C.mem_link.mp hw)
  refine mem_sdiff.mpr ⟨hm, ?_⟩
  intro hw
  have hcolor : c w = leeCompletion (c u) (c v) := (mem_filter.mp hw).2
  have hsum := (color_sum_zero_iff_lee_completion (c u) (c v) (c w)).mpr hcolor
  apply hs
  simpa [sum_insert, huv.ne, hwu.symm, hwv.symm, add_assoc] using hsum

private theorem lee_apex_counts_le_defect (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    {u v : V} (huv : C.graph.Adj u v) (M : ℕ) (hM : (C.missing u v).card ≤ M) :
    ((tripleApexes (leeBadOneEdgeTriples C c) u v).card : ℚ) +
      (tripleApexes (leeExtraForbiddenTriangles C c) u v).card ≤ leeEdgeDefect C c M u v := by
  let k := leeCompletion (c u) (c v)
  let K := univ.filter (fun w : V => c w = k)
  let A := K \ C.nbrs u
  let B := K \ C.nbrs v
  have hx : (tripleApexes (leeBadOneEdgeTriples C c) u v).card ≤ (A ∩ B).card :=
    card_le_card (leeBadOneEdge_apex_subset C c huv)
  have hy : (tripleApexes (leeExtraForbiddenTriangles C c) u v).card ≤
      (C.missing u v \ K).card := card_le_card (leeExtraForbidden_apex_subset C c u v)
  have hd := physical_lee_completion_defect C c hface u v M hM
  change A.card + B.card + M = K.card + (A ∩ B).card + (C.missing u v \ K).card +
    (M - (C.missing u v).card) at hd
  have hb : (tripleApexes (leeBadOneEdgeTriples C c) u v).card +
      (tripleApexes (leeExtraForbiddenTriangles C c) u v).card + K.card ≤
        A.card + B.card + M := by omega
  have hK : K.card = Fintype.card {w : V // c w = k} := by
    let e : {w : V // w ∈ K} ≃ {w : V // c w = k} :=
      Equiv.subtypeEquivRight (fun w => by simp [K])
    simpa using Fintype.card_congr e
  rw [hK] at hb
  have hQ : ((tripleApexes (leeBadOneEdgeTriples C c) u v).card : ℚ) +
      (tripleApexes (leeExtraForbiddenTriangles C c) u v).card +
      (Fintype.card {w : V // c w = k} : ℚ) ≤ (A.card : ℚ) + B.card + M := by
    exact_mod_cast hb
  change _ ≤ (A.card : ℚ) + B.card - ((Fintype.card {w : V // c w = k} : ℚ) - M)
  linarith only [hQ]

/-- Count both kinds of exceptional triples against the same global defect
budget. The forbidden graph triangles have three edge incidences each. -/
theorem physical_lee_triple_counts_le [LinearOrder V] (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M cmax : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card {v : V // c v = i})
    (hmax : ∀ i, Fintype.card {v : V // c v = i} ≤ cmax)
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) :
    ((leeBadOneEdgeTriples C c).card : ℚ) + 3 * (leeExtraForbiddenTriangles C c).card ≤
      3 * (cmax : ℚ) ^ 2 * (2 * (D : ℚ) + 4 * (M : ℚ) - (Fintype.card V : ℚ)) := by
  let X := leeBadOneEdgeTriples C c
  let Y := leeExtraForbiddenTriangles C c
  have hX (T : Finset V) (hT : T ∈ X) : T.card = 3 :=
    (mem_powersetCard.mp (mem_filter.mp hT).1).2
  have hY (T : Finset V) (hT : T ∈ Y) : C.graph.IsNClique 3 T :=
    leeExtraForbidden_isClique C c hT
  have hx : X.card = ∑ u : V, ∑ v : V,
      if u < v ∧ C.graph.Adj u v then (tripleApexes X u v).card else 0 := by
    rw [← triangle_incidence_sum C.graph X hX, card_eq_sum_ones]
    apply sum_congr rfl
    intro T hT
    exact (mem_filter.mp hT).2.2.symm
  have hy : 3 * Y.card = ∑ u : V, ∑ v : V,
      if u < v ∧ C.graph.Adj u v then (tripleApexes Y u v).card else 0 := by
    rw [← triangle_incidence_sum C.graph Y (fun T hT => (hY T hT).card_eq)]
    calc
      _ = ∑ _T ∈ Y, (3 : ℕ) := by simp [mul_comm]
      _ = _ := by
        apply sum_congr rfl
        intro T hT
        exact (card_presentTripleEdges_of_clique C.graph (hY T hT)).symm
  have hxQ := congrArg (fun q : ℕ => (q : ℚ)) hx
  have hyQ := congrArg (fun q : ℕ => (q : ℚ)) hy
  push_cast at hxQ hyQ
  have hinst : (fun a b : V => LinearOrder.toDecidableEq a b) =
      (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have hM' (u v : V) (huv : C.graph.Adj u v) :
      (@Complex.missing V _ (fun a b => Classical.propDecidable (a = b)) C u v).card ≤ M :=
    hinst ▸ hM u v huv
  have hb := physical_lee_defect_sum_le C c hface D M cmax hclass hmax hD hM
  apply le_trans ?_ hb
  change (X.card : ℚ) + 3 * (Y.card : ℚ) ≤ _
  rw [hxQ, hyQ, ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases he : u < v ∧ C.graph.Adj u v
  · simpa [he] using lee_apex_counts_le_defect C c hface he.2 M (hM' u v he.2)
  · simp [he]

#print axioms physical_lee_triple_counts_le

end
end DLP.PaperC
