module

public import R14HostSlices

@[expose] public section

namespace DLP.Round15
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common-neighbour margin permits choosing a cone apex outside a
specified finite set. -/
theorem fresh_cone_apex (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u) (S : Finset V)
    (hspace : (S.card : ℝ) < (1-4*d₁)*C.order) (a b c d : V) :
    ∃ x ∉ S, C.graph.Adj a x ∧ C.graph.Adj b x ∧ C.graph.Adj c x ∧ C.graph.Adj d x := by
  let W := (C.nbrs a ∩ C.nbrs b) ∩ (C.nbrs c ∩ C.nbrs d)
  have hW : (1-4*d₁)*C.order ≤ W.card := Round14.common_four_card_lower C hdegree a b c d
  have hpos : (0 : ℝ) < (W \ S).card := by
    linarith [card_sdiff_lower W S]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (W \ S).card by exact_mod_cast hpos)
  obtain ⟨hw,hs⟩ := mem_sdiff.mp hx
  simp only [W, mem_inter, C.mem_nbrs] at hw
  exact ⟨x,hs,hw.1.1,hw.1.2,hw.2.1,hw.2.2⟩

/-- A four-cycle admits the ordinary four-cone filling with an apex outside
the prescribed set. The input set may contain every vertex of the cycle. -/
theorem four_cycle_ordinary_fill (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u) (S : Finset V)
    (hspace : (S.card : ℝ) < (1-4*d₁)*C.order) (a b c d : V)
    (hab : C.graph.Adj a b) (hbc : C.graph.Adj b c) (hcd : C.graph.Adj c d)
    (hda : C.graph.Adj d a) :
    ∃ x ∉ S, C.graph.IsNClique 3 {x,a,b} ∧ C.graph.IsNClique 3 {x,b,c} ∧
      C.graph.IsNClique 3 {x,c,d} ∧ C.graph.IsNClique 3 {x,d,a} := by
  obtain ⟨x,hx,hax,hbx,hcx,hdx⟩ := fresh_cone_apex C hdegree S hspace a b c d
  exact ⟨x,hx,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hax.symm,hbx.symm,hab⟩,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hbx.symm,hcx.symm,hbc⟩,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hcx.symm,hdx.symm,hcd⟩,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hdx.symm,hax.symm,hda⟩⟩

/-- The seven triangles used in the five-cycle parity filling can be chosen
as ordinary cliques with fresh cone vertices. -/
theorem five_cycle_ordinary_fill (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u) (S : Finset V)
    (hspace : (S.card : ℝ)+1 < (1-4*d₁)*C.order) (a b c d e : V)
    (hab : C.graph.Adj a b) (hbc : C.graph.Adj b c) (hcd : C.graph.Adj c d)
    (hde : C.graph.Adj d e) (hea : C.graph.Adj e a) :
    ∃ x y, x ∉ S ∧ y ∉ insert x S ∧
      C.graph.IsNClique 3 {x,a,b} ∧ C.graph.IsNClique 3 {x,b,c} ∧
      C.graph.IsNClique 3 {x,c,d} ∧ C.graph.IsNClique 3 {y,a,x} ∧
      C.graph.IsNClique 3 {y,x,d} ∧ C.graph.IsNClique 3 {y,d,e} ∧
      C.graph.IsNClique 3 {y,e,a} := by
  obtain ⟨x,hx,hax,hbx,hcx,hdx⟩ := fresh_cone_apex C hdegree S (by linarith) a b c d
  have hins : ((insert x S).card : ℝ) < (1-4*d₁)*C.order := by
    simpa [card_insert_of_notMem hx] using hspace
  obtain ⟨y,hy,hay,hxy,hdy,hey⟩ := fresh_cone_apex C hdegree (insert x S) hins a x d e
  exact ⟨x,y,hx,hy,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hax.symm,hbx.symm,hab⟩,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hbx.symm,hcx.symm,hbc⟩,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hcx.symm,hdx.symm,hcd⟩,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hay.symm,hxy.symm,hax⟩,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy.symm,hdy.symm,hdx.symm⟩,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hdy.symm,hey.symm,hde⟩,
    SimpleGraph.is3Clique_triple_iff.mpr ⟨hey.symm,hay.symm,hea⟩⟩

end DLP.Round15

#print axioms DLP.Round15.fresh_cone_apex
#print axioms DLP.Round15.four_cycle_ordinary_fill
#print axioms DLP.Round15.five_cycle_ordinary_fill
