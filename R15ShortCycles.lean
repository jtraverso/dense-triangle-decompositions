module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import R15TreeParity

@[expose] public section

namespace DLP.Round15
open SimpleGraph

/-- Closing a non-parent edge with a path of parent edges produces a simple
cycle of length at most five. The path comes from the two depth-two routes
to the common root, after deletion of repeated vertices. -/
theorem exists_short_parent_cycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (root : V) (p : V → V)
    (hp : ∀ w ≠ root, G.Adj w (p w) ∧ p (p w) = root)
    {u v : V} (huv : G.Adj u v)
    (hup : p u ≠ v) (hvp : p v ≠ u) :
    ∃ q : G.Walk v u, (Walk.cons huv q).IsCycle ∧
      3 ≤ (Walk.cons huv q).length ∧ (Walk.cons huv q).length ≤ 5 ∧
      ∀ a b, s(a,b) ∈ q.edges →
        (a ≠ root ∧ p a = b) ∨ (b ≠ root ∧ p b = a) := by
  let P : SimpleGraph V :=
    { Adj := fun a b => (a ≠ root ∧ p a = b) ∨ (b ≠ root ∧ p b = a)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => by
        have ha : a ≠ root ∧ p a = a := h.elim id id
        exact (hp a ha.1).1.ne ha.2.symm⟩ }
  have hPG : P ≤ G := by
    intro a b hab
    rcases hab with ⟨ha, hpa⟩ | ⟨hb, hpb⟩
    · exact hpa ▸ (hp a ha).1
    · exact hpb ▸ (hp b hb).1.symm
  have hroute (w : V) : ∃ q : P.Walk w root, q.length ≤ 2 := by
    by_cases hw : w = root
    · subst w
      exact ⟨.nil, by simp⟩
    have he : P.Adj w (p w) := Or.inl ⟨hw, rfl⟩
    by_cases hpr : p w = root
    · have er : P.Adj w root := hpr ▸ he
      exact ⟨.cons er .nil, by simp⟩
    have er : P.Adj (p w) root := Or.inl ⟨hpr, (hp w hw).2⟩
    exact ⟨.cons he (.cons er .nil), by simp⟩
  obtain ⟨pv, hvlen⟩ := hroute v
  obtain ⟨pu, hulen⟩ := hroute u
  let r := pv.append pu.reverse
  have hrlen : r.length ≤ 4 := by
    simp only [r, Walk.length_append, Walk.length_reverse]
    omega
  let q := r.bypass.mapLe hPG
  have hqedge (a b : V) (he : s(a,b) ∈ q.edges) : P.Adj a b := by
    rw [show q.edges = r.bypass.edges from Walk.edges_mapLe_eq_edges hPG r.bypass] at he
    exact r.bypass.adj_of_mem_edges he
  have hcycle : (Walk.cons huv q).IsCycle := (Walk.cons_isCycle_iff q huv).mpr
    ⟨r.bypass_isPath.mapLe hPG, fun he => (hqedge u v he).elim
      (fun h => hup h.2) (fun h => hvp h.2)⟩
  refine ⟨q, hcycle, hcycle.three_le_length, ?_, hqedge⟩
  simp only [q, Walk.length_cons, Walk.length_mapLe]
  have := r.length_bypass_le_length
  omega

end DLP.Round15

#print axioms DLP.Round15.exists_short_parent_cycle
