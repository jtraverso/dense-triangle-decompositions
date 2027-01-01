module

public import R14SwitchSubdivision
public import R14TransformerChain

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph

noncomputable section
open Classical

variable {V I : Type*} [Fintype V]

def subdivisionAux (p : V × V × V) : Finset V :=
  {p.1,p.2.1,p.2.2}

/-- Place matched-edge subdivisions once per index. Repeated physical
root edges are allowed. Auxiliary vertices of distinct indices are
disjoint and the ledger uses at most three vertices per index. -/
theorem switch_subdivision_family (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u) (S : Finset V)
    (s : Finset I) (u v : I → V)
    (hadj : ∀ i ∈ s, C.graph.Adj (u i) (v i))
    (hspace : (S.card : ℝ)+3*s.card+4 < (1-4*d₁)*C.order) :
    ∃ p : I → V × V × V, ∃ W : Finset V,
      S ⊆ W ∧ W.card ≤ S.card+3*s.card ∧
      (∀ i ∈ s, subdivisionAux (p i) ⊆ W ∧ Disjoint (subdivisionAux (p i)) S ∧
        [u i,v i,(p i).1,(p i).2.1,(p i).2.2].Nodup ∧
        C.graph.IsNClique 3 ({u i,v i,(p i).1} : Finset V) ∧
        C.graph.IsNClique 3 ({u i,(p i).1,(p i).2.1} : Finset V) ∧
        C.graph.IsNClique 3 ({v i,(p i).1,(p i).2.2} : Finset V)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (subdivisionAux (p i)) (subdivisionAux (p j))) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i => (u i,u i,u i),S,Subset.rfl,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    have hs : (S.card : ℝ)+3*s.card+4 < (1-4*d₁)*C.order := by
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hspace
      linarith
    obtain ⟨p,W,hSW,hW,hparts,hdis⟩ :=
      ih (fun j hj => hadj j (mem_insert_of_mem hj)) hs
    have hW' : (W.card : ℝ) ≤ S.card+3*s.card := by exact_mod_cast hW
    obtain ⟨a,b,c,ha,hb,hc,hn,hI,hII,hIII⟩ :=
      fresh_switch_subdivision C hd W (by linarith) (hadj i (mem_insert_self _ _))
    let U : Finset V := {a,b,c}
    have hU : Disjoint U W := by
      apply Finset.disjoint_left.mpr
      intro z hz
      simp only [U,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hcard : U.card ≤ 3 := by
      have h1 := card_insert_le a ({b,c} : Finset V)
      have h2 := card_insert_le b ({c} : Finset V)
      simp only [card_singleton] at h2
      change ({a,b,c} : Finset V).card ≤ 3
      omega
    let q := Function.update p i (a,b,c)
    refine ⟨q,W ∪ U,hSW.trans subset_union_left,?_,?_,?_⟩
    · rw [card_insert_of_notMem hi]
      exact (card_union_le W U).trans (by omega)
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp only [q,Function.update_self]
        exact ⟨subset_union_right,hU.mono_right hSW,hn,hI,hII,hIII⟩
      · rw [show q j = p j from Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _]
        obtain ⟨hsub,hrest⟩ := hparts j hj
        exact ⟨hsub.trans subset_union_left,hrest⟩
    · intro j hj l hl hne
      by_cases hji : j = i
      · subst j
        simp only [q,Function.update_self,Function.update_of_ne hne.symm]
        exact hU.mono_right (hparts l ((mem_insert.mp hl).resolve_left hne.symm)).1
      · have hj' := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l
          simp only [q,Function.update_self,Function.update_of_ne hji]
          exact hU.symm.mono_left (hparts j hj').1
        · rw [show q j = p j from Function.update_of_ne hji _ _,
            show q l = p l from Function.update_of_ne hli _ _]
          exact hdis j hj' l ((mem_insert.mp hl).resolve_left hli) hne

omit [Fintype V] in
/-- Literal boundary identities for the two subdivision modes.
The two triangles in the second mode are edge-disjoint. -/
theorem switch_subdivision_boundaries {u v a b c : V} (h : [u,v,a,b,c].Nodup) :
    let P : Finset (Sym2 V) := {s(u,a),s(v,a)}
    let Q : Finset (Sym2 V) := {s(u,b),s(a,b),s(a,c),s(v,c)}
    TypedTriangle.triEdges ({u,v,a} : Finset V) = {s(u,v)} ∪ P ∧
    TypedTriangle.triEdges ({u,a,b} : Finset V) ∪
      TypedTriangle.triEdges ({v,a,c} : Finset V) = P ∪ Q ∧
    Disjoint (TypedTriangle.triEdges ({u,a,b} : Finset V))
      (TypedTriangle.triEdges ({v,a,c} : Finset V)) := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at h
  obtain ⟨⟨huv,hua,hub,huc⟩,⟨hva,hvb,hvc⟩,⟨hab,hac⟩,hbc⟩ := h
  refine ⟨?_,?_,?_⟩
  · exact Trades.triEdges_triple huv hua hva
  · rw [Trades.triEdges_triple hua hub hab,Trades.triEdges_triple hva hvc hac]
    ext e
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  · apply triEdges_disjoint_of_overlap
    have hvb' : b ≠ v := fun h => hvb h.symm
    have hab' : b ≠ a := fun h => hab h.symm
    have himpl (x : V) (hx : x ∈ ({u,a,b} : Finset V)) (hy : x ∈ ({v,a,c} : Finset V)) :
        x = a := by
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl
      · simp [huv,hua,huc] at hy
      · rfl
      · simp [hvb',hab',hbc] at hy
    exact fun x hx y hy hx' hy' => (himpl x hx hx').trans (himpl y hy hy').symm

end
end DLP.Round14

#print axioms DLP.Round14.switch_subdivision_family
#print axioms DLP.Round14.switch_subdivision_boundaries
