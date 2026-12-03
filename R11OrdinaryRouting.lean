module

public import R15DenseFill

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A single four-edge route for R11 §4. Its three internal vertices avoid
the supplied set and its edges avoid the previously used graph. -/
theorem fresh_four_edge_path (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (used : SimpleGraph V) [DecidableRel used.Adj] (S : Finset V) (D : ℕ)
    (hused : ∀ u, (used.neighborFinset u).card ≤ D)
    (hspace : (S.card : ℝ)+2*D+4 < (1-4*d₁)*C.order)
    (u v : V) (huv : u ≠ v) :
    ∃ x y z, x ∉ S ∧ y ∉ S ∧ z ∉ S ∧ [u,x,y,z,v].Nodup ∧
      C.graph.Adj u x ∧ C.graph.Adj x y ∧ C.graph.Adj y z ∧ C.graph.Adj z v ∧
      ¬ used.Adj u x ∧ ¬ used.Adj x y ∧ ¬ used.Adj y z ∧ ¬ used.Adj z v := by
  classical
  let T := insert u (insert v S)
  have hT : (T.card : ℝ) ≤ (S.card : ℝ)+2 := by
    have h : T.card ≤ S.card+2 := by
      dsimp [T]
      have h₁ := card_insert_le u (insert v S)
      have h₂ := card_insert_le v S
      omega
    exact_mod_cast h
  obtain ⟨y,hy,_,_,_,_⟩ := Round15.fresh_cone_apex C hdegree T
    (by linarith [show 0 ≤ (D : ℝ) by positivity]) u u u u
  let U := insert y T
  have hU : (U.card : ℝ) ≤ (S.card : ℝ)+3 := by
    have h : (U.card : ℝ) ≤ (T.card : ℝ)+1 := by exact_mod_cast card_insert_le y T
    linarith
  have hexclude (P : Finset V) (hP : (P.card : ℝ) ≤ S.card+4) (a b : V) :
      ((P ∪ used.neighborFinset a ∪ used.neighborFinset b).card : ℝ) <
        (1-4*d₁)*C.order := by
    have h₁ : (((P ∪ used.neighborFinset a ∪ used.neighborFinset b).card : ℕ) : ℝ) ≤
        ((P ∪ used.neighborFinset a).card : ℝ)+(used.neighborFinset b).card := by
      exact_mod_cast card_union_le (P ∪ used.neighborFinset a) (used.neighborFinset b)
    have h₂ : (((P ∪ used.neighborFinset a).card : ℕ) : ℝ) ≤
        (P.card : ℝ)+(used.neighborFinset a).card := by
      exact_mod_cast card_union_le P (used.neighborFinset a)
    have ha : ((used.neighborFinset a).card : ℝ) ≤ D := by exact_mod_cast hused a
    have hb : ((used.neighborFinset b).card : ℝ) ≤ D := by exact_mod_cast hused b
    linarith
  obtain ⟨x,hx,hux,hyx,_,_⟩ := Round15.fresh_cone_apex C hdegree
    (U ∪ used.neighborFinset u ∪ used.neighborFinset y)
    (hexclude U (by linarith) u y) u y u y
  let W := insert x U
  have hW : (W.card : ℝ) ≤ (S.card : ℝ)+4 := by
    have h : (W.card : ℝ) ≤ (U.card : ℝ)+1 := by exact_mod_cast card_insert_le x U
    linarith
  obtain ⟨z,hz,hyz,hvz,_,_⟩ := Round15.fresh_cone_apex C hdegree
    (W ∪ used.neighborFinset y ∪ used.neighborFinset v)
    (hexclude W hW y v) y v y v
  simp only [W, U, T, mem_union, mem_insert, SimpleGraph.mem_neighborFinset,
    not_or] at hx hy hz
  obtain ⟨⟨⟨hxy,hxu,hxv,hxS⟩,hux'⟩,hyx'⟩ := hx
  obtain ⟨hyu,hyv,hyS⟩ := hy
  obtain ⟨⟨⟨hzx,hzy,hzu,hzv,hzS⟩,hyz'⟩,hvz'⟩ := hz
  refine ⟨x,y,z,hxS,hyS,hzS,?_,hux,hyx.symm,hyz,hvz.symm,hux',
    fun h => hyx' h.symm,hyz',fun h => hvz' h.symm⟩
  simp [huv, hxy, hxv, hyv, hzv,
    Ne.symm hxu, Ne.symm hyu, Ne.symm hzu, Ne.symm hzy, Ne.symm hzx]

end DLP.Round11

#print axioms DLP.Round11.fresh_four_edge_path
