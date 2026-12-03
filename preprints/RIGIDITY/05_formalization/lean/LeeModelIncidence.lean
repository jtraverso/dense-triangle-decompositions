import LeeEqualityAssembly
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace DLP.PaperC

open Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section

namespace LeeBlockLabels

variable {V : Type} [Fintype V] {t r : ℕ} (L : LeeBlockLabels V t)

theorem neighbourColour_card (h : L.Balanced r) (u : V) (i : Fin 4) :
    (univ.filter fun v => L.colour v = i ∧ L.graph.Adj u v).card = t*r-r := by
  have hm := card_filter_add_card_filter_not (s := univ.filter fun v => L.colour v = i) (L.graph.Adj u)
  simp only [filter_filter,L.closed_missing_colour_card h,L.colour_card h] at hm
  omega

private def orderedEdges (i j : Fin 4) : Finset (V × V) :=
  univ.filter fun uv => L.graph.Adj uv.1 uv.2 ∧ L.colour uv.1 = i ∧ L.colour uv.2 = j

private theorem orderedEdges_card (h : L.Balanced r) (i j : Fin 4) :
    (L.orderedEdges i j).card = r^2*t*(t-1) := by
  let C := univ.filter fun u => L.colour u = i
  have hmap (uv) (huv : uv ∈ L.orderedEdges i j) : uv.1 ∈ C := by
    simp only [orderedEdges,mem_filter,mem_univ,true_and] at huv
    exact mem_filter.mpr ⟨mem_univ _,huv.2.1⟩
  have hf (u : V) (hu : u ∈ C) :
      ((L.orderedEdges i j).filter fun uv => uv.1 = u).card =
        (univ.filter fun v => L.colour v = j ∧ L.graph.Adj u v).card := by
    have hi := (mem_filter.mp hu).2
    refine card_bij' (fun uv _ => uv.2) (fun v _ => (u,v)) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ hab
      simp only [orderedEdges,mem_filter,mem_univ,true_and] at hab ⊢
      rcases hab with ⟨⟨hab,_,hb⟩,rfl⟩
      exact ⟨hb,hab⟩
    · intro v hv
      simp only [orderedEdges,mem_filter,mem_univ,true_and] at hv ⊢
      exact ⟨⟨hv.2,hi,hv.1⟩,trivial⟩
    · rintro ⟨a,b⟩ hab
      exact Prod.ext (mem_filter.mp hab).2.symm rfl
    · intro v _
      rfl
  calc
    _ = ∑ u ∈ C, ((L.orderedEdges i j).filter fun uv => uv.1 = u).card :=
      card_eq_sum_card_fiberwise hmap
    _ = ∑ _u ∈ C, (t*r-r) := sum_congr rfl (fun u hu => (hf u hu).trans (L.neighbourColour_card h u j))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show C.card = t*r from L.colour_card h i,
        ← show (t-1)*r = t*r-r by rw [Nat.sub_mul,one_mul]]
      change (t*r)*((t-1)*r) = r^2*t*(t-1)
      ring

def colourEdges (i j : Fin 4) : Finset (Sym2 V) :=
  L.graph.edgeFinset.filter fun e => Sym2.map L.colour e = s(i,j)

theorem twice_colourEdges_card (h : L.Balanced r) (i j : Fin 4) :
    2*(L.colourEdges i j).card = (if i = j then 1 else 2) * (r^2*t*(t-1)) := by
  let D : Finset L.graph.Dart := univ.filter fun d => Sym2.map L.colour d.edge = s(i,j)
  have hd (d : L.graph.Dart) (hD : d ∈ D) : d.edge ∈ L.colourEdges i j :=
    mem_filter.mpr ⟨mem_edgeFinset.mpr d.edge_mem,(mem_filter.mp hD).2⟩
  have hcard : D.card = 2*(L.colourEdges i j).card := by
    rw [card_eq_sum_card_fiberwise hd]
    have hterm (e : Sym2 V) (he : e ∈ L.colourEdges i j) : (D.filter fun d => d.edge = e).card = 2 := by
      have hf : D.filter (fun d => d.edge = e) = univ.filter fun d : L.graph.Dart => d.edge = e := by
        ext d
        simp only [D,mem_filter,mem_univ,true_and]
        constructor
        · exact And.right
        · rintro rfl
          exact ⟨(mem_filter.mp he).2,rfl⟩
      rw [hf]
      exact L.graph.dart_edge_fiber_card _ (mem_edgeFinset.mp (mem_filter.mp he).1)
    rw [sum_congr rfl hterm]
    simp [mul_comm]
  have hD : D.card = (L.orderedEdges i j ∪ L.orderedEdges j i).card := by
    have hmem (uv : V × V) (ha : L.graph.Adj uv.1 uv.2) :
        uv ∈ L.orderedEdges i j ∪ L.orderedEdges j i ↔ Sym2.map L.colour s(uv.1,uv.2) = s(i,j) := by
      simp [orderedEdges,ha]
    have hadj (uv : V × V) (huv : uv ∈ L.orderedEdges i j ∪ L.orderedEdges j i) :
        L.graph.Adj uv.1 uv.2 := by
      rcases mem_union.mp huv with hu | hu <;> exact (mem_filter.mp hu).2.1
    refine card_bij' (fun d _ => (d.fst,d.snd)) (fun uv huv => ⟨uv,hadj uv huv⟩) ?_ ?_ ?_ ?_
    · intro d hd'
      exact (hmem (d.fst,d.snd) d.adj).mpr (mem_filter.mp hd').2
    · intro uv huv
      exact mem_filter.mpr ⟨mem_univ _,(hmem uv (hadj uv huv)).mp huv⟩
    · intro d _
      cases d
      rfl
    · intro uv _
      rfl
  rw [← hcard,hD]
  by_cases h' : i = j
  · subst j
    simp [L.orderedEdges_card h]
  · have hdis : Disjoint (L.orderedEdges i j) (L.orderedEdges j i) := by
      rw [Finset.disjoint_left]
      intro uv h1 h2
      exact h' ((mem_filter.mp h1).2.2.1.symm.trans (mem_filter.mp h2).2.2.1)
    rw [card_union_of_disjoint hdis,L.orderedEdges_card h,L.orderedEdges_card h,ite_eq_right h',two_mul]

end LeeBlockLabels

#print axioms LeeBlockLabels.twice_colourEdges_card

end
end DLP.PaperC
