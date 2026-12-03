module

public import R15PhysicalCycleFill
public import R15EvenPhysical

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

theorem clique_boundary_zero_of_nonedge {G : SimpleGraph V}
    {T : Finset V} (hT : G.IsNClique 3 T) {j : Sym2 V} (hj : j ∉ G.edgeFinset) :
    TypedTriangle.ind (TypedTriangle.triEdges T) j = 0 := by
  have h : j ∉ TypedTriangle.triEdges T := by
    intro hm
    induction j using Sym2.ind with
    | _ u v =>
      obtain ⟨hu,hv,hn⟩ := TypedTriangle.mem_triEdges.mp hm
      exact hj (mem_edgeFinset.mpr (hT.isClique hu hv hn))
  simp only [TypedTriangle.ind,ite_eq_right h]

theorem short_cycle_correction_zero_off_host (C : Complex V) {a : V}
    (q : C.graph.Walk a a) (e₀ : ↥C.graph.edgeFinset)
    (j : Sym2 V) (hj : j ∉ C.graph.edgeFinset) :
    TypedTriangle.ind q.edges.toFinset j +
      (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j = 0 := by
  have hqj : j ∉ q.edges.toFinset := by
    intro hm
    have hm' := List.mem_toFinset.mp hm
    induction j using Sym2.ind with
    | _ u v => exact hj (mem_edgeFinset.mpr (q.adj_of_mem_edges hm'))
  have he : j ∉ ({e₀.val} : Finset (Sym2 V)) := by
    intro hm
    exact hj (mem_singleton.mp hm ▸ e₀.property)
  simp only [TypedTriangle.ind,ite_eq_right hqj,ite_eq_right he,mul_zero,add_zero]

theorem cliqueList_zero_off_host {G : SimpleGraph V} (j : Sym2 V) (hj : j ∉ G.edgeFinset)
    (xs : List (Finset V)) (hxs : ∀ T ∈ xs, G.IsNClique 3 T) :
    (xs.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T) j)).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons T xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [clique_boundary_zero_of_nonedge (hxs T (List.mem_cons_self ..)) hj,
      ih (fun U hU => hxs U (List.mem_cons_of_mem T hU)),add_zero]

/-- The corrected fundamental-cycle vector has a signed ordinary triangle
representation in the integral incidence lattice. -/
theorem short_cycle_corrected_mem (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    {a : V} (q : C.graph.Walk a a) (hq : q.IsCycle) (hmax : q.length ≤ 5)
    (e₀ : ↥C.graph.edgeFinset) :
    (fun j => TypedTriangle.ind q.edges.toFinset j +
      (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j) ∈
        Trades.faceLattice (C.graph.cliqueFinset 3) := by
  obtain ⟨ts,_,hts,heven,hmass,_⟩ :=
    short_cycle_even_residual C hdegree hspace q hq hmax e₀.val
  let H := fun j => TypedTriangle.ind q.edges.toFinset j +
    (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j
  let P (xs : List (Finset V)) (j : Sym2 V) :=
    (xs.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T) j)).sum
  let L := Trades.faceLattice (C.graph.cliqueFinset 3)
  have hP (xs : List (Finset V)) (hxs : ∀ T ∈ xs, C.graph.IsNClique 3 T) : P xs ∈ L := by
    induction xs with
    | nil => exact L.zero_mem
    | cons T xs ih =>
      have hT : TypedTriangle.ind (TypedTriangle.triEdges T) ∈ L := by
        apply Submodule.subset_span
        exact ⟨T,mem_cliqueFinset_iff.mpr (hxs T (List.mem_cons_self ..)),rfl⟩
      exact L.add_mem hT (ih (fun U hU => hxs U (List.mem_cons_of_mem T hU)))
  have hres : (H-P ts) ∈ L := supported_even_lattice_mem C hdegree (by linarith) e₀
    (H-P ts) (fun j hj => by
      change H j-P ts j = 0
      have hH : H j = 0 := short_cycle_correction_zero_off_host C q e₀ j hj
      have hP : P ts j = 0 := cliqueList_zero_off_host j hj ts hts
      rw [hH,hP,sub_self]) heven hmass
  change H ∈ L
  have hadd := L.add_mem hres (hP ts hts)
  rwa [sub_add_cancel] at hadd

end
end DLP.Round15

#print axioms DLP.Round15.short_cycle_correction_zero_off_host
#print axioms DLP.Round15.cliqueList_zero_off_host
#print axioms DLP.Round15.short_cycle_corrected_mem
