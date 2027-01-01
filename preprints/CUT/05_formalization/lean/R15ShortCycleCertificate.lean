module

public import R15CorrectedCycleLift
public import R15HostEvenCertificate

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

private theorem triangleList_incidence_apply (ts : List (Finset V)) (j : Sym2 V) :
    signedTriangleIncidence (triangleListCoefficients ts) j =
      (ts.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T) j)).sum := by
  rw [triangleList_incidence]
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]

/-- The corrected integral lift of a short cycle has a signed ordinary
certificate of cost at most 457. -/
theorem short_cycle_signed_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    {a : V} (q : C.graph.Walk a a) (hq : q.IsCycle) (hlen : q.length ≤ 5)
    (e₀ : ↥C.graph.edgeFinset) :
    ∃ z ∈ ordinaryCoefficientSubmodule C.graph,
      coefficientL1 z ≤ 457 ∧
      signedTriangleIncidence z = (fun j => TypedTriangle.ind q.edges.toFinset j +
        (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j) := by
  obtain ⟨ts,hsize,hts,heven,hmass,hnorm⟩ :=
    short_cycle_even_residual C hdegree hspace q hq hlen e₀.val
  let H := fun j => TypedTriangle.ind q.edges.toFinset j +
    (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j
  let P := fun j => (ts.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T) j)).sum
  let fill := triangleListCoefficients ts
  have hP : signedTriangleIncidence fill = P :=
    funext (triangleList_incidence_apply ts)
  have hsupp (j : Sym2 V) (hj : j ∉ C.graph.edgeFinset) : (H-P) j = 0 := by
    change H j-P j = 0
    have hh : H j = 0 := short_cycle_correction_zero_off_host C q e₀ j hj
    have hp : P j = 0 := cliqueList_zero_off_host j hj ts hts
    rw [hh,hp,sub_self]
  obtain ⟨z,hz,hcost,hinc⟩ :=
    supported_even_certificate C hdegree (by linarith) e₀ (H-P) hsupp heven hmass
  refine ⟨fill+z,(ordinaryCoefficientSubmodule C.graph).add_mem
    (triangleList_mem_coefficients C.graph ts hts) hz,?_,?_⟩
  · change coefficientL1 (H-P) ≤ 30 at hnorm
    have hfill : coefficientL1 fill ≤ (ts.length : ℤ) := triangleList_coefficient_bound ts
    have hadd := coefficientL1_add_le fill z
    have hsize' : (ts.length : ℤ) ≤ 7 := by exact_mod_cast hsize
    linarith only [hadd,hfill,hsize',hcost,hnorm]
  · change signedTriangleIncidence (fill+z) = H
    rw [map_add,hP,hinc]
    abel

end
end DLP.Round15

#print axioms DLP.Round15.short_cycle_signed_certificate
