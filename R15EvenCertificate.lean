module

public import R15SignedIncidence

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

private theorem signed_list_to_certificate (G : SimpleGraph V)
    (pos neg : List (Finset V))
    (hp : ∀ T ∈ pos, G.IsNClique 3 T) (hn : ∀ T ∈ neg, G.IsNClique 3 T) :
    ∃ q ∈ ordinaryCoefficientSubmodule G,
      coefficientL1 q ≤ (pos.length : ℤ)+neg.length ∧
      signedTriangleIncidence q =
        (pos.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum -
        (neg.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum := by
  let a := triangleListCoefficients pos
  let b := triangleListCoefficients neg
  refine ⟨a-b,(ordinaryCoefficientSubmodule G).sub_mem
    (triangleList_mem_coefficients G pos hp) (triangleList_mem_coefficients G neg hn),?_,?_⟩
  · have h := coefficientL1_sub_le a b
    linarith only [h,triangleList_coefficient_bound pos,triangleList_coefficient_bound neg]
  · rw [map_sub,triangleList_incidence,triangleList_incidence]

/-- Quantitative version of R15's even-lattice expansion. The lists are
first converted to signed coefficient vectors, so triangle cancellations
can only reduce the certificate cost. -/
theorem fixed_even_lattice_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 0 < (1-4*d₁)*C.order) {E : Type*} [Fintype E]
    (ends : E → V × V) (hends : ∀ e, C.graph.Adj (ends e).1 (ends e).2)
    (e₀ : E) :
    ∃ Q : (E → ℤ) → (Finset V → ℤ),
      (∀ z, (3 : ℤ) ∣ ∑ e, z e →
        Q z ∈ ordinaryCoefficientSubmodule C.graph ∧
        coefficientL1 (Q z) ≤ 30*coefficientL1 z ∧
        signedTriangleIncidence (Q z) =
          (2 : ℤ) • (∑ e, z e • Trades.edgeVector (ends e).1 (ends e).2)) ∧
      (∀ z w, (3 : ℤ) ∣ ∑ e, z e → (3 : ℤ) ∣ ∑ e, w e →
        Q (z+w) = Q z+Q w) := by
  let unit (e : E) := Trades.edgeVector (ends e).1 (ends e).2
  let S := ordinaryCoefficientSubmodule C.graph
  have hdiff (e : E) : ∃ q ∈ S, coefficientL1 q ≤ 24 ∧
      signedTriangleIncidence q = (2 : ℤ) • (unit e-unit e₀) := by
    obtain ⟨pos,neg,hsize,hp,hn,hinc⟩ :=
      doubled_edge_certificate C hdegree hspace (hends e) (hends e₀)
    obtain ⟨q,hq,hcost,heq⟩ := signed_list_to_certificate C.graph pos neg hp hn
    have hsize' : (pos.length : ℤ)+neg.length ≤ 24 := by
      have hh : pos.length+neg.length ≤ 24 := hsize.trans (by decide)
      exact_mod_cast hh
    exact ⟨q,hq,hcost.trans hsize',heq.trans hinc⟩
  obtain ⟨pos,neg,hsize,hp,hn,hinc⟩ := base_edge_certificate C hdegree hspace (hends e₀)
  obtain ⟨q₀,hq₀,hcost₀,heq₀⟩ := signed_list_to_certificate C.graph pos neg hp hn
  have hsize' : (pos.length : ℤ)+neg.length ≤ 18 := by
    have hh : pos.length+neg.length ≤ 18 := hsize.trans (by decide)
    exact_mod_cast hh
  have hb₀ : coefficientL1 q₀ ≤ 18 := hcost₀.trans hsize'
  let q (e : E) := Classical.choose (hdiff e)
  have hq (e : E) := Classical.choose_spec (hdiff e)
  let Q (z : E → ℤ) := (∑ e, z e • q e)+((∑ e, z e)/3) • q₀
  refine ⟨Q,?_,?_⟩
  swap
  · intro z w hz hw
    have hquot : ((∑ e, (z+w) e)/3 : ℤ) = (∑ e, z e)/3+(∑ e, w e)/3 := by
      simp only [Pi.add_apply,sum_add_distrib]
      omega
    dsimp only [Q]
    rw [hquot,add_smul]
    simp only [Pi.add_apply,add_smul,sum_add_distrib]
    abel
  intro z hmass
  let k : ℤ := (∑ e, z e)/3
  have hk : (∑ e, z e) = 3*k := by
    dsimp only [k]
    omega
  have hQ : Q z ∈ S := S.add_mem
    (S.sum_mem (fun e _ => S.smul_mem (z e) (hq e).1)) (S.smul_mem k hq₀)
  refine ⟨hQ,?_,?_⟩
  · have hcoef : (3 : ℤ)*|k| ≤ coefficientL1 z := by
      have h := abs_sum_le_sum_abs z (univ : Finset E)
      rw [hk,abs_mul,abs_of_nonneg (by decide : (0 : ℤ) ≤ 3)] at h
      exact h
    have hsum : coefficientL1 (∑ e, z e • q e) ≤ 24*coefficientL1 z := calc
      _ ≤ ∑ e, coefficientL1 (z e • q e) := coefficientL1_sum_le _ _
      _ ≤ ∑ e, |z e| * 24 := sum_le_sum (fun e _ => by
        rw [coefficientL1_smul]
        exact mul_le_mul_of_nonneg_left (hq e).2.1 (abs_nonneg _))
      _ = _ := by rw [coefficientL1,← sum_mul,mul_comm]
    have hbase : coefficientL1 (k • q₀) ≤ |k| * 18 := by
      rw [coefficientL1_smul]
      exact mul_le_mul_of_nonneg_left hb₀ (abs_nonneg _)
    have hadd := coefficientL1_add_le (∑ e, z e • q e) (k • q₀)
    change coefficientL1 ((∑ e, z e • q e)+k • q₀) ≤ _
    linarith only [hadd,hsum,hbase,hcoef]
  · have hsum : signedTriangleIncidence (∑ e, z e • q e) =
        ∑ e, z e • ((2 : ℤ) • (unit e-unit e₀)) := by
      rw [map_sum]
      exact sum_congr rfl (fun e _ => by rw [map_smul,(hq e).2.2])
    change signedTriangleIncidence ((∑ e, z e • q e)+k • q₀) = _
    rw [map_add,hsum,map_smul,heq₀,hinc]
    exact even_lattice_expansion unit e₀ z k hk

theorem even_lattice_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 0 < (1-4*d₁)*C.order) {E : Type*} [Fintype E]
    (ends : E → V × V) (hends : ∀ e, C.graph.Adj (ends e).1 (ends e).2)
    (e₀ : E) (z : E → ℤ) (hmass : (3 : ℤ) ∣ ∑ e, z e) :
    ∃ q ∈ ordinaryCoefficientSubmodule C.graph,
      coefficientL1 q ≤ 30*coefficientL1 z ∧
      signedTriangleIncidence q =
        (2 : ℤ) • (∑ e, z e • Trades.edgeVector (ends e).1 (ends e).2) := by
  obtain ⟨Q,hQ,_⟩ := fixed_even_lattice_certificate C hdegree hspace ends hends e₀
  exact ⟨Q z,hQ z hmass⟩

end
end DLP.Round15

#print axioms DLP.Round15.even_lattice_certificate
#print axioms DLP.Round15.fixed_even_lattice_certificate
