module

public import R15OrdinaryLattice

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- Halve an even supported vector in physical edge coordinates. -/
theorem fixed_supported_even_expansion (C : Complex V) :
    ∃ ends : ↥C.graph.edgeFinset → V × V,
      (∀ e, C.graph.Adj (ends e).1 (ends e).2) ∧
      ∀ f : Sym2 V → ℤ, (∀ j, j ∉ C.graph.edgeFinset → f j = 0) →
        (∀ j, (2 : ℤ) ∣ f j) → (3 : ℤ) ∣ (∑ j, f j) →
        let z (e : ↥C.graph.edgeFinset) := f e.val / 2
        (3 : ℤ) ∣ (∑ e, z e) ∧
        (2 : ℤ) • (∑ e, z e • Trades.edgeVector (ends e).1 (ends e).2) = f ∧
        (∑ j, |f j|) = 2*(∑ e, |z e|) := by
  let E := ↥C.graph.edgeFinset
  have horient (e : E) : ∃ p : V × V, s(p.1,p.2) = e.val ∧ C.graph.Adj p.1 p.2 := by
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v => exact ⟨(u,v),rfl,mem_edgeFinset.mp he⟩
  let ends (e : E) := Classical.choose (horient e)
  have heq (e : E) : s((ends e).1,(ends e).2) = e.val :=
    (Classical.choose_spec (horient e)).1
  have hadj (e : E) : C.graph.Adj (ends e).1 (ends e).2 :=
    (Classical.choose_spec (horient e)).2
  refine ⟨ends,hadj,?_⟩
  intro f hsupp heven hmass
  let z (e : E) := f e.val / 2
  have hz (e : E) : (2 : ℤ)*z e = f e.val := by
    dsimp only [z]
    have h := heven e.val
    omega
  have hmass' : (3 : ℤ) ∣ ∑ e : E, z e := by
    have hsub : (∑ j, f j) = ∑ e : E, f e.val := by
      rw [← Finset.sum_subtype C.graph.edgeFinset (fun _ => Iff.rfl)]
      exact (sum_subset (subset_univ _) (fun j _ hj => hsupp j hj)).symm
    have hscale : (∑ j, f j) = (2 : ℤ)*∑ e : E, z e := by
      rw [mul_sum,hsub]
      exact sum_congr rfl (fun e _ => (hz e).symm)
    rw [hscale] at hmass
    omega
  have hvec : (2 : ℤ) • (∑ e : E, z e • Trades.edgeVector (ends e).1 (ends e).2) = f := by
    funext j
    simp only [Pi.smul_apply,Finset.sum_apply,zsmul_eq_mul,Trades.edgeVector,heq]
    change (2 : ℤ)*(∑ e : E, z e*TypedTriangle.ind {e.val} j) = f j
    simp only [TypedTriangle.ind,mem_singleton]
    by_cases h : j ∈ C.graph.edgeFinset
    · let k : E := ⟨j,h⟩
      have hsum : (∑ e : E, z e*(if j = e.val then 1 else 0)) = z k := calc
        _ = ∑ e : E, if e = k then z e else 0 := by
          apply sum_congr rfl
          intro e _
          by_cases hj : j = e.val
          · have hk : e = k := Subtype.ext hj.symm
            simp [hj,hk]
          · have hk : e ≠ k := fun h => hj (congrArg Subtype.val h).symm
            simp [hj,hk]
        _ = _ := by
          rw [sum_eq_single k]
          · simp
          · intro e _ he
            simp [he]
          · simp
      rw [hsum]
      exact hz k
    · rw [hsupp j h]
      have hsum : (∑ e : E, z e*(if j = e.val then 1 else 0)) = 0 := by
        apply sum_eq_zero
        intro e _
        have hj : j ≠ e.val := fun q => h (q.symm ▸ e.property)
        simp [hj]
      rw [hsum,mul_zero]
  refine ⟨hmass',hvec,?_⟩
  calc
    _ = ∑ e : E, |f e.val| := by
      rw [← Finset.sum_subtype C.graph.edgeFinset (fun _ => Iff.rfl) (fun j => |f j|)]
      exact (sum_subset (subset_univ _) (fun j _ hj => by simp [hsupp j hj])).symm
    _ = ∑ e : E, 2*|z e| := by
      apply sum_congr rfl
      intro e _
      rw [← hz e,abs_mul,abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    _ = _ := by rw [mul_sum]

theorem supported_even_expansion (C : Complex V) (f : Sym2 V → ℤ)
    (hsupp : ∀ j, j ∉ C.graph.edgeFinset → f j = 0)
    (heven : ∀ j, (2 : ℤ) ∣ f j)
    (hmass : (3 : ℤ) ∣ ∑ j, f j) :
    ∃ (ends : ↥C.graph.edgeFinset → V × V) (z : ↥C.graph.edgeFinset → ℤ),
      (∀ e, C.graph.Adj (ends e).1 (ends e).2) ∧ (3 : ℤ) ∣ (∑ e, z e) ∧
      (2 : ℤ) • (∑ e, z e • Trades.edgeVector (ends e).1 (ends e).2) = f ∧
      (∑ j, |f j|) = 2*(∑ e, |z e|) := by
  obtain ⟨ends,hadj,h⟩ := fixed_supported_even_expansion C
  exact ⟨ends,(fun e => f e.val / 2),hadj,h f hsupp heven hmass⟩

/-- The even-lattice generator theorem on literal host vectors. The support
and total-mass hypotheses are measured on unordered physical edges. -/
theorem supported_even_lattice_mem (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 0 < (1-4*d₁)*C.order)
    (e₀ : ↥C.graph.edgeFinset) (f : Sym2 V → ℤ)
    (hsupp : ∀ j, j ∉ C.graph.edgeFinset → f j = 0)
    (heven : ∀ j, (2 : ℤ) ∣ f j)
    (hmass : (3 : ℤ) ∣ ∑ j, f j) :
    f ∈ Trades.faceLattice (C.graph.cliqueFinset 3) := by
  obtain ⟨ends,z,hadj,hmass',hvec,_⟩ := supported_even_expansion C f hsupp heven hmass
  rw [← hvec]
  exact even_lattice_mem C hdegree hspace ends hadj e₀ z hmass'

end
end DLP.Round15

#print axioms DLP.Round15.supported_even_expansion
#print axioms DLP.Round15.fixed_supported_even_expansion
#print axioms DLP.Round15.supported_even_lattice_mem
