module

public import R15TreeParity
public import R15ParityBasis
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Data.Finset.Sym
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section
namespace DLP.Round15
open Finset Classical

variable {V : Type*} [Fintype V]

/-- Mod-two vertex incidence on literal unordered edges. -/
def parityIncidence : (Sym2 V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun z v := ∑ e, if v ∈ e then z e else 0
  map_add' x y := by
    ext v
    change (∑ e, if v ∈ e then x e+y e else 0) =
      (∑ e, if v ∈ e then x e else 0) + ∑ e, if v ∈ e then y e else 0
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => by split <;> simp_all
  map_smul' a x := by
    ext v
    change (∑ e, if v ∈ e then a*x e else 0) = a * ∑ e, if v ∈ e then x e else 0
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by split <;> simp_all

/-- The parity-incidence kernel contains no nonzero vector supported on
the parent edges of the depth-two tree. -/
theorem parityIncidence_parent_kernel (root : V) (p : V → V)
    (hdepth : ∀ v ≠ root, p (p v) = root)
    (z : Sym2 V → ZMod 2) (hz : parityIncidence z = 0)
    (hsupp : ∀ e, z e ≠ 0 → ∃ v ≠ root, s(v,p v) = e) : z = 0 := by
  let edge : {v : V // v ≠ root} ↪ Sym2 V :=
    ⟨fun w => s(w.val,p w.val), depth_two_parent_edge_injective root p hdepth⟩
  let S : Finset {v : V // v ≠ root} := univ.filter fun v => z (edge v) ≠ 0
  have hS (e : Sym2 V) : e ∈ S.map edge ↔ z e ≠ 0 := by
    constructor
    · intro he
      obtain ⟨v,hv,rfl⟩ := mem_map.mp he
      exact (mem_filter.mp hv).2
    · intro he
      obtain ⟨v,hv,hve⟩ := hsupp e he
      refine mem_map.mpr ⟨⟨v,hv⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,hve⟩
      change z s(v,p v) ≠ 0
      rwa [hve]
  have hdeg (v : V) : Even (((S.map edge).filter (v ∈ ·)).card) := by
    have hv := congrFun hz v
    change (∑ e : Sym2 V, if v ∈ e then z e else 0) = 0 at hv
    have hc : (((S.map edge).filter (v ∈ ·)).card : ZMod 2) =
        ∑ e : Sym2 V, if v ∈ e then z e else 0 := by
      have hfilter : (S.map edge).filter (v ∈ ·) =
          univ.filter fun e => v ∈ e ∧ z e ≠ 0 := by
        ext e
        simp [hS, and_comm]
      rw [hfilter]
      calc
        _ = ∑ e ∈ univ.filter (fun e => v ∈ e ∧ z e ≠ 0), (1 : ZMod 2) := by simp
        _ = _ := by
          rw [sum_filter]
          apply sum_congr rfl
          intro e _
          by_cases he : z e = 0
          · simp [he]
          · have hone : z e = 1 := by
              have := ZMod.val_lt (z e)
              have ht : (z e).val = 0 ∨ (z e).val = 1 := by omega
              rcases ht with ht | ht
              · exact False.elim (he ((ZMod.val_eq_zero _).mp ht))
              · exact ZMod.val_injective 2 (ht.trans (show (1 : ZMod 2).val = 1 by decide).symm)
            simp [he,hone]
    have hzero := hc.trans hv
    exact Nat.even_iff.mpr (by simpa using congrArg ZMod.val hzero)
  have hEmpty : S = ∅ := depth_two_even_edges_empty root p hdepth S hdeg
  funext e
  by_contra he
  have hh := (hS e).mpr he
  simp [hEmpty] at hh

end DLP.Round15

#print axioms DLP.Round15.parityIncidence_parent_kernel
