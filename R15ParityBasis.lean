module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

@[expose] public section

namespace DLP.Round15
open Finset

/-- Given the fundamental cycle vectors, cancel the non-tree coordinates
in characteristic two. The residual has zero incidence and is supported
on the tree, where the stated detection hypothesis makes it vanish. -/
theorem parity_expansion_of_fundamental_cycles {E M : Type*}
    [DecidableEq E] [AddCommGroup M] [Module (ZMod 2) M]
    (δ : (E → ZMod 2) →ₗ[ZMod 2] M) (N : Finset E) (cycles : E → E → ZMod 2)
    (hcycle : ∀ e ∈ N, δ (cycles e) = 0)
    (hcoord : ∀ e ∈ N, ∀ j ∈ N, cycles e j = if e = j then 1 else 0)
    (htree : ∀ z, δ z = 0 → (∀ e ∈ N, z e = 0) → z = 0)
    (f : E → ZMod 2) (hf : δ f = 0) :
    f = ∑ e ∈ N, f e • cycles e := by
  let g := ∑ e ∈ N, f e • cycles e
  have hg : δ g = 0 := by
    dsimp only [g]
    rw [map_sum]
    exact sum_eq_zero (fun e he => by rw [map_smul, hcycle e he, smul_zero])
  have hgcoord (e : E) (he : e ∈ N) : g e = f e := by
    simp only [g, sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = ∑ j ∈ N, if j = e then f j else 0 := by
        apply sum_congr rfl
        intro j hj
        rw [hcoord j hj e he]
        split <;> simp
      _ = f e := by simp [he]
  apply sub_eq_zero.mp
  apply htree
  · rw [map_sub,hf,hg,sub_zero]
  · intro e he
    change f e-g e=0
    rw [hgcoord e he, sub_self]

end DLP.Round15

#print axioms DLP.Round15.parity_expansion_of_fundamental_cycles
