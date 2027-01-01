module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

@[expose] public section

namespace DLP.Round15
open Finset Module

/-- The inclusion into the even residue classes is additive. -/
def parityToModFour : ZMod 2 →+ ZMod 4 where
  toFun x := 2*(x.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

private theorem solve_modFour_of_dvd_six (a : ℤ) (h : a ∣ 6) (v : ZMod 2) :
    ∃ y : ZMod 4, a • y = parityToModFour v := by
  have ha : (a : ZMod 4) ≠ 0 := by
    intro hz
    have hd : (4 : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).mp hz
    exact (by decide : ¬(4 : ℤ) ∣ 6) (hd.trans h)
  have hs : ∀ z : ZMod 4, z ≠ 0 → ∀ b : ZMod 2,
      ∃ y : ZMod 4, z*y = parityToModFour b := by decide
  simpa only [zsmul_eq_mul] using hs (a : ZMod 4) ha v

/-- If six times every ambient vector belongs to the lattice, a parity
character on that lattice can be evaluated using ambient mod-four
potentials. The constructed map restricts to twice the parity. -/
theorem extend_parity_to_modFour {ι M : Type*} [Fintype ι] [AddCommGroup M]
    (B : Submodule ℤ M) (b : Basis ι ℤ M)
    (h6 : ∀ x : M, (6 : ℤ) • x ∈ B) (χ : B →ₗ[ℤ] ZMod 2) :
    ∃ p : M →ₗ[ℤ] ZMod 4, ∀ x : B, p x.val = parityToModFour (χ x) := by
  classical
  have : Module.Finite ℤ M := Module.Finite.of_basis b
  let scale : M →ₗ[ℤ] B := ((6 : ℤ) • LinearMap.id).codRestrict B h6
  have hinj : Function.Injective scale := by
    intro x y h
    have hxy : (6 : ℤ) • x = (6 : ℤ) • y := congrArg Subtype.val h
    apply b.ext_elem
    intro i
    have hh := congrArg (fun v : M => b.repr v i) hxy
    change b.repr ((6 : ℤ) • x) i = b.repr ((6 : ℤ) • y) i at hh
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul] at hh
    omega
  have h : finrank ℤ B = finrank ℤ M :=
    le_antisymm (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective hinj)
  let a := Submodule.smithNormalFormCoeffs b h
  let bM := Submodule.smithNormalFormTopBasis b h
  let bB := Submodule.smithNormalFormBotBasis b h
  have hdiag (i : ι) : (bB i : M) = a i • bM i := Submodule.smithNormalFormBotBasis_def b h i
  have ha (i : ι) : a i ∣ (6 : ℤ) := by
    obtain ⟨c,hc⟩ := bB.mem_submodule_iff'.mp (h6 (bM i))
    simp_rw [hdiag,← mul_smul] at hc
    have hh := congrArg (fun x : M => bM.repr x i) hc
    change bM.repr ((6 : ℤ) • bM i) i =
      bM.repr (∑ j, (c j*a j) • bM j) i at hh
    have hrepr : bM.repr ((6 : ℤ) • bM i) i = 6 := by simp
    rw [hrepr,bM.repr_sum_self] at hh
    exact ⟨c i,hh.trans (mul_comm _ _)⟩
  choose p hp using fun i => solve_modFour_of_dvd_six (a i) (ha i) (χ (bB i))
  let P := bM.constr ℤ p
  have hP : P.comp B.subtype = parityToModFour.toIntLinearMap.comp χ := by
    apply bB.ext
    intro i
    change P (bB i : M) = parityToModFour (χ (bB i))
    rw [hdiag,map_smul,Module.Basis.constr_basis]
    exact hp i
  exact ⟨P,fun x => DFunLike.congr_fun hP x⟩

end DLP.Round15

#print axioms DLP.Round15.extend_parity_to_modFour
