module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace DLP.R10
open Finset

/-- If a finite face functional vanishes on all load-preserving directions,
it is represented by a system of edge potentials. -/
theorem exists_edge_potential {E T : Type*} [Fintype E] [Fintype T]
    (A : Matrix E T ℝ) (g : T → ℝ)
    (h : ∀ d : T → ℝ, A.mulVec d = 0 → ∑ t, g t * d t = 0) :
    ∃ potential : E → ℝ, ∀ t, g t = ∑ e, A e t * potential e := by
  classical
  let d : Module.Dual ℝ (T → ℝ) :=
    { toFun := fun w => ∑ t, g t * w t
      map_add' := fun x y => by simp [mul_add, sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        apply sum_congr rfl
        intro t _
        ac_rfl }
  have hd : d ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator d).mpr
    intro w hw
    exact h w (LinearMap.mem_ker.mp hw)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hd
  obtain ⟨φ,hφ⟩ := LinearMap.mem_range.mp hd
  have hsum (w : E → ℝ) : (∑ e, w e • Pi.single e (1 : ℝ)) = w := by
    ext i
    simp [sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hcoord (w : E → ℝ) : φ w = ∑ e, w e * φ (Pi.single e 1) := by
    conv_lhs => rw [← hsum w]
    simp [map_sum, smul_eq_mul]
  refine ⟨fun e => φ (Pi.single e 1),?_⟩
  intro t
  have he := LinearMap.congr_fun hφ (Pi.single t (1 : ℝ))
  change φ (A.mulVec (Pi.single t 1)) = ∑ i, g i * (Pi.single t 1 : T → ℝ) i at he
  rw [Matrix.mulVec_single_one, hcoord] at he
  simpa [Matrix.col, Pi.single_apply, mul_ite] using he.symm

end DLP.R10

#print axioms DLP.R10.exists_edge_potential
