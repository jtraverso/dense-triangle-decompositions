module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- Evaluation of an oriented triangle at an additive edge weight. The
identities below keep the same ordering of each edge in every occurrence. -/
def triangleCharge {V G : Type*} [Add G] (w : V → V → G) (u v z : V) : G :=
  w u v + w u z + w v z

theorem octahedral_charge_exchange {V G : Type*} [AddCommGroup G]
    (w : V → V → G) (u v z u' v' z' : V) :
    triangleCharge w u v z =
      triangleCharge w u v z' + triangleCharge w u v' z +
      triangleCharge w u' v z + triangleCharge w u' v' z' -
      triangleCharge w u v' z' - triangleCharge w u' v z' -
      triangleCharge w u' v' z := by
  unfold triangleCharge
  abel

theorem canonical_triangle_charge_exchange {V G : Type*} [AddCommGroup G]
    (w : V → V → G) (u v z c u' v' : V) :
    triangleCharge w u v z - triangleCharge w u v c =
      triangleCharge w u v' z + triangleCharge w u' v z +
      triangleCharge w u' v' c - triangleCharge w u v' c -
      triangleCharge w u' v c - triangleCharge w u' v' z := by
  unfold triangleCharge
  abel

/-- Subtract one edge's coefficient times its canonical virtual column
for each missing edge. -/
def removeCanonical {E : Type*} (missing : Finset E) (canonical : E → E → ℤ) :
    (E → ℤ) →ₗ[ℤ] (E → ℤ) where
  toFun f := f - ∑ e ∈ missing, f e • canonical e
  map_add' f g := by
    simp only [Pi.add_apply, add_smul, sum_add_distrib]
    abel
  map_smul' r f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_sub, Finset.smul_sum]
    congr 1
    apply sum_congr rfl
    intro e _
    exact mul_smul r (f e) (canonical e)

/-- Local replacement of columns gives an integer-span transfer. The
canonical virtual columns cancel for a vector supported on surviving edges. -/
theorem supported_span_transfer {E : Type*} (full surviving : Set (E → ℤ))
    (missing : Finset E) (canonical : E → E → ℤ)
    (hReplace : ∀ g ∈ full,
      g - ∑ e ∈ missing, g e • canonical e ∈ Submodule.span ℤ surviving)
    {f : E → ℤ} (hf : f ∈ Submodule.span ℤ full)
    (hZero : ∀ e ∈ missing, f e = 0) :
    f ∈ Submodule.span ℤ surviving := by
  let L := Submodule.span ℤ surviving
  let repair := removeCanonical missing canonical
  have hsub : Submodule.span ℤ full ≤ L.comap repair := by
    refine Submodule.span_le.mpr ?_
    intro g hg
    exact hReplace g hg
  have hmem : repair f ∈ L := hsub hf
  have hzero : ∑ e ∈ missing, f e • canonical e = 0 := by
    apply sum_eq_zero
    intro e he
    rw [hZero e he, zero_smul]
  change f - (∑ e ∈ missing, f e • canonical e) ∈ L at hmem
  rw [hzero, sub_zero] at hmem
  exact hmem

/-- A uniform column bound on the absolute transfer multiplicities preserves
diffuseness of a signed weight vector. The probabilistic choice of the
replacement columns supplies the second hypothesis. -/
theorem reserve_transfer_weight_bound {T S : Type*} (full : Finset T)
    (w : T → ℝ) (replacement : T → S → ℝ) {A B : ℝ}
    (hWeight : ∀ t ∈ full, |w t| ≤ A)
    (hColumn : ∀ s, ∑ t ∈ full, |replacement t s| ≤ B) (hA : 0 ≤ A) (s : S) :
    |∑ t ∈ full, w t * replacement t s| ≤ A * B := by
  calc
    _ ≤ ∑ t ∈ full, |w t * replacement t s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ full, A * |replacement t s| := by
      apply sum_le_sum
      intro t ht
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hWeight t ht) (abs_nonneg _)
    _ = A * ∑ t ∈ full, |replacement t s| := by rw [mul_sum]
    _ ≤ A * B := mul_le_mul_of_nonneg_left (hColumn s) hA

/-- Transfer full-template weights through the signed replacement columns. -/
def reserveCorrection {T S : Type*} (full : Finset T) (source : T → ℝ)
    (replacement : T → S → ℝ) (s : S) : ℝ :=
  ∑ t ∈ full, source t * replacement t s

/-- A load vector supported on surviving edges retains all its coordinates
under signed transport. The virtual contributions at missing edges cancel. -/
theorem reserveCorrection_load {T S E : Type*} (full : Finset T) (surviving : Finset S)
    (missing : Finset E) (source : T → ℝ) (replacement : T → S → ℝ)
    (fullInc : T → E → ℝ) (survivingInc : S → E → ℝ) (canonical : E → E → ℝ)
    (target : E → ℝ)
    (hReplace : ∀ t ∈ full, ∀ e,
      ∑ s ∈ surviving, replacement t s * survivingInc s e =
        fullInc t e - ∑ i ∈ missing, fullInc t i * canonical i e)
    (hSource : ∀ e, ∑ t ∈ full, source t * fullInc t e = target e)
    (hZero : ∀ i ∈ missing, target i = 0) (e : E) :
    ∑ s ∈ surviving, reserveCorrection full source replacement s * survivingInc s e =
      target e := by
  have hCancel : ∑ t ∈ full, source t * (∑ i ∈ missing, fullInc t i * canonical i e) = 0 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [← Finset.sum_mul, hSource, hZero i hi, zero_mul]
  calc
    _ = ∑ t ∈ full, source t * (∑ s ∈ surviving, replacement t s * survivingInc s e) := by
      simp_rw [reserveCorrection, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [sum_comm]
    _ = ∑ t ∈ full, source t * (fullInc t e - ∑ i ∈ missing, fullInc t i * canonical i e) :=
      sum_congr rfl (fun t ht => congrArg (source t * ·) (hReplace t ht e))
    _ = target e := by simp_rw [mul_sub, sum_sub_distrib, hSource, hCancel, sub_zero]

theorem reserveCorrection_spec {T S E : Type*} (full : Finset T) (surviving : Finset S)
    (missing : Finset E) (source : T → ℝ) (replacement : T → S → ℝ)
    (fullInc : T → E → ℝ) (survivingInc : S → E → ℝ) (canonical : E → E → ℝ)
    (target : E → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hReplace : ∀ t ∈ full, ∀ e,
      ∑ s ∈ surviving, replacement t s * survivingInc s e =
        fullInc t e - ∑ i ∈ missing, fullInc t i * canonical i e)
    (hSource : ∀ e, ∑ t ∈ full, source t * fullInc t e = target e)
    (hZero : ∀ i ∈ missing, target i = 0)
    (hWeight : ∀ t ∈ full, |source t| ≤ A)
    (hColumn : ∀ s, ∑ t ∈ full, |replacement t s| ≤ B) :
    (∀ e, ∑ s ∈ surviving, reserveCorrection full source replacement s * survivingInc s e =
      target e) ∧ (∀ s, |reserveCorrection full source replacement s| ≤ A * B) :=
  ⟨reserveCorrection_load full surviving missing source replacement fullInc survivingInc
      canonical target hReplace hSource hZero,
    reserve_transfer_weight_bound full source replacement hWeight hColumn hA⟩

/-- Averaging the local substitutions preserves their exact boundary
identity. The canonical column can vary with the draw, and is shared by
all input triangles after averaging. -/
theorem reserve_expected_replacement {Ω S E : Type*}
    (outcomes : Finset Ω) (surviving : Finset S) (missing : Finset E)
    (mass : Ω → ℝ) (column : Ω → S → ℝ) (canonical : Ω → E → E → ℝ)
    (survivingInc : S → E → ℝ) (fullInc : E → ℝ)
    (hMass : ∑ ω ∈ outcomes, mass ω = 1)
    (hBoundary : ∀ ω ∈ outcomes, ∀ e,
      ∑ s ∈ surviving, column ω s * survivingInc s e =
        fullInc e - ∑ i ∈ missing, fullInc i * canonical ω i e)
    (e : E) :
    ∑ s ∈ surviving, (∑ ω ∈ outcomes, mass ω * column ω s) * survivingInc s e =
      fullInc e - ∑ i ∈ missing, fullInc i * (∑ ω ∈ outcomes, mass ω * canonical ω i e) := by
  calc
    _ = ∑ ω ∈ outcomes, mass ω * (∑ s ∈ surviving, column ω s * survivingInc s e) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [sum_comm]
    _ = ∑ ω ∈ outcomes, mass ω * (fullInc e - ∑ i ∈ missing, fullInc i * canonical ω i e) :=
      sum_congr rfl (fun ω hω => congrArg (mass ω * ·) (hBoundary ω hω e))
    _ = _ := by
      simp_rw [mul_sub, sum_sub_distrib]
      rw [← Finset.sum_mul, hMass, one_mul]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro ω _
      ring

/-- The relative errors of the typed common-neighbor counts contribute
only their largest error to the load on an edge. -/
theorem reserve_weighted_load_error {T : Type*} (types : Finset T)
    (share relativeCount : T → ℝ) {δ : ℝ}
    (hTotal : ∑ t ∈ types, share t = 1)
    (hNonneg : ∀ t ∈ types, 0 ≤ share t)
    (hError : ∀ t ∈ types, |relativeCount t - 1| ≤ δ) :
    |(∑ t ∈ types, share t * relativeCount t) - 1| ≤ δ := by
  have hRewrite : (∑ t ∈ types, share t * relativeCount t) - 1 =
      ∑ t ∈ types, share t * (relativeCount t - 1) := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, hTotal]
  rw [hRewrite]
  calc
    _ ≤ ∑ t ∈ types, |share t * (relativeCount t - 1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ types, share t * δ := by
      apply sum_le_sum
      intro t ht
      rw [abs_mul, abs_of_nonneg (hNonneg t ht)]
      exact mul_le_mul_of_nonneg_left (hError t ht) (hNonneg t ht)
    _ = δ := by rw [← sum_mul, hTotal, one_mul]

#print axioms octahedral_charge_exchange
#print axioms canonical_triangle_charge_exchange
#print axioms supported_span_transfer
#print axioms reserve_transfer_weight_bound
#print axioms reserveCorrection_spec
#print axioms reserve_expected_replacement
#print axioms reserve_weighted_load_error

end

end DLP.PaperC
