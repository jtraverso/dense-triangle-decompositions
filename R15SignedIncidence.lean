module

public import R15OrdinaryLattice

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

def coefficientL1 {I : Type*} [Fintype I] (z : I → ℤ) : ℤ :=
  ∑ i, |z i|

theorem coefficientL1_add_le {I : Type*} [Fintype I] (x y : I → ℤ) :
    coefficientL1 (x+y) ≤ coefficientL1 x+coefficientL1 y := by
  simpa only [coefficientL1,Pi.add_apply,sum_add_distrib] using
    (sum_le_sum (s := (univ : Finset I)) fun i _ => abs_add_le (x i) (y i))

theorem coefficientL1_sub_le {I : Type*} [Fintype I] (x y : I → ℤ) :
    coefficientL1 (x-y) ≤ coefficientL1 x+coefficientL1 y := by
  simpa only [sub_eq_add_neg,coefficientL1,Pi.neg_apply,abs_neg] using
    coefficientL1_add_le x (-y)

theorem coefficientL1_smul {I : Type*} [Fintype I] (c : ℤ) (x : I → ℤ) :
    coefficientL1 (c • x) = |c| * coefficientL1 x := by
  simp [coefficientL1,Pi.smul_apply,zsmul_eq_mul,abs_mul,mul_sum]

theorem coefficientL1_sum_le {I J : Type*} [Fintype I] (S : Finset J)
    (x : J → I → ℤ) :
    coefficientL1 (∑ j ∈ S, x j) ≤ ∑ j ∈ S, coefficientL1 (x j) := by
  induction S using Finset.induction_on with
  | empty => simp [coefficientL1]
  | @insert a S ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have h := coefficientL1_add_le (x a) (∑ j ∈ S, x j)
    linarith only [h,ih]

def signedTriangleIncidence : (Finset V → ℤ) →ₗ[ℤ] (Sym2 V → ℤ) where
  toFun z e := ∑ T, z T*TypedTriangle.ind (TypedTriangle.triEdges T) e
  map_add' x y := by
    funext e
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c x := by
    funext e
    change (∑ T, (c • x T)*TypedTriangle.ind (TypedTriangle.triEdges T) e) =
      c • ∑ T, x T*TypedTriangle.ind (TypedTriangle.triEdges T) e
    simp [mul_sum,mul_assoc]

def ordinaryCoefficientSubmodule (G : SimpleGraph V) : Submodule ℤ (Finset V → ℤ) where
  carrier := {z | ∀ T, ¬G.IsNClique 3 T → z T = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy T hT => by
    change _ + _ = (0 : ℤ)
    rw [hx T hT,hy T hT]
    simp
  smul_mem' := by
    intro c z hz T hT
    change c • z T = (0 : ℤ)
    rw [hz T hT,smul_zero]

def triangleUnit (T : Finset V) : Finset V → ℤ := fun S => if S = T then 1 else 0

def triangleListCoefficients (ts : List (Finset V)) : Finset V → ℤ :=
  (ts.map triangleUnit).sum

private theorem triangleUnit_incidence (T : Finset V) :
    signedTriangleIncidence (triangleUnit T) = TypedTriangle.ind (TypedTriangle.triEdges T) := by
  funext e
  change (∑ S, triangleUnit T S*TypedTriangle.ind (TypedTriangle.triEdges S) e) = _
  rw [sum_eq_single T]
  · simp [triangleUnit]
  · intro S _ h
    simp [triangleUnit,h]
  · simp

theorem triangleList_incidence (ts : List (Finset V)) :
    signedTriangleIncidence (triangleListCoefficients ts) =
      (ts.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum := by
  induction ts with
  | nil => simp [triangleListCoefficients]
  | cons T ts ih =>
    simp only [triangleListCoefficients,List.map_cons,List.sum_cons,map_add,triangleUnit_incidence]
    exact congrArg (_ + ·) ih

theorem triangleList_coefficient_bound (ts : List (Finset V)) :
    coefficientL1 (triangleListCoefficients ts) ≤ ts.length := by
  have hunit (T : Finset V) : coefficientL1 (triangleUnit T) = 1 := by
    unfold coefficientL1
    rw [sum_eq_single T]
    · simp [triangleUnit]
    · intro S _ h
      simp [triangleUnit,h]
    · simp
  induction ts with
  | nil => simp [triangleListCoefficients,coefficientL1]
  | cons T ts ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    change coefficientL1 (triangleUnit T+triangleListCoefficients ts) ≤ (ts.length : ℤ)+1
    have h := coefficientL1_add_le (triangleUnit T) (triangleListCoefficients ts)
    rw [hunit] at h
    omega

omit [Fintype V] in
theorem triangleList_mem_coefficients (G : SimpleGraph V) (ts : List (Finset V))
    (h : ∀ T ∈ ts, G.IsNClique 3 T) :
    triangleListCoefficients ts ∈ ordinaryCoefficientSubmodule G := by
  induction ts with
  | nil => exact (ordinaryCoefficientSubmodule G).zero_mem
  | cons T ts ih =>
    have hT : triangleUnit T ∈ ordinaryCoefficientSubmodule G := by
      intro S hS
      have hne : S ≠ T := by
        intro he
        subst S
        exact hS (h T (List.mem_cons_self ..))
      exact ite_eq_right hne
    exact (ordinaryCoefficientSubmodule G).add_mem hT
      (ih (fun S hS => h S (List.mem_cons_of_mem T hS)))

end
end DLP.Round15

#print axioms DLP.Round15.coefficientL1_add_le
#print axioms DLP.Round15.coefficientL1_sub_le
#print axioms DLP.Round15.coefficientL1_smul
#print axioms DLP.Round15.coefficientL1_sum_le
#print axioms DLP.Round15.triangleList_incidence
#print axioms DLP.Round15.triangleList_coefficient_bound
#print axioms DLP.Round15.triangleList_mem_coefficients
