module

public import F07BinaryLattice
public import R15ModFourCharacter

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph Module

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

def edgeExtension (G : SimpleGraph V) (x : ↥G.edgeFinset → ℤ) (e : Sym2 V) : ℤ :=
  if h : e ∈ G.edgeFinset then x ⟨e,h⟩ else 0

private theorem extension_support (G : SimpleGraph V) (x : ↥G.edgeFinset → ℤ) :
    ∀ e ∉ G.edgeSet, edgeExtension G x e = 0 := by
  intro e he
  exact dite_eq_right (fun h => he (mem_edgeFinset.mp h))

private theorem degree_extension_add (G : SimpleGraph V) (x y : ↥G.edgeFinset → ℤ) (v : V) :
    signedEdgeDegree (edgeExtension G (x+y)) v =
      signedEdgeDegree (edgeExtension G x) v+signedEdgeDegree (edgeExtension G y) v := by
  rw [signedEdgeDegree,signedEdgeDegree,signedEdgeDegree,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ G.edgeFinset <;> by_cases hv : v ∈ e <;> simp [edgeExtension,h,hv]

private theorem degree_extension_neg (G : SimpleGraph V) (x : ↥G.edgeFinset → ℤ) (v : V) :
    signedEdgeDegree (edgeExtension G (-x)) v = -signedEdgeDegree (edgeExtension G x) v := by
  rw [signedEdgeDegree,signedEdgeDegree,← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ G.edgeFinset <;> by_cases hv : v ∈ e <;> simp [edgeExtension,h,hv]

/-- The ordinary divisibility lattice in the coordinates of the
actual graph edges. -/
def arithmeticEdgeLattice (G : SimpleGraph V) : Submodule ℤ (↥G.edgeFinset → ℤ) :=
  AddSubgroup.toIntSubmodule {
  carrier := {x | OrdinaryArithmetic G (edgeExtension G x)}
  zero_mem' := by simp [OrdinaryArithmetic,signedEdgeDegree,edgeExtension]
  add_mem' {x y} hx hy := by
    change OrdinaryArithmetic G (edgeExtension G x) at hx
    change OrdinaryArithmetic G (edgeExtension G y) at hy
    refine ⟨extension_support G _,fun v => ?_,?_⟩
    · rw [degree_extension_add]
      exact (hx.2.1 v).add (hy.2.1 v)
    · have h : (∑ e, edgeExtension G (x+y) e) =
          (∑ e, edgeExtension G x e)+(∑ e, edgeExtension G y e) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun e _ => by by_cases he : e ∈ G.edgeFinset <;>
          simp [edgeExtension,he])
      rw [h]
      exact dvd_add hx.2.2 hy.2.2
  neg_mem' {x} hx := by
    change OrdinaryArithmetic G (edgeExtension G x) at hx
    refine ⟨extension_support G _,fun v => ?_,?_⟩
    · rw [degree_extension_neg]
      exact (hx.2.1 v).neg
    · have h : (∑ e, edgeExtension G (-x) e) = -(∑ e, edgeExtension G x e) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl (fun e _ => by by_cases he : e ∈ G.edgeFinset <;>
          simp [edgeExtension,he])
      rw [h]
      exact dvd_neg.mpr hx.2.2
  }

/-- Six times every vector on the graph edges satisfies ordinary
divisibility. -/
theorem six_smul_mem_arithmeticEdgeLattice (G : SimpleGraph V) (x : ↥G.edgeFinset → ℤ) :
    (6 : ℤ) • x ∈ arithmeticEdgeLattice G := by
  change OrdinaryArithmetic G (edgeExtension G ((6 : ℤ) • x))
  have h (e : Sym2 V) : edgeExtension G ((6 : ℤ) • x) e = 6*edgeExtension G x e := by
    by_cases he : e ∈ G.edgeFinset <;> simp [edgeExtension,he]
  refine ⟨extension_support G _,fun v => ?_,?_⟩
  · have hd : signedEdgeDegree (edgeExtension G ((6 : ℤ) • x)) v =
        6*signedEdgeDegree (edgeExtension G x) v := by
      unfold signedEdgeDegree
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases he : v ∈ e
      · simpa only [if_pos he] using h e
      · simp only [if_neg he,mul_zero]
    rw [hd]
    exact ⟨3*signedEdgeDegree (edgeExtension G x) v,by ring⟩
  · simp only [h,← mul_sum]
    exact ⟨2*(∑ e, edgeExtension G x e),by ring⟩

/-- Every parity character of ordinary divisibility on the graph
coordinates is represented by mod-four edge potentials. -/
theorem host_arithmetic_modFour_character (G : SimpleGraph V)
    (χ : arithmeticEdgeLattice G →ₗ[ℤ] ZMod 2) :
    ∃ p : (↥G.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4,
      ∀ x : arithmeticEdgeLattice G, p x.val = parityToModFour (χ x) :=
  extend_parity_to_modFour _ (Pi.basisFun ℤ _) (six_smul_mem_arithmeticEdgeLattice G) χ

end
end DLP.Round15

#print axioms DLP.Round15.six_smul_mem_arithmeticEdgeLattice
#print axioms DLP.Round15.host_arithmetic_modFour_character
