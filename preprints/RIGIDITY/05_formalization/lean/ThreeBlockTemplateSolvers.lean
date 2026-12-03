import ThreeBlockTemplateMarginals
import ThreeBlockTemplateRightInverse

namespace DLP.PaperC

open Finset

noncomputable section

variable {I : Type*}

/-- An ordered array gives a symmetric quotient weight by summing the six
orders of each permitted triple. -/
def templateQuotientWeight (P : I → I → I → Bool)
    (a : I × I × I → ℝ) (x y z : I) : ℝ :=
  if P x y z then
    a (x,y,z) + a (x,z,y) + a (y,x,z) + a (y,z,x) + a (z,x,y) + a (z,y,x)
  else 0

/-- The analogous projection for the two orders of a link pair. -/
def templateLinkWeight (P : I → I → I → Bool)
    (x : I) (a : I × I → ℝ) (y z : I) : ℝ :=
  if P x y z then a (y,z) + a (z,y) else 0

variable [Fintype I]

/-- Quotient incidence on the ordered coordinates, with forbidden columns
removed and the two orientations of each pair read consistently. -/
def templateQuotientMap (P : I → I → I → Bool) :
    (I × I × I → ℝ) →ₗ[ℝ] (I × I → ℝ) where
  toFun a e := ∑ z, templateQuotientWeight P a e.1 e.2 z
  map_add' a b := by
    funext e
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    unfold templateQuotientWeight
    split_ifs
    · simp only [Pi.add_apply]
      ring
    · simp
  map_smul' c a := by
    funext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro z _
    unfold templateQuotientWeight
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp

/-- Unsigned link incidence, with one row for each possible neighbor of
the root type. -/
def templateLinkMap (P : I → I → I → Bool) (x : I) :
    (I × I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun a y := ∑ z, templateLinkWeight P x a y z
  map_add' a b := by
    funext y
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    unfold templateLinkWeight
    split_ifs
    · simp only [Pi.add_apply]
      ring
    · simp
  map_smul' c a := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro z _
    unfold templateLinkWeight
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · simp

variable (X : I → Type*) [∀ i, Fintype (X i)]

/-- Full-template incidence implies quotient and link image membership.
The witnesses are the type totals and the fixed-root marginals. -/
theorem template_marginals_mem_range
    (P : I → I → I → Bool)
    (G : ∀ x y z, X x → X y → X z → ℝ) (F : ∀ x y, X x → X y → ℝ)
    (h₁ : ∀ x y z u v w, G y x z v u w = G x y z u v w)
    (h₂ : ∀ x y z u v w, G x z y u w v = G x y z u v w)
    (hG : ∀ x y z, ¬ P x y z → ∀ u v w, G x y z u v w = 0)
    (hF : ∀ x y u v, (∑ z, ∑ w, G x y z u v w) = F x y u v) :
    ((fun e => templateBlockMass X F e.1 e.2) ∈ LinearMap.range (templateQuotientMap P)) ∧
    (∀ x (u : X x), (fun y => ∑ v, F x y u v) ∈ LinearMap.range (templateLinkMap P x)) := by
  let row (x y z : I) (u : X x) := ∑ v, ∑ w, G x y z u v w
  let total (x y z : I) := ∑ u, row x y z u
  have hr (x y z : I) (u : X x) : row x z y u = row x y z u := by
    simp only [row, h₂ x y z]
    exact sum_comm
  have hs (x y z : I) : total y x z = total x y z := by
    simp only [total, row, h₁ x y z]
    exact sum_comm
  have ht (x y z : I) : total x z y = total x y z :=
    sum_congr rfl (fun u _ => hr x y z u)
  constructor
  · let a : I × I × I → ℝ := fun t => total t.1 t.2.1 t.2.2 / 6
    refine ⟨a, ?_⟩
    funext e
    rcases e with ⟨x,y⟩
    change (∑ z, templateQuotientWeight P a x y z) = templateBlockMass X F x y
    rw [← template_quotient_marginal X G F hF x y]
    apply sum_congr rfl
    intro z _
    change templateQuotientWeight P a x y z = total x y z
    have h₃ := (ht y x z).trans (hs x y z)
    have h₄ := (hs x z y).trans (ht x y z)
    have h₅ := (hs y z x).trans h₃
    unfold templateQuotientWeight
    split_ifs with hp
    · simp only [a, hs x y z, ht x y z, h₃, h₄, h₅]
      ring
    · simp only [total, row, hG x y z hp, sum_const_zero]
  · intro x u
    let a : I × I → ℝ := fun t => row x t.1 t.2 u / 2
    refine ⟨a, ?_⟩
    funext y
    change (∑ z, templateLinkWeight P x a y z) = ∑ v, F x y u v
    rw [← template_link_marginal X G F hF x y u]
    apply sum_congr rfl
    intro z _
    change templateLinkWeight P x a y z = row x y z u
    unfold templateLinkWeight
    split_ifs with hp
    · simp only [a, hr x y z u]
      ring
    · simp only [row, hG x y z hp, sum_const_zero]

#print axioms template_marginals_mem_range

end

end DLP.PaperC
