import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace DLP.PaperC

open Finset
open scoped Classical

variable {I : Type*} (X : I → Type*) [∀ i, Fintype (X i)]

noncomputable def templateAnchorUnit (o : ∀ i, X i) (i : I) (a : X i) : ℤ :=
  if a = o i then 1 else 0

@[simp] theorem template_anchor_unit_sum (o : ∀ i, X i) (i : I) :
    ∑ a, templateAnchorUnit X o i a = 1 := by simp [templateAnchorUnit]

def templateIntegerBlockMass (F : ∀ x y, X x → X y → ℤ) (x y : I) : ℤ :=
  ∑ a : X x, ∑ b : X y, F x y a b

/-- Integral two-difference coordinates, with all changes to the
marginals concentrated at the anchors. -/
noncomputable def templateIntegerCentered (o : ∀ i, X i)
    (F : ∀ x y, X x → X y → ℤ) (x y : I) (a : X x) (b : X y) : ℤ :=
  F x y a b -
    (∑ v, F x y a v) * templateAnchorUnit X o y b -
    (∑ u, F x y u b) * templateAnchorUnit X o x a +
    templateIntegerBlockMass X F x y * templateAnchorUnit X o x a * templateAnchorUnit X o y b

theorem template_integer_centered_sum (o : ∀ i, X i)
    (F : ∀ x y, X x → X y → ℤ) (x y : I) (a : X x) :
    ∑ b, templateIntegerCentered X o F x y a b = 0 := by
  unfold templateIntegerCentered
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul]
  simp only [template_anchor_unit_sum,mul_one,sub_self,zero_sub,templateIntegerBlockMass]
  rw [sum_comm (f := fun b u => F x y u b)]
  ring

/-- Combine quotient counts, link records and the centered residual
using integral anchor units. The subtraction corrects the overlap of
the three link terms on an anchor face. -/
noncomputable def templateIntegerWeight (o : ∀ i, X i)
    (F : ∀ x y, X x → X y → ℤ) (q : I → I → I → ℤ)
    (l : ∀ x, I → I → X x → ℤ) (route : I → I → Option I)
    (x y z : I) (a : X x) (b : X y) (c : X z) : ℤ :=
  let A := templateAnchorUnit X o x a
  let B := templateAnchorUnit X o y b
  let C := templateAnchorUnit X o z c
  l x y z a * B * C + l y x z b * A * C + l z x y c * A * B -
    2 * q x y z * A * B * C +
    (if route x y = some z then templateIntegerCentered X o F x y a b * C else 0) +
    (if route x z = some y then templateIntegerCentered X o F x z a c * B else 0) +
    (if route y z = some x then templateIntegerCentered X o F y z b c * A else 0)

/-- The quotient and link equations lift over the integers when each
link record sums to its type count. That last condition is one of the
certificate equations. -/
theorem template_integer_weight_load [Fintype I] (o : ∀ i, X i)
    (F : ∀ x y, X x → X y → ℤ) (q : I → I → I → ℤ)
    (l : ∀ x, I → I → X x → ℤ) (route : I → I → Option I)
    (hSym : ∀ x y a b, F y x b a = F x y a b)
    (hq : ∀ x y, (∑ z, q x y z) = templateIntegerBlockMass X F x y)
    (hqRot : ∀ x y z, q z x y = q x y z)
    (hl : ∀ x y a, (∑ z, l x y z a) = ∑ b, F x y a b)
    (hTotal : ∀ x y z, (∑ a, l x y z a) = q x y z)
    (hRoute : ∀ x y, route x y = none → ∀ a b, F x y a b = 0)
    (x y : I) (a : X x) (b : X y) :
    (∑ z : I, ∑ c : X z, templateIntegerWeight X o F q l route x y z a b c) = F x y a b := by
  let A := templateAnchorUnit X o x a
  let B := templateAnchorUnit X o y b
  have hr₁ (z : I) :
      (∑ c : X z, if route x y = some z then
        templateIntegerCentered X o F x y a b * templateAnchorUnit X o z c else 0) =
        if route x y = some z then templateIntegerCentered X o F x y a b else 0 := by
    split_ifs <;> simp [← mul_sum]
  have hr₂ (z : I) :
      (∑ c : X z, if route x z = some y then templateIntegerCentered X o F x z a c * B else 0) = 0 := by
    split_ifs <;> simp [← sum_mul, template_integer_centered_sum]
  have hr₃ (z : I) :
      (∑ c : X z, if route y z = some x then templateIntegerCentered X o F y z b c * A else 0) = 0 := by
    split_ifs <;> simp [← sum_mul, template_integer_centered_sum]
  have hr : (∑ z : I, if route x y = some z then templateIntegerCentered X o F x y a b else 0) =
      templateIntegerCentered X o F x y a b := by
    cases he : route x y with
    | none =>
        have h0 : F x y = 0 := funext (fun u => funext (fun v => hRoute x y he u v))
        simp [he,templateIntegerCentered,templateIntegerBlockMass,h0]
    | some z => simp [he]
  change (∑ z : I, ∑ c : X z,
    (l x y z a * B * templateAnchorUnit X o z c +
      l y x z b * A * templateAnchorUnit X o z c + l z x y c * A * B -
      2 * q x y z * A * B * templateAnchorUnit X o z c +
      (if route x y = some z then templateIntegerCentered X o F x y a b *
        templateAnchorUnit X o z c else 0) +
      (if route x z = some y then templateIntegerCentered X o F x z a c * B else 0) +
      (if route y z = some x then templateIntegerCentered X o F y z b c * A else 0))) = _
  simp only [sum_add_distrib,sum_sub_distrib,hr₁,hr₂,hr₃,add_zero,hr,
    ← mul_sum,← sum_mul,template_anchor_unit_sum,mul_one,hTotal,hqRot,hl,hq]
  simp only [templateIntegerCentered,A,B,hSym x y]
  ring

#print axioms template_integer_centered_sum
#print axioms template_integer_weight_load

end DLP.PaperC
