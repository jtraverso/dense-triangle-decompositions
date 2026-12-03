import ThreeBlockTemplateInteger

namespace DLP.PaperC

open Finset
open scoped Classical

variable {I : Type*} (X : I → Type*) [∀ i, Fintype (X i)]

theorem template_integer_centered_swap (o : ∀ i, X i) (F : ∀ x y, X x → X y → ℤ)
    (hSym : ∀ x y a b, F y x b a = F x y a b)
    (x y : I) (a : X x) (b : X y) :
    templateIntegerCentered X o F y x b a = templateIntegerCentered X o F x y a b := by
  have hMass : templateIntegerBlockMass X F y x = templateIntegerBlockMass X F x y := by
    simp only [templateIntegerBlockMass, hSym x y]
    exact sum_comm
  simp only [templateIntegerCentered, hMass, hSym x y]
  ring

theorem template_integer_weight_orientation (o : ∀ i, X i)
    (F : ∀ x y, X x → X y → ℤ) (q : I → I → I → ℤ)
    (l : ∀ x, I → I → X x → ℤ) (route : I → I → Option I)
    (hSym : ∀ x y a b, F y x b a = F x y a b)
    (hq₁ : ∀ x y z, q y x z = q x y z) (hq₂ : ∀ x y z, q x z y = q x y z)
    (hl : ∀ x y z a, l x z y a = l x y z a)
    (hRoute : ∀ x y, route y x = route x y)
    (x y z : I) (a : X x) (b : X y) (c : X z) :
    templateIntegerWeight X o F q l route y x z b a c =
      templateIntegerWeight X o F q l route x y z a b c ∧
    templateIntegerWeight X o F q l route x z y a c b =
      templateIntegerWeight X o F q l route x y z a b c := by
  constructor
  · simp only [templateIntegerWeight,hq₁ x y z,hl z x y c,hRoute x y,
      template_integer_centered_swap X o F hSym x y a b]
    ring
  · simp only [templateIntegerWeight,hq₂ x y z,hl x y z a,hRoute y z,
      template_integer_centered_swap X o F hSym y z b c]
    ring

theorem template_integer_weight_support (o : ∀ i, X i)
    (F : ∀ x y, X x → X y → ℤ) (q : I → I → I → ℤ)
    (l : ∀ x, I → I → X x → ℤ) (route : I → I → Option I)
    (P : I → I → I → Prop)
    (hP₁ : ∀ x y z, P y x z ↔ P x y z) (hP₂ : ∀ x y z, P x z y ↔ P x y z)
    (hq : ∀ x y z, ¬ P x y z → q x y z = 0)
    (hl : ∀ x y z, ¬ P x y z → ∀ a, l x y z a = 0)
    (hRoute : ∀ x y z, route x y = some z → P x y z)
    {x y z : I} (h : ¬ P x y z) (a : X x) (b : X y) (c : X z) :
    templateIntegerWeight X o F q l route x y z a b c = 0 := by
  have h₂ : ¬ P y x z := fun hh => h ((hP₁ x y z).mp hh)
  have h₃ : ¬ P z x y := fun hh => h ((hP₂ x y z).mp ((hP₁ x z y).mp hh))
  have hr₁ : route x y ≠ some z := fun he => h (hRoute x y z he)
  have hr₂ : route x z ≠ some y := fun he => h ((hP₂ x y z).mp (hRoute x z y he))
  have hr₃ : route y z ≠ some x := fun he =>
    h ((hP₁ x y z).mp ((hP₂ y x z).mp (hRoute y z x he)))
  simp [templateIntegerWeight,hq x y z h,hl x y z h,hl y x z h₂,hl z x y h₃,hr₁,hr₂,hr₃]

#print axioms template_integer_weight_orientation
#print axioms template_integer_weight_support

end DLP.PaperC
