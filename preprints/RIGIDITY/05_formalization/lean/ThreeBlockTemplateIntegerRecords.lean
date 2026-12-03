import ThreeBlockTemplateIntegerOrientation
import ThreeBlockTemplateIntegerPhysical

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {I J : Type} [Fintype I]
local instance (priority := 2000) (p : Prop) : Decidable p := Classical.propDecidable p
local instance (priority := 2000) {X : I → Type} : DecidableEq (Sigma X) :=
  fun a b => Classical.propDecidable (a = b)

set_option maxHeartbeats 1500000 in
/-- Quotient counts and link records satisfying the integer certificate
equations give a physical lattice witness on the full typed template.
A block without a completing type must have zero demand. -/
theorem template_lattice_of_integer_records
    (X : I → Type) [∀ i, Fintype (X i)] (o : ∀ i, X i)
    (G : Host (Sigma X) J) (F : Set (Multiset J)) (P : I → I → I → Prop)
    (d : Sym2 (Sigma X) → ℤ) (q : I → I → I → ℤ)
    (l : ∀ x, I → I → X x → ℤ)
    (hP₁ : ∀ x y z, P y x z ↔ P x y z) (hP₂ : ∀ x y z, P x z y ↔ P x y z)
    (hAllowed : ∀ x y z (a : X x) (b : X y) (c : X z),
      IsAllowed G F {⟨x,a⟩,⟨y,b⟩,⟨z,c⟩} ↔ P x y z)
    (hq₁ : ∀ x y z, q y x z = q x y z) (hq₂ : ∀ x y z, q x z y = q x y z)
    (hlSym : ∀ x y z a, l x z y a = l x y z a)
    (hqSupport : ∀ x y z, ¬ P x y z → q x y z = 0)
    (hlSupport : ∀ x y z, ¬ P x y z → ∀ a, l x y z a = 0)
    (hq : ∀ x y, ∑ z, q x y z = ∑ a : X x, ∑ b : X y, d s(⟨x,a⟩,⟨y,b⟩))
    (hl : ∀ x y (a : X x), (∑ z, l x y z a) = ∑ b : X y, d s(⟨x,a⟩,⟨y,b⟩))
    (hTotal : ∀ x y z, (∑ a, l x y z a) = q x y z)
    (hZero : ∀ x y, (∀ z, ¬ P x y z) → ∀ (a : X x) (b : X y), d s(⟨x,a⟩,⟨y,b⟩) = 0)
    (hDiag : ∀ a, d s(a,a) = 0) :
    d ∈ lattice G F := by
  let Q (x y : I) (a : X x) (b : X y) := d s(⟨x,a⟩,⟨y,b⟩)
  let chooseCell (p : I → Prop) : Option I := if h : ∃ z, p z then some h.choose else none
  let route (x y : I) := chooseCell (P x y)
  have hRouteSym (x y : I) : route y x = route x y :=
    congrArg chooseCell (funext (fun z => propext (hP₁ x y z)))
  have hRouteAllowed (x y z : I) (h : route x y = some z) : P x y z := by
    change chooseCell (P x y) = some z at h
    unfold chooseCell at h
    split_ifs at h with he
    obtain rfl := Option.some.inj h
    exact he.choose_spec
  have hRouteZero (x y : I) (h : route x y = none) (a : X x) (b : X y) :
      Q x y a b = 0 := by
    change chooseCell (P x y) = none at h
    unfold chooseCell at h
    split_ifs at h with he
    exact hZero x y (fun z hz => he ⟨z,hz⟩) a b
  have hSym (x y : I) (a : X x) (b : X y) : Q y x b a = Q x y a b :=
    congrArg d Sym2.eq_swap
  let g (a b c : Sigma X) :=
    templateIntegerWeight X o Q q l route a.1 b.1 c.1 a.2 b.2 c.2
  have hgSym (a b c : Sigma X) : g b a c = g a b c ∧ g a c b = g a b c :=
    template_integer_weight_orientation X o Q q l route hSym hq₁ hq₂ hlSym hRouteSym _ _ _ _ _ _
  apply template_integer_ordered_lattice G F g d (fun a b c => (hgSym a b c).1)
    (fun a b c => ((hgSym b a c).2).trans ((hgSym a b c).1)) ?_ ?_ hDiag
  · rintro ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩ h
    have hn : ¬ P x y z := fun hh => h ((hAllowed x y z a b c).mpr hh)
    exact template_integer_weight_support X o Q q l route P hP₁ hP₂ hqSupport hlSupport
      hRouteAllowed hn a b c
  · intro a b
    change (∑ c : Sigma X, g a b c) = _
    rw [Fintype.sum_sigma]
    exact template_integer_weight_load X o Q q l route hSym hq
      (fun x y z => (hq₁ x z y).trans (hq₂ x y z)) hl hTotal hRouteZero a.1 b.1 a.2 b.2

#print axioms template_lattice_of_integer_records

end

end DLP.PaperC
