import ThreeBlockTemplateIntegerRecords

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {I J : Type} [Fintype I]
local instance (priority := 2000) (p : Prop) : Decidable p := Classical.propDecidable p
local instance (priority := 2000) {X : I → Type} : DecidableEq (Sigma X) :=
  fun a b => Classical.propDecidable (a = b)

/-- The integer quotient totals and vertex link records of a reserve
give its physical demand in the full template. An unused pair type is
automatically empty: every coefficient of the edge demand is
nonnegative and its total is zero. -/
theorem reserve_physical_of_integer_records
    (X : I → Type) [∀ i, Fintype (X i)] (o : ∀ i, X i)
    (G H : Host (Sigma X) J) (F : Set (Multiset J)) (P : I → I → I → Prop)
    (q : I → I → I → ℤ) (l : ∀ x, I → I → X x → ℤ)
    (hP₁ : ∀ x y z, P y x z ↔ P x y z) (hP₂ : ∀ x y z, P x z y ↔ P x y z)
    (hAllowed : ∀ x y z (a : X x) (b : X y) (c : X z),
      IsAllowed G F {⟨x,a⟩,⟨y,b⟩,⟨z,c⟩} ↔ P x y z)
    (hq₁ : ∀ x y z, q y x z = q x y z) (hq₂ : ∀ x y z, q x z y = q x y z)
    (hlSym : ∀ x y z a, l x z y a = l x y z a)
    (hqSupport : ∀ x y z, ¬ P x y z → q x y z = 0)
    (hlSupport : ∀ x y z, ¬ P x y z → ∀ a, l x y z a = 0)
    (hq : ∀ x y, ∑ z, q x y z = ∑ a : X x, ∑ b : X y, ind (edges H) s(⟨x,a⟩,⟨y,b⟩))
    (hl : ∀ x y (a : X x), (∑ z, l x y z a) = ∑ b : X y, ind (edges H) s(⟨x,a⟩,⟨y,b⟩))
    (hTotal : ∀ x y z, (∑ a, l x y z a) = q x y z) :
    IsPhysical G F (edges H) := by
  unfold IsPhysical
  apply template_lattice_of_integer_records X o G F P (ind (edges H)) q l hP₁ hP₂ hAllowed
    hq₁ hq₂ hlSym hqSupport hlSupport hq hl hTotal ?_ ?_
  · intro x y hEmpty a b
    let Q (u : X x) (v : X y) := ind (edges H) s(⟨x,u⟩,⟨y,v⟩)
    have hnn (u : X x) (v : X y) : 0 ≤ Q u v := by
      simp only [Q,ind]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    have hz : ∑ u : X x, ∑ v : X y, Q u v = 0 := by
      change (∑ u : X x, ∑ v : X y, ind (edges H) s(⟨x,u⟩,⟨y,v⟩)) = 0
      rw [← hq]
      exact sum_eq_zero (fun z _ => hqSupport x y z (hEmpty z))
    have h₁ : Q a b ≤ ∑ v : X y, Q a v :=
      single_le_sum (fun v _ => hnn a v) (mem_univ b)
    have h₂ : (∑ v : X y, Q a v) ≤ ∑ u : X x, ∑ v : X y, Q u v :=
      single_le_sum (fun u _ => sum_nonneg (fun v _ => hnn u v)) (mem_univ a)
    change Q a b = 0
    refine le_antisymm ?_ (hnn a b)
    calc
      Q a b ≤ ∑ v : X y, Q a v := h₁
      _ ≤ ∑ u : X x, ∑ v : X y, Q u v := h₂
      _ = 0 := hz
  · intro a
    simp [ind,edges]

#print axioms reserve_physical_of_integer_records

end

end DLP.PaperC
