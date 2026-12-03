import ThreeBlockTemplateLift
import ThreeBlockTemplatePhysical

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

universe u

variable {I : Type*} [Fintype I] {J : Type*}

local instance (priority := 2000) (p : Prop) : Decidable p := Classical.propDecidable p
local instance (priority := 2000) {X : I → Type u} : DecidableEq (Sigma X) :=
  fun a b => Classical.propDecidable (a = b)

private theorem templateSigmaIncidence {X : I → Type u} [∀ i, Fintype (X i)]
    (H : Host (Sigma X) J) (F : Set (Multiset J))
    (g : Finset (Sigma X) → ℝ) {a b : Sigma X} (hne : a ≠ b) :
    (∑ T ∈ (allowed H F).filter (fun T => s(a,b) ∈ triEdges T), g T) =
      ∑ c : Sigma X, if IsAllowed H F {a,b,c} then g {a,b,c} else 0 := by
  convert (template_physical_incidence H F g hne) using 1 <;>
    first
    | exact Subsingleton.elim _ _
    | apply Finset.filter_congr_decidable
    | congr 1 <;> apply Finset.filter_congr_decidable
    | congr

set_option maxHeartbeats 1000000 in
/-- The full-template lift in physical edge and face coordinates.
The permitted triples are determined by their cell types throughout the
full host, even when some edges will be deleted in a reserve. -/
theorem template_host_bounded_lift (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (X : I → Type u) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
      (H : Host (Sigma X) J) (F : Set (Multiset J)) (P : I → I → I → Bool)
      (f : Sym2 (Sigma X) → ℝ) (n ρ : ℝ),
      0 < n → 0 ≤ ρ →
      (∀ i, η * n ≤ (Fintype.card (X i) : ℝ) ∧ (Fintype.card (X i) : ℝ) ≤ n) →
      (∀ x y z, P y x z = P x y z) → (∀ x y z, P x z y = P x y z) →
      (∀ x y z (a : X x) (b : X y) (c : X z),
        IsAllowed H F {⟨x,a⟩,⟨y,b⟩,⟨z,c⟩} ↔ P x y z) →
      (∀ e, |f e| ≤ ρ) →
      (∃ g : Finset (Sigma X) → ℝ, ∀ e,
        (∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), g T) = f e) →
      ∃ w : Finset (Sigma X) → ℝ,
        (∀ e, (∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T) = f e) ∧
        (∀ T, IsAllowed H F T → |w T| ≤ A * ρ / n) := by
  obtain ⟨A, hA, hLift⟩ := template_full_bounded_lift (I := I) η hη
  refine ⟨A, hA, ?_⟩
  intro X _ _ H F P f n ρ hn hρ hsize hP₁ hP₂ hP hf hsrc
  obtain ⟨g, hg⟩ := hsrc
  let Q (x y : I) (a : X x) (b : X y) := f s(⟨x,a⟩,⟨y,b⟩)
  let G (x y z : I) (a : X x) (b : X y) (c : X z) :=
    if P x y z then g {⟨x,a⟩,⟨y,b⟩,⟨z,c⟩} else 0
  have hG₁ (x y z : I) (a : X x) (b : X y) (c : X z) :
      G y x z b a c = G x y z a b c := by
    have he : ({⟨y,b⟩,⟨x,a⟩,⟨z,c⟩} : Finset (Sigma X)) = {⟨x,a⟩,⟨y,b⟩,⟨z,c⟩} := by
      ext v
      simp only [mem_insert, mem_singleton]
      tauto
    simp only [G, hP₁ x y z, he]
  have hG₂ (x y z : I) (a : X x) (b : X y) (c : X z) :
      G x z y a c b = G x y z a b c := by
    have he : ({⟨x,a⟩,⟨z,c⟩,⟨y,b⟩} : Finset (Sigma X)) = {⟨x,a⟩,⟨y,b⟩,⟨z,c⟩} := by
      ext v
      simp only [mem_insert, mem_singleton]
      tauto
    simp only [G, hP₂ x y z, he]
  have hG₀ (x y z : I) (h : ¬ P x y z) (a : X x) (b : X y) (c : X z) :
      G x y z a b c = 0 := by simp [G,h]
  have hdiag (a : Sigma X) : f s(a,a) = 0 := by
    rw [← hg]
    simp [triEdges]
  have hG (x y : I) (a : X x) (b : X y) :
      (∑ z, ∑ c, G x y z a b c) = Q x y a b := by
    by_cases hne : (⟨x,a⟩ : Sigma X) = ⟨y,b⟩
    · have hz (z : I) : ∑ c, G x y z a b c = 0 := by
        apply sum_eq_zero
        intro c _
        apply hG₀
        intro hp
        exact (distinct_of_card_three ((hP x y z a b c).2 hp).1).1 hne
      simp only [hz, sum_const_zero, Q, hne, hdiag]
    · have he := templateSigmaIncidence H F g hne
      have he' := he.symm.trans (hg s(⟨x,a⟩,⟨y,b⟩))
      rw [Fintype.sum_sigma] at he'
      simpa only [Q, G, hP] using he'
  obtain ⟨W, hW₁, hW₂, hW₀, hW, hbW⟩ := hLift X P Q n ρ hn hρ hsize hP₁ hP₂
    (fun _ _ _ _ => hf _) ⟨G, hG₁, hG₂, hG₀, hG⟩
  let W' (a b c : Sigma X) := W a.1 b.1 c.1 a.2 b.2 c.2
  have hs (a b c : Sigma X) : W' b a c = W' a b c := hW₁ _ _ _ _ _ _
  have hr (a b c : Sigma X) : W' b c a = W' a b c := hW₂ _ _ _ _ _ _
  let w := templatePhysicalFaceWeight W'
  have hw (a b c : Sigma X) (hc : IsAllowed H F {a,b,c}) : w {a,b,c} = W' a b c :=
    templatePhysicalFaceWeight_apply W' hs hr hc.1
  refine ⟨w, ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hne : a = b
      · subst b
        simp [triEdges, hdiag]
      · rw [templateSigmaIncidence H F w hne, Fintype.sum_sigma]
        change _ = Q a.1 b.1 a.2 b.2
        rw [← hW a.1 b.1 a.2 b.2]
        refine sum_congr rfl (fun z _ => sum_congr rfl (fun c _ => ?_))
        change (if IsAllowed H F {a,b,⟨z,c⟩} then w {a,b,⟨z,c⟩} else 0) = W' a b ⟨z,c⟩
        split_ifs with h
        · exact hw a b ⟨z,c⟩ h
        · exact (hW₀ a.1 b.1 z (fun hp => h ((hP a.1 b.1 z a.2 b.2 c).2 hp))
            a.2 b.2 c).symm
  · intro T hT
    obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hT.1
    rw [hw a b c hT]
    exact hbW _ _ _ _ _ _

#print axioms template_host_bounded_lift

end

end DLP.PaperC
