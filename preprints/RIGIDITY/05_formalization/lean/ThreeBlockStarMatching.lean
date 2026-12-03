import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Card

namespace DLP.PaperC

open Finset

/-- The dense-list step of the scale induction. A bipartite relation on two
lists of equal size has a perfect matching if every deletion degree is at
most half the list size. -/
theorem star_matching_of_forbidden_degree {X Y : Type*} [Fintype X] [Fintype Y]
    (allowed : X → Y → Prop) [DecidableRel allowed]
    (hcard : Fintype.card X = Fintype.card Y) (d : ℕ)
    (hd : 2*d ≤ Fintype.card X)
    (hX : ∀ x, (univ.filter (fun y => ¬ allowed x y)).card ≤ d)
    (hY : ∀ y, (univ.filter (fun x => ¬ allowed x y)).card ≤ d) :
    ∃ f : X ≃ Y, ∀ x, allowed x (f x) := by
  classical
  let N (x : X) : Finset Y := univ.filter (allowed x)
  have hdeg (x : X) : Fintype.card Y - d ≤ (N x).card := by
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset Y)) (allowed x)
    have hbound := hX x
    change (N x).card + (univ.filter (fun y => ¬ allowed x y)).card = univ.card at hsum
    rw [card_univ] at hsum
    omega
  have hall (S : Finset X) : S.card ≤ (S.biUnion N).card := by
    by_cases hsmall : S.card ≤ Fintype.card X - d
    · by_cases he : S.Nonempty
      · obtain ⟨x, hx⟩ := he
        have hsub : N x ⊆ S.biUnion N := fun _ hy => mem_biUnion.mpr ⟨x,hx,hy⟩
        rw [hcard] at hsmall
        exact hsmall.trans ((hdeg x).trans (card_le_card hsub))
      · simp [not_nonempty_iff_eq_empty.mp he]
    · have hfull : S.biUnion N = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra hy
        have hsub : S ⊆ univ.filter (fun x => ¬ allowed x y) := by
          intro x hx
          exact mem_filter.mpr ⟨mem_univ _, fun hxy =>
            hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩)⟩
        have hbound := (card_le_card hsub).trans (hY y)
        omega
      rw [hfull, card_univ, ← hcard]
      exact card_le_univ _
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have hfull : (univ : Finset X).image f = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injective _ hf, card_univ, hcard]
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ (univ : Finset X).image f := hfull ▸ mem_univ y
    obtain ⟨x, _, he⟩ := mem_image.mp hy
    exact ⟨x, he⟩
  exact ⟨Equiv.ofBijective f ⟨hf,hsurj⟩, fun x => (mem_filter.mp (hmem x)).2⟩

#print axioms star_matching_of_forbidden_degree

end DLP.PaperC
