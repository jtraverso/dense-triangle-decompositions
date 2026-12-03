import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Lattice
import Mathlib.Logic.Equiv.Basic

namespace DLP.PaperC

open Finset
open scoped Classical

/-- On a finite nonempty invariant set, a map has a nonempty invariant
subset on which it is bijective. We only need the permutation of that
subset, so no indexing of a cycle is necessary. -/
private theorem reserve_orbit_subset {R : Type*} (start : Finset R) (g : R → R)
    (hStart : start.Nonempty) (hClosed : start.image g ⊆ start) :
    ∃ S : Finset R, S.Nonempty ∧ S ⊆ start ∧ S.image g = S := by
  have hExists : ∃ n : ℕ, ∃ S : Finset R, S.Nonempty ∧ S ⊆ start ∧ S.image g ⊆ S ∧ S.card = n :=
    ⟨start.card,start,hStart,Subset.rfl,hClosed,rfl⟩
  obtain ⟨S,hS,hSub,hSClosed,hSize⟩ := Nat.find_spec hExists
  have hImgClosed : (S.image g).image g ⊆ S.image g := image_subset_image hSClosed
  have hImg : (S.image g).Nonempty := hS.image _
  have hMin : Nat.find hExists ≤ (S.image g).card :=
    Nat.find_min' hExists ⟨S.image g,hImg,hSClosed.trans hSub,hImgClosed,rfl⟩
  rw [← hSize] at hMin
  exact ⟨S,hS,hSub,eq_of_subset_of_card_le hSClosed hMin⟩

theorem reserve_positive_of_negative {A : Type*} [Fintype A] (d : A → ℤ)
    (hSum : ∑ a, d a = 0) (a : A) (ha : d a < 0) : ∃ b, 0 < d b := by
  by_contra! hn
  have hLt : (∑ b : A, d b) < ∑ _ : A, (0 : ℤ) :=
    sum_lt_sum (fun b _ => hn b) ⟨a,mem_univ _,ha⟩
  simp [hSum] at hLt

private theorem reserve_negative_of_positive {A : Type*} [Fintype A] (d : A → ℤ)
    (hSum : ∑ a, d a = 0) (a : A) (ha : 0 < d a) : ∃ b, d b < 0 := by
  have hZero : (∑ b : A, -d b) = 0 := by rw [sum_neg_distrib,hSum,neg_zero]
  obtain ⟨b,hb⟩ := reserve_positive_of_negative (fun b => -d b) hZero a (by simpa)
  exact ⟨b,by simpa using hb⟩

/-- A nonzero balanced discrepancy has an improving collection of
distinct rows. The surplus labels on these rows can be permuted to
supply the deficit labels, with at most one row per label. -/
theorem reserve_discrepancy_cycle {R L : Type*} [Fintype R] [Fintype L] (d : R → L → ℤ)
    (hRow : ∀ r, ∑ l, d r l = 0) (hColor : ∀ l, ∑ r, d r l = 0)
    (hActive : ∃ r l, d r l < 0) :
    ∃ (S : Finset R) (old new : R → L), S.Nonempty ∧ S.card ≤ Fintype.card L ∧
      (∀ r ∈ S, 0 < d r (old r) ∧ d r (new r) < 0) ∧
      ∀ l, (S.filter (fun r => old r = l)).card = (S.filter (fun r => new r = l)).card := by
  let active (r : R) := ∃ l, d r l < 0
  let start := (univ : Finset R).filter active
  obtain ⟨r₀,l₀,h₀⟩ := hActive
  let new (r : R) := if h : active r then h.choose else l₀
  have hNew (r : R) (hr : active r) : d r (new r) < 0 := by
    simpa only [new,dite_eq_left hr] using hr.choose_spec
  let pick (l : L) := if h : ∃ r, 0 < d r l then h.choose else r₀
  have hPick (l : L) (h : ∃ r, 0 < d r l) : 0 < d (pick l) l := by
    simpa only [pick,dite_eq_left h] using h.choose_spec
  let g (r : R) := pick (new r)
  have hGain (r : R) (hr : active r) : 0 < d (g r) (new r) :=
    hPick _ (reserve_positive_of_negative (fun s => d s (new r)) (hColor _) r (hNew r hr))
  have hgClosed : start.image g ⊆ start := by
    intro s hs
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_univ _,reserve_negative_of_positive (d (g r)) (hRow _) (new r)
      (hGain r (mem_filter.mp hr).2)⟩
  have hStart : start.Nonempty := ⟨r₀,mem_filter.mpr ⟨mem_univ _,l₀,h₀⟩⟩
  obtain ⟨S,hS,hSub,hImg⟩ := reserve_orbit_subset start g hStart hgClosed
  have hInj : Set.InjOn g (S : Set R) := card_image_iff.mp (congrArg Finset.card hImg)
  have hMap (r : R) (hr : r ∈ S) : g r ∈ S := hImg ▸ mem_image_of_mem g hr
  have hPreimage (r : R) (hr : r ∈ S) : ∃ s ∈ S, g s = r := by
    have hs : r ∈ S.image g := by rwa [hImg]
    exact mem_image.mp hs
  let f (r : ↥S) : ↥S := ⟨g r.val,hMap r.val r.property⟩
  have hF : Function.Bijective f := by
    constructor
    · intro r s h
      exact Subtype.ext (hInj r.property s.property (congrArg Subtype.val h))
    · intro s
      obtain ⟨r,hr,he⟩ := hPreimage s.val s.property
      exact ⟨⟨r,hr⟩,Subtype.ext he⟩
  let step := Equiv.ofBijective f hF
  let old (r : R) := if h : r ∈ S then new (step.symm ⟨r,h⟩).val else l₀
  have hNext (r : R) (hr : r ∈ S) : old (g r) = new r := by
    have he : step.symm ⟨g r,hMap r hr⟩ = ⟨r,hr⟩ := step.symm_apply_apply ⟨r,hr⟩
    simp only [old,dite_eq_left (hMap r hr),he]
  have hOld (r : R) (hr : r ∈ S) : 0 < d r (old r) := by
    obtain ⟨s,hs,rfl⟩ := hPreimage r hr
    rw [hNext s hs]
    exact hGain s (mem_filter.mp (hSub hs)).2
  have hNewInj : Set.InjOn new (S : Set R) := by
    intro r hr s hs h
    exact hInj hr hs (congrArg pick h)
  have hBound : S.card ≤ Fintype.card L := by
    rw [← card_image_of_injOn hNewInj]
    exact card_le_univ _
  refine ⟨S,old,new,hS,hBound,fun r hr => ⟨hOld r hr,hNew r (mem_filter.mp (hSub hr)).2⟩,?_⟩
  intro l
  symm
  refine card_bij (fun r _ => g r) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hMap r hr,(hNext r hr).trans he⟩
  · intro r hr s hs he
    exact hInj (mem_filter.mp hr).1 (mem_filter.mp hs).1 he
  · intro s hs
    obtain ⟨hs,he⟩ := mem_filter.mp hs
    obtain ⟨r,hr,rfl⟩ := hPreimage s hs
    exact ⟨r,mem_filter.mpr ⟨hr,(hNext r hr).symm.trans he⟩,rfl⟩

#print axioms reserve_discrepancy_cycle

end DLP.PaperC
