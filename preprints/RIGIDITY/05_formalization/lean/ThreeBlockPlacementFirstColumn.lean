import ThreeBlockPlacementRepair
import Mathlib.Logic.Equiv.Basic

namespace DLP.PaperC

open Finset
open scoped Classical

private theorem placement_mem_partners {Row A B : Type*} (rows : Finset Row)
    (a : Row → A) (b : Row → B) (x : A) (y : B) :
    x ∈ placementPartners rows a b y ↔ (x,y) ∈ rows.image (fun r => (a r,b r)) := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := mem_image.mp h
    obtain ⟨hr,hy⟩ := mem_filter.mp hr
    exact mem_image.mpr ⟨r,hr,Prod.ext he hy⟩
  · intro h
    obtain ⟨r,hr,he⟩ := mem_image.mp h
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,congrArg Prod.snd he⟩,congrArg Prod.fst he⟩

private theorem placement_mem_partners_rev {Row A B : Type*} (rows : Finset Row)
    (a : Row → A) (b : Row → B) (x : A) (y : B) :
    y ∈ placementPartners rows b a x ↔ (x,y) ∈ rows.image (fun r => (a r,b r)) := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := mem_image.mp h
    obtain ⟨hr,hx⟩ := mem_filter.mp hr
    exact mem_image.mpr ⟨r,hr,Prod.ext hx he⟩
  · intro h
    obtain ⟨r,hr,he⟩ := mem_image.mp h
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩

private theorem placement_mem_used_left {A B : Type*} (used : Finset (A × B)) (x : A) (y : B) :
    x ∈ placementPartners used Prod.fst Prod.snd y ↔ (x,y) ∈ used := by
  rw [placement_mem_partners]
  simp [show (fun r : A × B => (r.1,r.2)) = id from funext (fun _ => rfl)]

private theorem placement_mem_used_right {A B : Type*} (used : Finset (A × B)) (x : A) (y : B) :
    y ∈ placementPartners used Prod.snd Prod.fst x ↔ (x,y) ∈ used := by
  rw [placement_mem_partners_rev]
  simp [show (fun r : A × B => (r.1,r.2)) = id from funext (fun _ => rfl)]

private theorem placement_swap_mem {Row : Type*} (rows : Finset Row) {r s w : Row}
    (hr : r ∈ rows) (hs : s ∈ rows) (hw : w ∈ rows) :
    Equiv.swap r s w ∈ rows := by
  by_cases hwr : w = r
  · subst w
    simpa
  by_cases hws : w = s
  · subst w
    simpa
  · rwa [Equiv.swap_apply_of_ne_of_ne hwr hws]

private theorem placement_projection_after_swap {Row A B : Type*}
    (rows : Finset Row) (a : Row → A) (b : Row → B) (used : Finset (A × B))
    {r s : Row} (hr : r ∈ rows) (hs : s ∈ rows) (hne : a s ≠ a r)
    (hLeft : a s ∉ placementPartners used Prod.fst Prod.snd (b r) ∪ placementPartners rows a b (b r))
    (hRight : b s ∉ placementPartners used Prod.snd Prod.fst (a r) ∪ placementPartners rows b a (a r)) :
    let f (w : Row) := (a w,b w)
    let g (w : Row) := (a (Equiv.swap r s w),b w)
    (placementCleanPairs rows f used).card ≤ (placementCleanPairs rows g used).card ∧
      ((f r ∈ used ∨ ∃ w ∈ rows, w ≠ r ∧ f w = f r) →
        (placementCleanPairs rows f used).card < (placementCleanPairs rows g used).card) := by
  let f (w : Row) := (a w,b w)
  let g (w : Row) := (a (Equiv.swap r s w),b w)
  have hrs : r ≠ s := fun h => hne (congrArg a h).symm
  have hnL := not_or.mp (fun h => hLeft (mem_union.mpr h))
  have hnR := not_or.mp (fun h => hRight (mem_union.mpr h))
  change (placementCleanPairs rows f used).card ≤ (placementCleanPairs rows g used).card ∧ _
  apply placement_pair_repair rows f g used hr hs hrs
  · intro w _ hwr hws
    simp [g,f,Equiv.swap_apply_of_ne_of_ne hwr hws]
  · simpa [g,f] using fun h => hnL.2 ((placement_mem_partners rows a b _ _).mpr h)
  · simpa [g,f] using fun h => hnR.2 ((placement_mem_partners_rev rows a b _ _).mpr h)
  · simpa [g] using fun h => hnL.1 ((placement_mem_used_left used _ _).mpr h)
  · simpa [g] using fun h => hnR.1 ((placement_mem_used_right used _ _).mpr h)
  · intro h
    exact hne (by simpa [g] using congrArg Prod.fst h)

/-- The row switch changes only the first column, preserves its
multiplicities, and increases the clean-pair potential if either
affected projection has a defect at the chosen row. -/
theorem placement_repair_first_column {Row A B C : Type*} (rows : Finset Row)
    (a : Row → A) (b : Row → B) (c : Row → C) (r₀ : Row) (hr₀ : r₀ ∈ rows)
    (AB : Finset (A × B)) (AC : Finset (A × C))
    (dA dB dC ΔAB ΔBA ΔAC ΔCA : ℕ)
    (hA : ∀ x, (rows.filter (fun r => a r = x)).card ≤ dA)
    (hB : ∀ x, (rows.filter (fun r => b r = x)).card ≤ dB)
    (hC : ∀ x, (rows.filter (fun r => c r = x)).card ≤ dC)
    (hAB : (placementPartners AB Prod.fst Prod.snd (b r₀)).card ≤ ΔBA)
    (hBA : (placementPartners AB Prod.snd Prod.fst (a r₀)).card ≤ ΔAB)
    (hAC : (placementPartners AC Prod.fst Prod.snd (c r₀)).card ≤ ΔCA)
    (hCA : (placementPartners AC Prod.snd Prod.fst (a r₀)).card ≤ ΔAC)
    (hSize : dA + dA*(ΔBA+dB) + dB*(ΔAB+dA) + dA*(ΔCA+dC) + dC*(ΔAC+dA) < rows.card)
    (hBad :
      ((a r₀,b r₀) ∈ AB ∨ ∃ w ∈ rows, w ≠ r₀ ∧ (a w,b w) = (a r₀,b r₀)) ∨
      ((a r₀,c r₀) ∈ AC ∨ ∃ w ∈ rows, w ≠ r₀ ∧ (a w,c w) = (a r₀,c r₀))) :
    ∃ a' : Row → A, (∀ x, (rows.filter (fun r => a' r = x)).card =
      (rows.filter (fun r => a r = x)).card) ∧
      (placementCleanPairs rows (fun r => (a r,b r)) AB).card +
        (placementCleanPairs rows (fun r => (a r,c r)) AC).card <
      (placementCleanPairs rows (fun r => (a' r,b r)) AB).card +
        (placementCleanPairs rows (fun r => (a' r,c r)) AC).card := by
  obtain ⟨s,hs,hne,hL,hR,hL',hR'⟩ := placement_find_switch rows a b c r₀
    (placementPartners AB Prod.fst Prod.snd) (placementPartners AB Prod.snd Prod.fst)
    (placementPartners AC Prod.fst Prod.snd) (placementPartners AC Prod.snd Prod.fst)
    dA dB dC ΔAB ΔBA ΔAC ΔCA hA hB hC hAB hBA hAC hCA hSize
  let a' (r : Row) := a (Equiv.swap r₀ s r)
  refine ⟨a',?_,?_⟩
  · intro x
    refine card_bij (fun r _ => Equiv.swap r₀ s r) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr,hx⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨placement_swap_mem rows hr₀ hs hr,hx⟩
    · intro r _ t _ h
      exact (Equiv.swap r₀ s).injective h
    · intro r hr
      obtain ⟨hr,hx⟩ := mem_filter.mp hr
      refine ⟨Equiv.swap r₀ s r,mem_filter.mpr ⟨placement_swap_mem rows hr₀ hs hr,?_⟩,
        Equiv.swap_apply_self _ _ _⟩
      simpa [a'] using hx
  · have hAB' := placement_projection_after_swap rows a b AB hr₀ hs hne hL hR
    have hAC' := placement_projection_after_swap rows a c AC hr₀ hs hne hL' hR'
    rcases hBad with h | h
    · exact Nat.add_lt_add_of_lt_of_le (hAB'.2 h) hAC'.1
    · exact Nat.add_lt_add_of_le_of_lt hAB'.1 (hAC'.2 h)

#print axioms placement_repair_first_column

end DLP.PaperC
