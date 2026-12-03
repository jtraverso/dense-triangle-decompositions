import ThreeBlockPlacementFirstColumn
import Mathlib.Data.Fintype.Lattice

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Complete a table whose second and third columns are fixed. In the
scale induction these last two columns specify the assigned edges of
the current pair. Only the third vertex of each triangle moves. -/
theorem placement_complete_fixed_pair {Row A B C : Type*} [Fintype Row] [Fintype A]
    (rows : Finset Row) (initial : Row → A) (b : Row → B) (c : Row → C)
    (AB : Finset (A × B)) (AC : Finset (A × C))
    (dA dB dC ΔAB ΔBA ΔAC ΔCA : ℕ)
    (hA : ∀ x, (rows.filter (fun r => initial r = x)).card ≤ dA)
    (hB : ∀ x, (rows.filter (fun r => b r = x)).card ≤ dB)
    (hC : ∀ x, (rows.filter (fun r => c r = x)).card ≤ dC)
    (hAB : ∀ y, (placementPartners AB Prod.fst Prod.snd y).card ≤ ΔBA)
    (hBA : ∀ x, (placementPartners AB Prod.snd Prod.fst x).card ≤ ΔAB)
    (hAC : ∀ z, (placementPartners AC Prod.fst Prod.snd z).card ≤ ΔCA)
    (hCA : ∀ x, (placementPartners AC Prod.snd Prod.fst x).card ≤ ΔAC)
    (hSize : dA + dA*(ΔBA+dB) + dB*(ΔAB+dA) + dA*(ΔCA+dC) + dC*(ΔAC+dA) < rows.card) :
    ∃ a : Row → A, (∀ x, (rows.filter (fun r => a r = x)).card =
      (rows.filter (fun r => initial r = x)).card) ∧
      (∀ r ∈ rows,
        ((a r,b r) ∉ AB ∧ ∀ s ∈ rows, s ≠ r → (a s,b s) ≠ (a r,b r)) ∧
        ((a r,c r) ∉ AC ∧ ∀ s ∈ rows, s ≠ r → (a s,c s) ≠ (a r,c r))) := by
  let feasible (a : Row → A) := ∀ x, (rows.filter (fun r => a r = x)).card =
    (rows.filter (fun r => initial r = x)).card
  let states : Finset (Row → A) := univ.filter feasible
  let score (a : Row → A) := (placementCleanPairs rows (fun r => (a r,b r)) AB).card +
    (placementCleanPairs rows (fun r => (a r,c r)) AC).card
  have hNonempty : states.Nonempty := ⟨initial,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  obtain ⟨a,ha,hMax⟩ := exists_max_image states score hNonempty
  have hSame : feasible a := (mem_filter.mp ha).2
  refine ⟨a,hSame,?_⟩
  intro r hr
  by_contra hBad
  have hLocal : ((a r,b r) ∈ AB ∨ ∃ s ∈ rows, s ≠ r ∧ (a s,b s) = (a r,b r)) ∨
      ((a r,c r) ∈ AC ∨ ∃ s ∈ rows, s ≠ r ∧ (a s,c s) = (a r,c r)) := by
    by_contra hNone
    apply hBad
    exact ⟨⟨fun h => hNone (Or.inl (Or.inl h)),
        fun s hs hsr h => hNone (Or.inl (Or.inr ⟨s,hs,hsr,h⟩))⟩,
      ⟨fun h => hNone (Or.inr (Or.inl h)),
        fun s hs hsr h => hNone (Or.inr (Or.inr ⟨s,hs,hsr,h⟩))⟩⟩
  have hAdegrees (x : A) : (rows.filter (fun r => a r = x)).card ≤ dA :=
    (hSame x).trans_le (hA x)
  obtain ⟨a',hPreserved,hLarger⟩ := placement_repair_first_column rows a b c r hr AB AC
    dA dB dC ΔAB ΔBA ΔAC ΔCA hAdegrees hB hC (hAB _) (hBA _) (hAC _) (hCA _) hSize hLocal
  have hMem : a' ∈ states := mem_filter.mpr ⟨mem_univ _,fun x => (hPreserved x).trans (hSame x)⟩
  exact (not_lt_of_ge (hMax a' hMem)) hLarger

#print axioms placement_complete_fixed_pair

end DLP.PaperC
