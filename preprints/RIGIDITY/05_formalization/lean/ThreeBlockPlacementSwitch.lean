import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Pulling back a set of excluded vertices to the rows costs at most
the number of excluded values times the largest relevant fiber. -/
theorem placement_card_preimage_le {Row A : Type*}
    (rows : Finset Row) (entry : Row → A) (excluded : Finset A) (d : ℕ)
    (hOccurrence : ∀ a ∈ excluded, (rows.filter (fun r => entry r = a)).card ≤ d) :
    (rows.filter (fun r => entry r ∈ excluded)).card ≤ excluded.card * d := by
  let bad := rows.filter (fun r => entry r ∈ excluded)
  have hMap (r : Row) (hr : r ∈ bad) : entry r ∈ excluded := (mem_filter.mp hr).2
  have hPartition :
      (∑ a ∈ excluded, (bad.filter (fun r => entry r = a)).card) = bad.card := by
    simpa using sum_fiberwise_of_maps_to' hMap (fun _ => (1 : ℕ))
  rw [show rows.filter (fun r => entry r ∈ excluded) = bad from rfl, ← hPartition]
  calc
    _ ≤ ∑ _ ∈ excluded, d := sum_le_sum (fun a ha =>
      (card_le_card (by
        intro r hr
        obtain ⟨hr,he⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨(mem_filter.mp hr).1,he⟩)).trans (hOccurrence a ha))
    _ = _ := by simp [sum_const,nsmul_eq_mul]

noncomputable def placementPartners {Row A B : Type*} (rows : Finset Row)
    (a : Row → A) (b : Row → B) (q : B) : Finset A :=
  (rows.filter (fun r => b r = q)).image a

private theorem placement_partner_bound {Row X Y : Type*}
    (rows : Finset Row) (f : Row → X) (g : Row → Y) (q : Y) :
    (placementPartners rows f g q).card ≤ (rows.filter (fun r => g r = q)).card :=
  card_image_le

private theorem placement_pair_fiber_bound {Row X : Type*} (rows : Finset Row)
    (f : Row → X) (S T : Finset X) (d D t : ℕ)
    (hD : S.card ≤ D) (ht : T.card ≤ t)
    (hFiber : ∀ x, (rows.filter (fun r => f r = x)).card ≤ d) :
    (rows.filter (fun r => f r ∈ S ∪ T)).card ≤ d*(D+t) := by
  have hCard : (S ∪ T).card ≤ D+t := (card_union_le S T).trans (Nat.add_le_add hD ht)
  have h := placement_card_preimage_le rows f (S ∪ T) d (fun x _ => hFiber x)
  exact h.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right d hCard)

/-- Find the second row in a coordinate repair. Each proposed new pair
avoids both the old packing and every pair in the current table. The
four searches use the degree on their actual endpoint side. -/
theorem placement_find_switch {Row A B C : Type*} (rows : Finset Row)
    (a : Row → A) (b : Row → B) (c : Row → C) (r₀ : Row)
    (oldAB : B → Finset A) (oldBA : A → Finset B)
    (oldAC : C → Finset A) (oldCA : A → Finset C)
    (dA dB dC ΔAB ΔBA ΔAC ΔCA : ℕ)
    (hA : ∀ x, (rows.filter (fun r => a r = x)).card ≤ dA)
    (hB : ∀ x, (rows.filter (fun r => b r = x)).card ≤ dB)
    (hC : ∀ x, (rows.filter (fun r => c r = x)).card ≤ dC)
    (hAB : (oldAB (b r₀)).card ≤ ΔBA) (hBA : (oldBA (a r₀)).card ≤ ΔAB)
    (hAC : (oldAC (c r₀)).card ≤ ΔCA) (hCA : (oldCA (a r₀)).card ≤ ΔAC)
    (hSize : dA + dA*(ΔBA+dB) + dB*(ΔAB+dA) + dA*(ΔCA+dC) + dC*(ΔAC+dA) < rows.card) :
    ∃ r ∈ rows, a r ≠ a r₀ ∧
      a r ∉ oldAB (b r₀) ∪ placementPartners rows a b (b r₀) ∧
      b r ∉ oldBA (a r₀) ∪ placementPartners rows b a (a r₀) ∧
      a r ∉ oldAC (c r₀) ∪ placementPartners rows a c (c r₀) ∧
      c r ∉ oldCA (a r₀) ∪ placementPartners rows c a (a r₀) := by
  let e₀ := rows.filter (fun r => a r = a r₀)
  let ab := oldAB (b r₀) ∪ placementPartners rows a b (b r₀)
  let ba := oldBA (a r₀) ∪ placementPartners rows b a (a r₀)
  let ac := oldAC (c r₀) ∪ placementPartners rows a c (c r₀)
  let ca := oldCA (a r₀) ∪ placementPartners rows c a (a r₀)
  let e₁ := rows.filter (fun r => a r ∈ ab)
  let e₂ := rows.filter (fun r => b r ∈ ba)
  let e₃ := rows.filter (fun r => a r ∈ ac)
  let e₄ := rows.filter (fun r => c r ∈ ca)
  have h₀ : e₀.card ≤ dA := hA _
  have h₁ : e₁.card ≤ dA*(ΔBA+dB) := by
    convert placement_pair_fiber_bound rows a (oldAB (b r₀)) (placementPartners rows a b (b r₀))
      dA ΔBA dB hAB ((placement_partner_bound rows a b (b r₀)).trans (hB _)) hA using 1 <;>
      exact congrArg Finset.card (by ext r; simp only [e₁,ab,mem_filter])
  have h₂ : e₂.card ≤ dB*(ΔAB+dA) := by
    convert placement_pair_fiber_bound rows b (oldBA (a r₀)) (placementPartners rows b a (a r₀))
      dB ΔAB dA hBA ((placement_partner_bound rows b a (a r₀)).trans (hA _)) hB using 1 <;>
      exact congrArg Finset.card (by ext r; simp only [e₂,ba,mem_filter])
  have h₃ : e₃.card ≤ dA*(ΔCA+dC) := by
    convert placement_pair_fiber_bound rows a (oldAC (c r₀)) (placementPartners rows a c (c r₀))
      dA ΔCA dC hAC ((placement_partner_bound rows a c (c r₀)).trans (hC _)) hA using 1 <;>
      exact congrArg Finset.card (by ext r; simp only [e₃,ac,mem_filter])
  have h₄ : e₄.card ≤ dC*(ΔAC+dA) := by
    convert placement_pair_fiber_bound rows c (oldCA (a r₀)) (placementPartners rows c a (a r₀))
      dC ΔAC dA hCA ((placement_partner_bound rows c a (a r₀)).trans (hA _)) hC using 1 <;>
      exact congrArg Finset.card (by ext r; simp only [e₄,ca,mem_filter])
  let bad := e₀ ∪ e₁ ∪ e₂ ∪ e₃ ∪ e₄
  have hBad : bad.card < rows.card := by
    have h01 : (e₀ ∪ e₁).card ≤ e₀.card + e₁.card := card_union_le e₀ e₁
    have h012 : (e₀ ∪ e₁ ∪ e₂).card ≤ (e₀ ∪ e₁).card + e₂.card := card_union_le (e₀ ∪ e₁) e₂
    have h0123 : (e₀ ∪ e₁ ∪ e₂ ∪ e₃).card ≤ (e₀ ∪ e₁ ∪ e₂).card + e₃.card := card_union_le (e₀ ∪ e₁ ∪ e₂) e₃
    have h01234 : bad.card ≤ (e₀ ∪ e₁ ∪ e₂ ∪ e₃).card + e₄.card := card_union_le (e₀ ∪ e₁ ∪ e₂ ∪ e₃) e₄
    omega
  have hNotSub : ¬ rows ⊆ bad := fun h => (not_le_of_gt hBad) (card_le_card h)
  obtain ⟨r,hr,hgood⟩ := not_subset.mp hNotSub
  have hh : r ∉ e₀ ∧ r ∉ e₁ ∧ r ∉ e₂ ∧ r ∉ e₃ ∧ r ∉ e₄ := by
    simpa only [bad,mem_union,not_or, and_assoc] using hgood
  exact ⟨r,hr,fun h => hh.1 (mem_filter.mpr ⟨hr,h⟩),
    fun h => hh.2.1 (mem_filter.mpr ⟨hr,h⟩),
    fun h => hh.2.2.1 (mem_filter.mpr ⟨hr,h⟩),
    fun h => hh.2.2.2.1 (mem_filter.mpr ⟨hr,h⟩),
    fun h => hh.2.2.2.2 (mem_filter.mpr ⟨hr,h⟩)⟩

#print axioms placement_card_preimage_le
#print axioms placement_find_switch

end DLP.PaperC
