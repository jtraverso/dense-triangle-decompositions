import ThreeBlockPlacementFixedPair
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

namespace DLP.PaperC

open Finset
open scoped Classical

private noncomputable def placementReverse {A B : Type*} (used : Finset (A × B)) :
    Finset (B × A) := used.image Prod.swap

private theorem placement_mem_reverse {A B : Type*} (used : Finset (A × B)) (x : A) (y : B) :
    (y,x) ∈ placementReverse used ↔ (x,y) ∈ used := by
  change (y,x) ∈ used.image Prod.swap ↔ _
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    have h : p = (x,y) := Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    rwa [← h]
  · intro h
    exact mem_image.mpr ⟨(x,y),h,rfl⟩

private theorem placement_left_reverse {A B : Type*} (used : Finset (A × B)) (x : A) :
    placementPartners (placementReverse used) Prod.fst Prod.snd x =
      placementPartners used Prod.snd Prod.fst x := by
  ext y
  simp only [placementPartners,mem_image,mem_filter]
  constructor
  · rintro ⟨⟨b,a⟩,⟨hp,ha⟩,hb⟩
    simp only [Prod.fst,Prod.snd] at ha hb
    subst a
    subst b
    exact ⟨(x,y),⟨(placement_mem_reverse used x y).mp hp,rfl⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨hp,ha⟩,hb⟩
    simp only [Prod.fst,Prod.snd] at ha hb
    subst a
    subst b
    exact ⟨(y,x),⟨(placement_mem_reverse used x y).mpr hp,rfl⟩,rfl⟩

private theorem placement_right_reverse {A B : Type*} (used : Finset (A × B)) (y : B) :
    placementPartners (placementReverse used) Prod.snd Prod.fst y =
      placementPartners used Prod.fst Prod.snd y := by
  ext x
  simp only [placementPartners,mem_image,mem_filter]
  constructor
  · rintro ⟨⟨b,a⟩,⟨hp,hb⟩,ha⟩
    simp only [Prod.fst,Prod.snd] at ha hb
    subst a
    subst b
    exact ⟨(x,y),⟨(placement_mem_reverse used x y).mp hp,rfl⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨hp,hb⟩,ha⟩
    simp only [Prod.fst,Prod.snd] at ha hb
    subst a
    subst b
    exact ⟨(y,x),⟨(placement_mem_reverse used x y).mpr hp,rfl⟩,rfl⟩

private theorem placement_clean_reverse {Row A B : Type*}
    (rows : Finset Row) (a : Row → A) (b : Row → B) (used : Finset (A × B)) :
    (placementCleanPairs rows (fun r => (b r,a r)) (placementReverse used)).card =
      (placementCleanPairs rows (fun r => (a r,b r)) used).card := by
  have hInj : Function.Injective (Prod.swap : A × B → B × A) := by
    intro x y h
    exact congrArg Prod.swap h
  have hSet : (placementCleanPairs rows (fun r => (a r,b r)) used).image Prod.swap =
      placementCleanPairs rows (fun r => (b r,a r)) (placementReverse used) := by
    ext p
    rcases p with ⟨y,x⟩
    change (y,x) ∈ placementReverse (placementCleanPairs rows (fun r => (a r,b r)) used) ↔ _
    rw [placement_mem_reverse]
    simp only [placementCleanPairs,mem_sdiff,placement_mem_reverse,mem_image]
    constructor
    · rintro ⟨⟨r,hr,he⟩,hu⟩
      exact ⟨⟨r,hr,congrArg Prod.swap he⟩,hu⟩
    · rintro ⟨⟨r,hr,he⟩,hu⟩
      exact ⟨⟨r,hr,congrArg Prod.swap he⟩,hu⟩
  rw [← hSet,card_image_of_injective _ hInj]

/-- A row projection is usable if every pair avoids the old packing and
appears only once in the table. -/
def PlacementPairClean {Row Pair : Type*} (rows : Finset Row)
    (f : Row → Pair) (used : Finset Pair) : Prop :=
  ∀ r ∈ rows, f r ∉ used ∧ ∀ s ∈ rows, s ≠ r → f s ≠ f r

private theorem placement_bad_of_not_clean {Row Pair : Type*} {rows : Finset Row}
    {f : Row → Pair} {used : Finset Pair} (h : ¬ PlacementPairClean rows f used) :
    ∃ r ∈ rows, f r ∈ used ∨ ∃ s ∈ rows, s ≠ r ∧ f s = f r := by
  by_contra hNone
  apply h
  intro r hr
  exact ⟨fun he => hNone ⟨r,hr,Or.inl he⟩,
    fun s hs hsr he => hNone ⟨r,hr,Or.inr ⟨s,hs,hsr,he⟩⟩⟩

def PlacementMatches {Row X : Type*} (rows : Finset Row) (a a₀ : Row → X) : Prop :=
  ∀ x, (rows.filter (fun r => a r = x)).card = (rows.filter (fun r => a₀ r = x)).card

/-- Place one type from any starting table of the specified degrees.
The two exclusion bounds correspond to moving the first or second
column. Every defective pair admits at least one of those moves. -/
theorem placement_complete_three_columns {Row A B C : Type*}
    [Fintype Row] [Fintype A] [Fintype B] [Fintype C]
    (rows : Finset Row) (a₀ : Row → A) (b₀ : Row → B) (c₀ : Row → C)
    (AB : Finset (A × B)) (AC : Finset (A × C)) (BC : Finset (B × C))
    (dA dB dC ΔAB ΔBA ΔAC ΔCA ΔBC ΔCB : ℕ)
    (hA : ∀ x, (rows.filter (fun r => a₀ r = x)).card ≤ dA)
    (hB : ∀ x, (rows.filter (fun r => b₀ r = x)).card ≤ dB)
    (hC : ∀ x, (rows.filter (fun r => c₀ r = x)).card ≤ dC)
    (hAB : ∀ y, (placementPartners AB Prod.fst Prod.snd y).card ≤ ΔBA)
    (hBA : ∀ x, (placementPartners AB Prod.snd Prod.fst x).card ≤ ΔAB)
    (hAC : ∀ z, (placementPartners AC Prod.fst Prod.snd z).card ≤ ΔCA)
    (hCA : ∀ x, (placementPartners AC Prod.snd Prod.fst x).card ≤ ΔAC)
    (hBC : ∀ z, (placementPartners BC Prod.fst Prod.snd z).card ≤ ΔCB)
    (hCB : ∀ y, (placementPartners BC Prod.snd Prod.fst y).card ≤ ΔBC)
    (hSizeA : dA + dA*(ΔBA+dB) + dB*(ΔAB+dA) + dA*(ΔCA+dC) + dC*(ΔAC+dA) < rows.card)
    (hSizeB : dB + dB*(ΔAB+dA) + dA*(ΔBA+dB) + dB*(ΔCB+dC) + dC*(ΔBC+dB) < rows.card) :
    ∃ a b c, PlacementMatches rows a a₀ ∧ PlacementMatches rows b b₀ ∧
      PlacementMatches rows c c₀ ∧
      PlacementPairClean rows (fun r => (a r,b r)) AB ∧
      PlacementPairClean rows (fun r => (a r,c r)) AC ∧
      PlacementPairClean rows (fun r => (b r,c r)) BC := by
  let feasible (table : (Row → A) × (Row → B) × (Row → C)) :=
    PlacementMatches rows table.1 a₀ ∧ PlacementMatches rows table.2.1 b₀ ∧
      PlacementMatches rows table.2.2 c₀
  let states := univ.filter feasible
  let score (table : (Row → A) × (Row → B) × (Row → C)) :=
    (placementCleanPairs rows (fun r => (table.1 r,table.2.1 r)) AB).card +
    (placementCleanPairs rows (fun r => (table.1 r,table.2.2 r)) AC).card +
    (placementCleanPairs rows (fun r => (table.2.1 r,table.2.2 r)) BC).card
  have hs : states.Nonempty := ⟨(a₀,b₀,c₀),mem_filter.mpr ⟨mem_univ _,
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
  obtain ⟨⟨a,b,c⟩,hMem,hMax⟩ := exists_max_image states score hs
  obtain ⟨ha,hb,hc⟩ : feasible (a,b,c) := (mem_filter.mp hMem).2
  have hDA (x : A) : (rows.filter (fun r => a r = x)).card ≤ dA := (ha x).trans_le (hA x)
  have hDB (x : B) : (rows.filter (fun r => b r = x)).card ≤ dB := (hb x).trans_le (hB x)
  have hDC (x : C) : (rows.filter (fun r => c r = x)).card ≤ dC := (hc x).trans_le (hC x)
  have hClean₁₂ :
      PlacementPairClean rows (fun r => (a r,b r)) AB ∧
      PlacementPairClean rows (fun r => (a r,c r)) AC := by
    by_contra hBad
    have hw : ∃ r ∈ rows,
        ((a r,b r) ∈ AB ∨ ∃ s ∈ rows, s ≠ r ∧ (a s,b s) = (a r,b r)) ∨
        ((a r,c r) ∈ AC ∨ ∃ s ∈ rows, s ≠ r ∧ (a s,c s) = (a r,c r)) := by
      by_cases hab : PlacementPairClean rows (fun r => (a r,b r)) AB
      · obtain ⟨r,hr,h⟩ := placement_bad_of_not_clean (fun h => hBad ⟨hab,h⟩)
        exact ⟨r,hr,Or.inr h⟩
      · obtain ⟨r,hr,h⟩ := placement_bad_of_not_clean hab
        exact ⟨r,hr,Or.inl h⟩
    obtain ⟨r,hr,h⟩ := hw
    obtain ⟨a',ha',hLarger⟩ := placement_repair_first_column rows a b c r hr AB AC
      dA dB dC ΔAB ΔBA ΔAC ΔCA hDA hDB hDC (hAB _) (hBA _) (hAC _) (hCA _) hSizeA h
    have hState : (a',b,c) ∈ states := mem_filter.mpr ⟨mem_univ _,fun x => (ha' x).trans (ha x),hb,hc⟩
    exact (not_lt_of_ge (hMax _ hState)) (Nat.add_lt_add_right hLarger _)
  refine ⟨a,b,c,ha,hb,hc,hClean₁₂.1,hClean₁₂.2,?_⟩
  by_contra hBad
  obtain ⟨r,hr,hbr⟩ := placement_bad_of_not_clean hBad
  have hLR : (placementPartners (placementReverse AB) Prod.fst Prod.snd (a r)).card ≤ ΔAB := by
    rw [placement_left_reverse]
    exact hBA _
  have hRL : (placementPartners (placementReverse AB) Prod.snd Prod.fst (b r)).card ≤ ΔBA := by
    rw [placement_right_reverse]
    exact hAB _
  obtain ⟨b',hb',hLarger⟩ := placement_repair_first_column rows b a c r hr (placementReverse AB) BC
    dB dA dC ΔBA ΔAB ΔBC ΔCB hDB hDA hDC hLR hRL (hBC _) (hCB _) hSizeB (Or.inr hbr)
  rw [placement_clean_reverse rows a b AB,placement_clean_reverse rows a b' AB] at hLarger
  have hState : (a,b',c) ∈ states := mem_filter.mpr ⟨mem_univ _,ha,fun x => (hb' x).trans (hb x),hc⟩
  have hLe := hMax _ hState
  dsimp [score] at hLe
  omega

#print axioms placement_complete_three_columns

end DLP.PaperC
