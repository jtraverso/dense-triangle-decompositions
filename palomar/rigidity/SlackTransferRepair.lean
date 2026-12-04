module

public import R11CoverConflictBudget
public import R11AbsorberDegreeLedger

@[expose] public section

open Finset DLP.Round11
open scoped Classical BigOperators

noncomputable section

namespace DLP.PaperC.SlackTransfer

variable {V : Type*}

def incident (E : Finset (Sym2 V)) (x : V) : Finset (Sym2 V) :=
  E.filter fun e => x ∈ e

def usedSides (S : Finset (Sym2 V)) (u v z : Sym2 V → V) : Finset (Sym2 V) :=
  S.biUnion fun e => reserveSides (u e) (v e) (z e)

/-- The apex selection invariant of the deterministic cover in Paper A. -/
structure CappedRepair (S : Finset (Sym2 V)) (u v : Sym2 V → V)
    (candidate : Sym2 V → Finset V) (T : ℕ) (z : Sym2 V → V) : Prop where
  eligible : ∀ e ∈ S, z e ∈ candidate e
  disjointSides : (S : Set (Sym2 V)).PairwiseDisjoint
    (fun e => reserveSides (u e) (v e) (z e))
  apexCap : ∀ a, (S.filter (fun e => z e = a)).card ≤ T

private theorem side_incidence (u v w a : V) :
    (incident (reserveSides u v w) a).card ≤
      (if a ∈ s(u, v) then 1 else 0) + (if w = a then 2 else 0) := by
  by_cases hwa : w = a
  · have htwo : (incident (reserveSides u v w) a).card ≤ 2 :=
      (card_le_card (filter_subset _ _)).trans ((card_insert_le _ _).trans (by simp))
    rw [ite_eq_left hwa]
    omega
  have haw := Ne.symm hwa
  have endpoint {x : V} (ha : a ∈ s(x, w)) : a = x := (Sym2.mem_iff.mp ha).resolve_right haw
  by_cases ha : a ∈ s(u, v)
  · have hsub : incident (reserveSides u v w) a ⊆ {s(a, w)} := by
      intro e he
      simp only [incident, reserveSides, mem_filter, mem_insert, mem_singleton] at he
      rcases he with ⟨rfl | rfl, hax⟩
      · exact mem_singleton.mpr (congrArg (fun x => s(x, w)) (endpoint hax).symm)
      · exact mem_singleton.mpr (congrArg (fun x => s(x, w)) (endpoint hax).symm)
    simpa only [ite_eq_left ha, ite_eq_right hwa, add_zero, card_singleton] using card_le_card hsub
  · have heq : incident (reserveSides u v w) a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      simp only [incident, reserveSides, mem_filter, mem_insert, mem_singleton] at he
      rcases he with ⟨rfl | rfl, hax⟩
      · exact ha (Sym2.mem_iff.mpr (Or.inl (endpoint hax)))
      · exact ha (Sym2.mem_iff.mpr (Or.inr (endpoint hax)))
    simp [heq]

/-- Each root occurrence contributes at most one common edge, and
each apex occurrence contributes at most two. -/
theorem usedSides_incident_le (S : Finset (Sym2 V)) (u v z : Sym2 V → V) (x : V)
    (hlabel : ∀ e ∈ S, s(u e, v e) = e) :
    (incident (usedSides S u v z) x).card ≤
      (incident S x).card + 2 * (S.filter (fun e => z e = x)).card := by
  unfold usedSides incident
  rw [filter_biUnion]
  calc
    _ ≤ ∑ e ∈ S, (incident (reserveSides (u e) (v e) (z e)) x).card := card_biUnion_le
    _ ≤ ∑ e ∈ S, ((if x ∈ e then 1 else 0) + (if z e = x then 2 else 0)) := by
      apply sum_le_sum
      intro e he
      simpa only [hlabel e he] using side_incidence (u e) (v e) (z e) x
    _ = _ := by rw [sum_add_distrib, ← sum_filter, ← sum_filter]; simp [mul_comm]

/-- Including the root edges gives maximum degree at most \(2D+2T\). -/
theorem repairEdges_incident_le (S : Finset (Sym2 V)) (u v z : Sym2 V → V) (x : V)
    {D T : ℕ} (hlabel : ∀ e ∈ S, s(u e, v e) = e)
    (hdeg : (incident S x).card ≤ D) (hcap : (S.filter (fun e => z e = x)).card ≤ T) :
    (incident (S ∪ usedSides S u v z) x).card ≤ 2 * D + 2 * T := by
  have h := usedSides_incident_le S u v z x hlabel
  unfold incident
  rw [filter_union]
  have hu := card_union_le (incident S x) (incident (usedSides S u v z) x)
  change _ ≤ 2 * D + 2 * T
  change (incident S x ∪ incident (usedSides S u v z) x).card ≤ _
  omega

private theorem collision_count_le [Fintype V] (E : Finset (Sym2 V)) (x : V) :
    ((univ : Finset V).filter (fun w => s(x, w) ∈ E)).card ≤ (incident E x).card := by
  refine card_le_card_of_injOn (fun w => s(x, w)) ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2, by simp⟩
  · intro w _ w' _ he
    rcases Sym2.eq_iff.mp he with ⟨_, he⟩ | ⟨h₁, h₂⟩
    · exact he
    · exact h₂.trans h₁

/-- The same capped partial repair can be extended in any candidate class
whose size exceeds the shared exclusion budget. -/
theorem fresh_repair_apex [Fintype V] (S : Finset (Sym2 V)) (u v z : Sym2 V → V)
    (f : Sym2 V) (A : Finset V) {D T K : ℕ}
    (hT : 0 < T) (hlabel : ∀ e ∈ S, s(u e, v e) = e)
    (hdeg : ∀ a, (incident S a).card ≤ D)
    (hcap : ∀ a, (S.filter (fun e => z e = a)).card ≤ T)
    (hbudget : S.card / T + 2 * D + 4 * T < K) (hA : K ≤ A.card) :
    ∃ w ∈ A, (S.filter (fun e => z e = w)).card < T ∧
      ∀ e ∈ S, Disjoint (reserveSides (u f) (v f) w) (reserveSides (u e) (v e) (z e)) := by
  let B := usedSides S u v z
  let capped := (univ : Finset V).filter (fun w => T ≤ (S.filter (fun e => z e = w)).card)
  let collides (x : V) := (univ : Finset V).filter (fun w => s(x, w) ∈ B)
  have hmul : capped.card * T ≤ S.card := by
    have h := absorber_auxiliary_cap S (fun e => ({z e} : Finset V)) T 1 (by simp)
    simpa [capped, eq_comm, mul_comm T] using h
  have hC := (Nat.le_div_iff_mul_le hT).mpr hmul
  have hcol (x : V) : (collides x).card ≤ D + 2 * T := by
    have h := usedSides_incident_le S u v z x hlabel
    have hh := collision_count_le B x
    dsimp only [collides, B] at hh ⊢
    have hd := hdeg x
    have ht := hcap x
    omega
  let bad := capped ∪ (collides (u f) ∪ collides (v f))
  have hbad : bad.card < K := by
    have h₁ := card_union_le capped (collides (u f) ∪ collides (v f))
    have h₂ := card_union_le (collides (u f)) (collides (v f))
    have hu := hcol (u f)
    have hv := hcol (v f)
    dsimp only [bad]
    omega
  obtain ⟨w, hwA, hwbad⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_le hA)
  have hfree (x : V) (hx : x = u f ∨ x = v f) : s(x, w) ∉ B := by
    intro he
    apply hwbad
    apply mem_union_right
    rcases hx with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, he⟩)
  refine ⟨w, hwA, ?_, ?_⟩
  · apply Nat.lt_of_not_ge
    intro hw
    exact hwbad (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hw⟩))
  · intro e he
    apply disjoint_left.mpr
    intro p hp hpe
    have hpB : p ∈ B := mem_biUnion.mpr ⟨e, he, hpe⟩
    simp only [reserveSides, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hfree _ (Or.inl rfl) hpB
    · exact hfree _ (Or.inr rfl) hpB

private theorem CappedRepair.extend {S : Finset (Sym2 V)} {u v z : Sym2 V → V}
    {candidate : Sym2 V → Finset V} {T : ℕ} (h : CappedRepair S u v candidate T z)
    {f : Sym2 V} (hf : f ∉ S) {w : V} (hw : w ∈ candidate f)
    (hwcap : (S.filter (fun e => z e = w)).card < T)
    (hwdis : ∀ e ∈ S, Disjoint (reserveSides (u f) (v f) w)
      (reserveSides (u e) (v e) (z e))) :
    CappedRepair (insert f S) u v candidate T (Function.update z f w) := by
  have hold (e : Sym2 V) (he : e ∈ S) : Function.update z f w e = z e :=
    Function.update_of_ne (ne_of_mem_of_not_mem he hf) _ _
  have hnew : Function.update z f w f = w := Function.update_self _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases mem_insert.mp he with rfl | heS
    · simpa only [hnew] using hw
    · rw [hold e heS]
      exact h.eligible e heS
  · intro e he g hg hne
    change Disjoint (reserveSides (u e) (v e) (Function.update z f w e))
      (reserveSides (u g) (v g) (Function.update z f w g))
    rcases mem_insert.mp he with rfl | heS
    · have hgS := (mem_insert.mp hg).resolve_left hne.symm
      rw [hnew, hold g hgS]
      exact hwdis g hgS
    · rcases mem_insert.mp hg with rfl | hgS
      · rw [hold e heS, hnew]
        exact (hwdis e heS).symm
      · rw [hold e heS, hold g hgS]
        exact h.disjointSides heS hgS hne
  · intro a
    have hs : S.filter (fun e => Function.update z f w e = a) =
        S.filter (fun e => z e = a) := filter_congr (fun e he => by rw [hold e he])
    rw [filter_insert, hnew, hs]
    by_cases hea : w = a
    · subst a
      rw [ite_eq_left rfl, card_insert_of_notMem (fun he => hf (mem_filter.mp he).1)]
      exact hwcap
    · rw [ite_eq_right hea]
      exact h.apexCap a

/-- Recover the capped output of the deterministic greedy cover, with an
explicit cap chosen independently of the candidate class size. -/
theorem capped_repair_on_subset [Fintype V] [Nonempty V]
    (F : Finset (Sym2 V)) (u v : Sym2 V → V) (candidate : Sym2 V → Finset V)
    {D T K : ℕ} (hT : 0 < T) (hlabel : ∀ e ∈ F, s(u e, v e) = e)
    (hdeg : ∀ a, (incident F a).card ≤ D) (hbudget : F.card / T + 2 * D + 4 * T < K)
    (hcand : ∀ e ∈ F, K ≤ (candidate e).card) (S : Finset (Sym2 V)) (hSF : S ⊆ F) :
    ∃ z, CappedRepair S u v candidate T z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.choice ‹Nonempty V›, by constructor <;> simp⟩
  | @insert f S hf ih =>
    have hsub : S ⊆ F := (subset_insert _ _).trans hSF
    obtain ⟨z, hz⟩ := ih hsub
    have hcount : S.card / T ≤ F.card / T := Nat.div_le_div_right (card_le_card hsub)
    obtain ⟨w, hw, hcap, hdis⟩ := fresh_repair_apex S u v z f (candidate f) hT
      (fun e he => hlabel e (hsub he))
      (fun a => (card_le_card (filter_subset_filter _ hsub)).trans (hdeg a))
      hz.apexCap (by omega) (hcand f (hSF (mem_insert_self _ _)))
    exact ⟨_, hz.extend hf hw hcap hdis⟩

/-- First repair all other roots, then realize both charge classes at
the final root while keeping all earlier choices fixed. -/
theorem capped_repairs_with_two_charges [Fintype V] [Nonempty V]
    (F : Finset (Sym2 V)) (u v : Sym2 V → V) (candidate : Sym2 V → Finset V)
    {D T K : ℕ} (hT : 0 < T) (hlabel : ∀ e ∈ F, s(u e, v e) = e)
    (hdeg : ∀ a, (incident F a).card ≤ D) (hbudget : F.card / T + 2 * D + 4 * T < K)
    (hcand : ∀ e ∈ F, K ≤ (candidate e).card) {f : Sym2 V} (hf : f ∈ F)
    (charge : V → ZMod 4) (r₀ r₁ : ZMod 4)
    (h₀ : K ≤ ((candidate f).filter (fun w => charge w = r₀)).card)
    (h₁ : K ≤ ((candidate f).filter (fun w => charge w = r₁)).card) :
    ∃ z₀ z₁, CappedRepair F u v candidate T z₀ ∧ CappedRepair F u v candidate T z₁ ∧
      (∀ e, e ≠ f → z₀ e = z₁ e) ∧ charge (z₀ f) = r₀ ∧ charge (z₁ f) = r₁ := by
  let S := F.erase f
  have hS : S ⊆ F := erase_subset _ _
  have hfS : f ∉ S := notMem_erase _ _
  obtain ⟨z, hz⟩ := capped_repair_on_subset F u v candidate hT hlabel hdeg hbudget hcand S hS
  have hcount : S.card / T ≤ F.card / T := Nat.div_le_div_right (card_le_card hS)
  have chooseApex (r : ZMod 4) (hr : K ≤ ((candidate f).filter (fun w => charge w = r)).card) :
      ∃ w ∈ candidate f, charge w = r ∧
        CappedRepair F u v candidate T (Function.update z f w) := by
    obtain ⟨w, hw, hcap, hdis⟩ := fresh_repair_apex S u v z f
      ((candidate f).filter (fun w => charge w = r)) hT (fun e he => hlabel e (hS he))
      (fun a => (card_le_card (filter_subset_filter _ hS)).trans (hdeg a))
      hz.apexCap (by omega) hr
    obtain ⟨hwc, hwr⟩ := mem_filter.mp hw
    exact ⟨w, hwc, hwr, insert_erase hf ▸ hz.extend hfS hwc hcap hdis⟩
  obtain ⟨w₀, _, hw₀, hz₀⟩ := chooseApex r₀ h₀
  obtain ⟨w₁, _, hw₁, hz₁⟩ := chooseApex r₁ h₁
  refine ⟨Function.update z f w₀, Function.update z f w₁, hz₀, hz₁, ?_, ?_, ?_⟩
  · intro e he
    simp [Function.update_of_ne he]
  · simpa using hw₀
  · simpa using hw₁

#print axioms repairEdges_incident_le
#print axioms capped_repair_on_subset
#print axioms capped_repairs_with_two_charges

end DLP.PaperC.SlackTransfer
