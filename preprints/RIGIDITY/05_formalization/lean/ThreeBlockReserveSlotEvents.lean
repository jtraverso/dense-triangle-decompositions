import ThreeBlockReserveMatrix
import ThreeBlockReserveTermTable
import Mathlib.Data.Fintype.Perm

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} {d : ℕ}

private theorem reserve_path_agrees_of_getElem? (spec : List (Option V)) (path : List V)
    (hLength : path.length = spec.length)
    (hRead : ∀ (i : ℕ) (a : V), spec[i]? = some (some a) → path[i]? = some a) :
    reserve_path_agrees spec path := by
  induction spec generalizing path with
  | nil =>
    have hp : path = [] := List.length_eq_zero_iff.mp hLength
    simp [hp, reserve_path_agrees]
  | cons head tail ih =>
    cases path with
    | nil => simp at hLength
    | cons a rest =>
      have hTail := ih rest (by simpa using hLength)
        (fun i x h => by simpa using hRead (i + 1) x (by simpa using h))
      cases head with
      | none => exact hTail
      | some x =>
        have hhead : a = x := by simpa using hRead 0 x (by simp)
        exact ⟨hhead,hTail⟩

private theorem reserve_prescribed_count_ofFn {n : ℕ} (f : Fin n → Option V) :
    reserve_prescribed_count (List.ofFn f) = ∑ i : Fin n, if (f i).isSome then 1 else 0 := by
  induction n with
  | zero => simp [reserve_prescribed_count]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    cases h : f 0 <;> simp [reserve_prescribed_count, ih, Nat.add_comm]

def reserveSlotRead (input : Fin 3 → V) (path : List V) : Fin 3 ⊕ Fin d → Option V
  | .inl i => some (input i)
  | .inr i => path[i.val]?

def reserveRootPins (slot : Fin 3 → Fin 3 ⊕ Fin d) : Finset (Fin 3) :=
  univ.filter (fun i => ∃ j, slot j = .inl i)

def reserveRootValues (slot : Fin 3 → Fin 3 ⊕ Fin d)
    (target : Fin 3 → V) (i : Fin 3) : V :=
  if h : ∃ j, slot j = .inl i then target h.choose else target 0

def reserveSlotSpec (slot : Fin 3 → Fin 3 ⊕ Fin d)
    (target : Fin 3 → V) : List (Option V) :=
  List.ofFn (fun i : Fin d => if h : ∃ j, slot j = .inr i then some (target h.choose) else none)

/-- The number of draws constrained by a term plus its inherited root
coordinates is three. Each touched slot is counted exactly once. -/
theorem reserve_slot_spec_count (slot : Fin 3 → Fin 3 ⊕ Fin d)
    (hInject : Function.Injective slot) (target : Fin 3 → V) :
    reserve_prescribed_count (reserveSlotSpec slot target) = 3 - (reserveRootPins slot).card := by
  let used := (univ : Finset (Fin 3)).image slot
  have hUsed : used.card = 3 := by simp [used, card_image_of_injective _ hInject]
  have hmem (p : Fin 3 ⊕ Fin d) : p ∈ used ↔ ∃ j, slot j = p := by
    simp [used]
  have hroot :
      (reserveRootPins slot).card =
        (∑ i : Fin 3, if Sum.inl i ∈ used then 1 else 0) := by
    rw [sum_boole]
    simp [reserveRootPins, hmem]
  have hdraw : reserve_prescribed_count (reserveSlotSpec slot target) =
      ∑ i : Fin d, if Sum.inr i ∈ used then 1 else 0 := by
    rw [reserveSlotSpec, reserve_prescribed_count_ofFn]
    apply sum_congr rfl
    intro i _
    by_cases hs : ∃ j, slot j = .inr i <;> simp [hmem, hs]
  have htotal : (reserveRootPins slot).card + reserve_prescribed_count (reserveSlotSpec slot target) =
      3 := by
    rw [hroot, hdraw, ← Fintype.sum_sum_type (fun i => if i ∈ used then (1 : ℕ) else 0)]
    simpa using hUsed
  omega

/-- Matching an ordered output pins the inherited root positions. -/
theorem reserve_slot_event_inherits (slot : Fin 3 → Fin 3 ⊕ Fin d)
    (input target : Fin 3 → V) (path : List V)
    (hMatch : ∀ j, reserveSlotRead input path (slot j) = some (target j))
    (i : Fin 3) (hi : i ∈ reserveRootPins slot) :
    input i = reserveRootValues slot target i := by
  have h := (mem_filter.mp hi).2
  rw [reserveRootValues, dite_eq_left h]
  have hm := hMatch h.choose
  rwa [h.choose_spec, reserveSlotRead, Option.some.injEq] at hm

/-- The same event prescribes the sampled positions in the finite draw
path, including a canonical completion when a term uses one. -/
theorem reserve_slot_event_prescribes (slot : Fin 3 → Fin 3 ⊕ Fin d)
    (input target : Fin 3 → V) (path : List V) (hLength : path.length = d)
    (hMatch : ∀ j, reserveSlotRead input path (slot j) = some (target j)) :
    reserve_path_agrees (reserveSlotSpec slot target) path := by
  apply reserve_path_agrees_of_getElem?
  · simpa [reserveSlotSpec] using hLength
  · intro i a hi
    simp only [reserveSlotSpec, List.getElem?_ofFn] at hi
    split_ifs at hi with hb hd
    · have hm := hMatch hd.choose
      rw [hd.choose_spec, reserveSlotRead] at hm
      simpa using hm.trans (Option.some.inj hi)
    all_goals simp at hi

def reserveTermRead (j : ReserveReplacementTerm) : Fin 3 → Fin 3 ⊕ Fin 12 :=
  finSumFinEquiv.symm ∘ reserveReplacementSlots j

/-- One signed entry arising from the actual octahedral and canonical
replacement table, in ordered triangle coordinates. -/
def reserveOrderedTerm (missing : (Fin 3 → V) → Fin 3 → Bool)
    (out : Fin 3 → V) (j : ReserveReplacementTerm) (t : Fin 3 → V) (path : List V) : ℝ :=
  if path.length = 12 ∧ ∀ i, reserveSlotRead t path (reserveTermRead j i) = some (out i)
  then (reserveReplacementSign (missing t) j : ℝ) else 0

/-- The finite draw schedule of the concrete table gives the stated
absolute column bound for each ordered output. -/
theorem reserve_ordered_matrix_column_bound [Fintype V]
    (full : Finset (Fin 3 → V)) (pool : (Fin 3 → V) → List V → Finset V)
    (missing : (Fin 3 → V) → Fin 3 → Bool) (out : Fin 3 → V) {c : ℝ} {m : ℕ}
    (hn : 0 < Fintype.card V) (hm : 0 < m) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hScale : c * Fintype.card V ≤ (m : ℝ))
    (hPool : ∀ t ∈ full, ∀ h, m ≤ (pool t h).card) :
    (∑ t ∈ full, |∑ j : ReserveReplacementTerm,
      reservePathMean (reserve_uniform_draw (pool t)) 12 (reserveOrderedTerm missing out j t)|) ≤
      25 * (1 / c)^3 := by
  have hsign (b : Fin 3 → Bool) (j : ReserveReplacementTerm) :
      |(reserveReplacementSign b j : ℝ)| ≤ 1 := by
    rcases j with j | i | ⟨i,j⟩ <;> simp only [reserveReplacementSign] <;>
      split_ifs <;> norm_num
  have hInject (j : ReserveReplacementTerm) : Function.Injective (reserveTermRead j) :=
    finSumFinEquiv.symm.injective.comp (reserve_replacement_slots_injective j)
  have hBound := reserve_path_matrix_column_bound full (univ : Finset ReserveReplacementTerm)
    pool (fun _ => 12) (reserveOrderedTerm missing)
    (fun _ j => reserveRootPins (reserveTermRead j))
    (fun o j => reserveRootValues (reserveTermRead j) o)
    (fun o j _ => reserveSlotSpec (reserveTermRead j) o)
    hn hm hc hc₁ hScale hPool
    (fun _ _ _ => List.length_ofFn) (fun o j _ => reserve_slot_spec_count _ (hInject j) o) ?_ ?_ ?_ out
  · simpa [ReserveReplacementTerm] using hBound
  · intro o j t path
    unfold reserveOrderedTerm
    split_ifs
    · exact hsign (missing t) j
    · norm_num
  · intro o j t path h i hi
    unfold reserveOrderedTerm at h
    split_ifs at h with hgood
    · exact reserve_slot_event_inherits _ t o path hgood.2 i hi
    · exact (h rfl).elim
  · intro o j t path h
    unfold reserveOrderedTerm at h
    split_ifs at h with hgood
    · exact reserve_slot_event_prescribes _ t o path hgood.1 hgood.2
    · exact (h rfl).elim

/-- Summing over all six orders of an output triangle changes the
absolute column bound by at most a factor of six. -/
theorem reserve_permuted_matrix_column_bound [Fintype V]
    (full : Finset (Fin 3 → V)) (pool : (Fin 3 → V) → List V → Finset V)
    (missing : (Fin 3 → V) → Fin 3 → Bool) (out : Fin 3 → V) {c : ℝ} {m : ℕ}
    (hn : 0 < Fintype.card V) (hm : 0 < m) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hScale : c * Fintype.card V ≤ (m : ℝ))
    (hPool : ∀ t ∈ full, ∀ h, m ≤ (pool t h).card) :
    (∑ t ∈ full, |∑ p : Equiv.Perm (Fin 3), ∑ j : ReserveReplacementTerm,
      reservePathMean (reserve_uniform_draw (pool t)) 12
        (reserveOrderedTerm missing (out ∘ p) j t)|) ≤ 150 * (1 / c)^3 := by
  let entry (p : Equiv.Perm (Fin 3)) (t : Fin 3 → V) :=
    ∑ j : ReserveReplacementTerm, reservePathMean (reserve_uniform_draw (pool t)) 12
      (reserveOrderedTerm missing (out ∘ p) j t)
  change (∑ t ∈ full, |∑ p, entry p t|) ≤ _
  calc
    _ ≤ ∑ t ∈ full, ∑ p, |entry p t| := sum_le_sum (fun t _ => abs_sum_le_sum_abs _ _)
    _ = ∑ p, ∑ t ∈ full, |entry p t| := sum_comm
    _ ≤ ∑ _ : Equiv.Perm (Fin 3), 25 * (1 / c)^3 := by
      exact sum_le_sum (fun p _ => reserve_ordered_matrix_column_bound
        full pool missing (out ∘ p) hn hm hc hc₁ hScale hPool)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      norm_num [Nat.factorial]
      ring

/-- Interpret the fifteen positions of the signed table at one draw path. -/
def reservePathSlots (t : Fin 3 → V) (path : List V) (i : Fin 15) : V :=
  (reserveSlotRead t path (finSumFinEquiv.symm i : Fin 3 ⊕ Fin 12)).getD (t 0)

theorem reserve_ordered_term_eq (missing : (Fin 3 → V) → Fin 3 → Bool)
    (t out : Fin 3 → V) (j : ReserveReplacementTerm) (path : List V)
    (hLength : path.length = 12) :
    reserveOrderedTerm missing out j t path =
      if out = reservePathSlots t path ∘ reserveReplacementSlots j
      then (reserveReplacementSign (missing t) j : ℝ) else 0 := by
  let actual := reservePathSlots t path ∘ reserveReplacementSlots j
  have hRead (p : Fin 3 ⊕ Fin 12) : ∃ a, reserveSlotRead t path p = some a := by
    cases p with
    | inl i => exact ⟨t i, rfl⟩
    | inr i =>
      have hi : i.val < path.length := by rw [hLength]; exact i.isLt
      exact ⟨path[i.val], getElem?_pos path i.val hi⟩
  have hm (i : Fin 3) : reserveSlotRead t path (reserveTermRead j i) = some (actual i) := by
    obtain ⟨a,ha⟩ := hRead (reserveTermRead j i)
    change reserveSlotRead t path (reserveTermRead j i) =
      some ((reserveSlotRead t path (reserveTermRead j i)).getD (t 0))
    rw [ha]
    rfl
  have he : (∀ i, reserveSlotRead t path (reserveTermRead j i) = some (out i)) ↔
      out = actual := by
    simp only [hm, Option.some.injEq, funext_iff]
    exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
  simp [reserveOrderedTerm, hLength, he, actual]

/-- The signed ordered row supplied by the table has the required
boundary for every draw path on which its active terms survive. -/
theorem reserve_ordered_table_path_boundary (w : V → V → ℝ)
    (hSymm : ∀ u v, w u v = w v u)
    (surviving : Finset (Fin 3 → V)) (missing : (Fin 3 → V) → Fin 3 → Bool)
    (t : Fin 3 → V) (path : List V) (hLength : path.length = 12)
    (hSurvive : ∀ j, reserveReplacementSign (missing t) j ≠ 0 →
      reservePathSlots t path ∘ reserveReplacementSlots j ∈ surviving) :
    (∑ out ∈ surviving, (∑ j : ReserveReplacementTerm, reserveOrderedTerm missing out j t path) *
      triangleCharge w (out 0) (out 1) (out 2)) =
      triangleCharge w (reservePathSlots t path 0) (reservePathSlots t path 1)
        (reservePathSlots t path 2) -
      ∑ i : Fin 3, if missing t i then
        triangleCharge w (reservePathSlots t path (reserveWedgeSlots i 0))
          (reservePathSlots t path (reserveWedgeSlots i 1))
          (reservePathSlots t path (reserveRepairSlots i 0)) else 0 := by
  let actual (j : ReserveReplacementTerm) := reservePathSlots t path ∘ reserveReplacementSlots j
  let charge (a : Fin 3 → V) := triangleCharge w (a 0) (a 1) (a 2)
  let sign (j : ReserveReplacementTerm) : ℝ := reserveReplacementSign (missing t) j
  have hTerm (out : Fin 3 → V) (j : ReserveReplacementTerm) :
      reserveOrderedTerm missing out j t path = if out = actual j then sign j else 0 :=
    reserve_ordered_term_eq missing t out j path hLength
  calc
    _ = ∑ j : ReserveReplacementTerm, ∑ out ∈ surviving,
        reserveOrderedTerm missing out j t path * charge out := by
      simp_rw [sum_mul]
      exact sum_comm
    _ = ∑ j : ReserveReplacementTerm, sign j * charge (actual j) := by
      apply sum_congr rfl
      intro j _
      simp_rw [hTerm, ite_mul, zero_mul]
      rw [sum_ite_eq']
      by_cases h : reserveReplacementSign (missing t) j = 0
      · simp [sign, h]
      · rw [ite_eq_left (hSurvive j h)]
    _ = _ := reserve_replacement_table_boundary w hSymm (reservePathSlots t path) (missing t)

#print axioms reserve_slot_spec_count
#print axioms reserve_slot_event_inherits
#print axioms reserve_slot_event_prescribes
#print axioms reserve_ordered_matrix_column_bound
#print axioms reserve_permuted_matrix_column_bound
#print axioms reserve_ordered_table_path_boundary

end

end DLP.PaperC
