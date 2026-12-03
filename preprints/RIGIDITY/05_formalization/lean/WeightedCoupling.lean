module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace DLP.PaperC

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def weightedNeighbors (R : A → B → Prop) (s : Finset A) : Finset B := by
  classical
  exact univ.filter fun b => ∃ a ∈ s, R a b

/-- Hall with integer demand and capacity. A vertex with weight k gets k slots. -/
theorem weightedHallEquiv
    (R : A → B → Prop) (demand : A → ℕ) (capacity : B → ℕ)
    (hbalance : ∑ a, demand a = ∑ b, capacity b)
    (hHall : ∀ s : Finset A, ∑ a ∈ s, demand a ≤ ∑ b ∈ weightedNeighbors R s, capacity b) :
    ∃ f : (Σ a, Fin (demand a)) ≃ (Σ b, Fin (capacity b)),
      ∀ u, R u.1 (f u).1 := by
  classical
  let neighbors (a : Σ a, Fin (demand a)) : Finset (Σ b, Fin (capacity b)) :=
    univ.filter fun b => R a.1 b.1
  have hh (s : Finset (Σ a, Fin (demand a))) : s.card ≤ (s.biUnion neighbors).card := by
    let base := s.image Sigma.fst
    let image := univ.filter fun b => ∃ a ∈ base, R a b
    have hl : s ⊆ base.sigma (fun a => (univ : Finset (Fin (demand a)))) := by
      intro u hu
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hu, mem_univ _⟩
    have hr : image.sigma (fun b => (univ : Finset (Fin (capacity b)))) ⊆ s.biUnion neighbors := by
      intro v hv
      obtain ⟨a, ha, hab⟩ := (mem_filter.mp (mem_sigma.mp hv).1).2
      obtain ⟨u, hu, hua⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, hua.symm ▸ hab⟩⟩
    calc
      s.card ≤ (base.sigma (fun a => (univ : Finset (Fin (demand a))))).card := card_le_card hl
      _ = ∑ a ∈ base, demand a := by simp [card_sigma]
      _ ≤ ∑ b ∈ image, capacity b := hHall base
      _ = (image.sigma (fun b => (univ : Finset (Fin (capacity b))))).card := by simp [card_sigma]
      _ ≤ (s.biUnion neighbors).card := card_le_card hr
  obtain ⟨f, hinj, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hh
  have hcard : Fintype.card (Σ a, Fin (demand a)) = Fintype.card (Σ b, Fin (capacity b)) := by
    simpa using hbalance
  have hsurj : Function.Surjective f := by
    by_contra hn
    exact (Fintype.card_lt_of_injective_not_surjective f hinj hn).ne hcard
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun u => (mem_filter.mp (hmem u)).2⟩

/-- In the residual transportation problem, a small left set is covered by
the capacity strictly above the missing-neighbor budget on the right. -/
theorem weightedHall_of_missing_bound
    (R : A → B → Prop) [DecidableRel R] (D U L : ℕ)
    (demand : A → ℕ) (capacity : B → ℕ)
    (hbound : D * U ≤ (Fintype.card B - D) * L)
    (hleft : ∀ a, demand a ≤ U) (hright : ∀ b, L ≤ capacity b)
    (hmissRow : ∀ a : A, (univ.filter fun b : B => ¬R a b).card ≤ D)
    (hmissColumn : ∀ b : B, (univ.filter fun a : A => ¬R a b).card ≤ D)
    (hbalance : ∑ a, demand a = ∑ b, capacity b) :
    ∃ f : (Σ a, Fin (demand a)) ≃ (Σ b, Fin (capacity b)),
      ∀ u, R u.1 (f u).1 := by
  classical
  apply weightedHallEquiv R demand capacity hbalance
  intro s
  let image : Finset B := univ.filter fun b => ∃ a ∈ s, R a b
  have himageDef : weightedNeighbors R s = image := by
    ext b
    simp [weightedNeighbors, image]
  rw [himageDef]
  by_cases hs : s.Nonempty
  · by_cases hsmall : s.card ≤ D
    · obtain ⟨a, ha⟩ := hs
      have hsub : univ.filter (R a) ⊆ image := by
        intro b hb
        exact mem_filter.mpr ⟨mem_univ _, a, ha, (mem_filter.mp hb).2⟩
      have hrow := card_filter_add_card_filter_not (s := (univ : Finset B)) (p := R a)
      have himage : Fintype.card B - D ≤ image.card := by
        have hle := card_le_card hsub
        have hmiss := hmissRow a
        simp only [card_univ] at hrow
        omega
      calc
        (∑ a ∈ s, demand a) ≤ s.card * U := by
          simpa using (sum_le_sum fun a (_ : a ∈ s) => hleft a)
        _ ≤ D * U := Nat.mul_le_mul_right U hsmall
        _ ≤ (Fintype.card B - D) * L := hbound
        _ ≤ image.card * L := Nat.mul_le_mul_right L himage
        _ ≤ ∑ b ∈ image, capacity b := by
          simpa using (sum_le_sum fun b (_ : b ∈ image) => hright b)
    · have heq : image = univ := by
        apply eq_univ_of_forall
        intro b
        by_contra hb
        have hsub : s ⊆ univ.filter (fun a => ¬R a b) := by
          intro a ha
          exact mem_filter.mpr ⟨mem_univ _, fun hab =>
            hb (mem_filter.mpr ⟨mem_univ _, a, ha, hab⟩)⟩
        exact hsmall ((card_le_card hsub).trans (hmissColumn b))
      rw [heq, ← hbalance]
      exact sum_le_sum_of_subset (subset_univ s)
  · simp [not_nonempty_iff_eq_empty.mp hs]


/-- Project a matching of slots to its integer transportation table. -/
theorem transport_of_slots
    (R : A → B → Prop) (demand : A → ℕ) (capacity : B → ℕ)
    (f : (Σ a, Fin (demand a)) ≃ (Σ b, Fin (capacity b)))
    (hallowed : ∀ u, R u.1 (f u).1) :
    ∃ m : A → B → ℕ,
      (∀ a b, ¬R a b → m a b = 0) ∧
      (∀ a, ∑ b, m a b = demand a) ∧
      (∀ b, ∑ a, m a b = capacity b) := by
  classical
  let m (a : A) (b : B) := ∑ i : Fin (demand a), if (f ⟨a, i⟩).1 = b then 1 else 0
  refine ⟨m, ?_, ?_, ?_⟩
  · intro a b h
    have hne (i : Fin (demand a)) : (f ⟨a, i⟩).1 ≠ b := by
      intro heq
      exact h (heq ▸ hallowed ⟨a, i⟩)
    simp [m, hne]
  · intro a
    dsimp [m]
    rw [sum_comm]
    simp
  · intro b
    calc
      (∑ a, m a b) = ∑ u : Σ a, Fin (demand a), if (f u).1 = b then 1 else 0 := by
        rw [Fintype.sum_sigma]
      _ = ∑ v : Σ b, Fin (capacity b), if v.1 = b then 1 else 0 :=
        Fintype.sum_equiv f _ _ (fun _ => rfl)
      _ = capacity b := by
        rw [Fintype.sum_sigma]
        calc
          _ = ∑ b' : B, if b' = b then capacity b' else 0 := by
            apply sum_congr rfl
            intro b' _
            by_cases h : b' = b <;> simp [h]
          _ = capacity b := by simp

/-- Integral units of 1 / (3 |A| |B|) give a normalized coupling after
division. Every allowed pair gets two units before residual transportation. -/
theorem lower_bounded_uniform_transport
    (R : A → B → Prop) [DecidableRel R] (D : ℕ)
    (hA : 4 * D ≤ Fintype.card A) (hB : 4 * D ≤ Fintype.card B)
    (hmissRow : ∀ a : A, (univ.filter fun b : B => ¬R a b).card ≤ D)
    (hmissColumn : ∀ b : B, (univ.filter fun a : A => ¬R a b).card ≤ D) :
    ∃ m : A → B → ℕ,
      (∀ a b, R a b → 2 ≤ m a b) ∧
      (∀ a b, ¬R a b → m a b = 0) ∧
      (∀ a, ∑ b, m a b = 3 * Fintype.card B) ∧
      (∀ b, ∑ a, m a b = 3 * Fintype.card A) := by
  classical
  let missingA (a : A) := (univ.filter fun b : B => ¬R a b).card
  let missingB (b : B) := (univ.filter fun a : A => ¬R a b).card
  let demand (a : A) := Fintype.card B + 2 * missingA a
  let capacity (b : B) := Fintype.card A + 2 * missingB b
  have hdouble : ∑ a, missingA a = ∑ b, missingB b := by
    simp only [missingA, missingB, Finset.card_filter]
    exact Finset.sum_comm
  have hbalance : ∑ a, demand a = ∑ b, capacity b := by
    simp only [demand, capacity, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, hdouble]
    change Fintype.card A * Fintype.card B + 2 * (∑ b, missingB b) =
      Fintype.card B * Fintype.card A + 2 * (∑ b, missingB b)
    rw [Nat.mul_comm (Fintype.card A) (Fintype.card B)]
  have hbound : D * (3 * Fintype.card B) ≤ (Fintype.card B - D) * Fintype.card A := by
    calc
      D * (3 * Fintype.card B) = 3 * Fintype.card B * D := by ac_rfl
      _ ≤ 4 * (Fintype.card B - D) * D := Nat.mul_le_mul_right D (by omega)
      _ = (Fintype.card B - D) * (4 * D) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hA
  have hleft (a : A) : demand a ≤ 3 * Fintype.card B := by
    dsimp [demand]
    have h := hmissRow a
    change missingA a ≤ D at h
    omega
  have hright (b : B) : Fintype.card A ≤ capacity b := Nat.le_add_right _ _
  obtain ⟨f, hf⟩ := weightedHall_of_missing_bound R D _ _ demand capacity
    hbound hleft hright hmissRow hmissColumn hbalance
  obtain ⟨m, hzero, hrow, hcol⟩ := transport_of_slots R demand capacity f hf
  refine ⟨fun a b => (if R a b then 2 else 0) + m a b, ?_, ?_, ?_, ?_⟩
  · intro a b h
    simp [h]
  · intro a b h
    simp [h, hzero a b h]
  · intro a
    rw [sum_add_distrib, hrow]
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset B)) (p := R a)
    simp only [Finset.card_univ] at hpart
    have hmass : (∑ b : B, if R a b then (2 : ℕ) else 0) = 2 * (univ.filter (R a)).card := by
      rw [← sum_filter]
      simp [Nat.mul_comm]
    rw [hmass]
    change 2 * (univ.filter (R a)).card + (Fintype.card B + 2 * missingA a) = _
    change (univ.filter (R a)).card + missingA a = Fintype.card B at hpart
    omega
  · intro b
    rw [sum_add_distrib, hcol]
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset A)) (p := fun a => R a b)
    simp only [Finset.card_univ] at hpart
    have hmass : (∑ a : A, if R a b then (2 : ℕ) else 0) =
        2 * (univ.filter fun a => R a b).card := by
      rw [← sum_filter]
      simp [Nat.mul_comm]
    rw [hmass]
    change 2 * (univ.filter fun a => R a b).card + (Fintype.card A + 2 * missingB b) = _
    change (univ.filter fun a => R a b).card + missingB b = Fintype.card A at hpart
    omega

#print axioms lower_bounded_uniform_transport

end DLP.PaperC
