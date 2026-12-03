module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# Uniform rational couplings in dense bipartite relations

The matching is constructed from the finite Hall theorem. Strict Hall on all
nonempty proper left subsets also permits any prescribed edge, which supplies
strict positivity of the averaged coupling on every allowed edge.
-/

namespace DLP.S2Coupling

open scoped BigOperators
open Finset

section EqualSides

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
variable (r : L → R → Prop) [DecidableRel r]

noncomputable def neighbours (u : L) : Finset R := by
  classical
  exact Finset.univ.filter (r u)

/-- More than half of each side is adjacent to each opposite vertex.
The missing-degree form avoids natural-number subtraction. -/
def HalfDense : Prop :=
  (∀ u : L, 2 * (Finset.univ.filter fun v => ¬r u v).card < Fintype.card R) ∧
  (∀ v : R, 2 * (Finset.univ.filter fun u => ¬r u v).card < Fintype.card L)

omit [DecidableEq L] in
theorem strict_hall_of_half_dense
    (hcard : Fintype.card L = Fintype.card R) (hd : HalfDense r)
    (s : Finset L) (hs : s.Nonempty) (hproper : s ≠ Finset.univ) :
    s.card < (s.biUnion (neighbours r)).card := by
  classical
  by_cases hsmall : 2 * s.card ≤ Fintype.card L
  · obtain ⟨u, hu⟩ := hs
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R)) (p := r u)
    have hrow := hd.1 u
    have hneigh : s.card < (neighbours r u).card := by
      dsimp [neighbours]
      simp only [Finset.card_univ] at hpart
      omega
    have hsub : neighbours r u ⊆ s.biUnion (neighbours r) := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨u, hu, hv⟩
    exact lt_of_lt_of_le hneigh (Finset.card_le_card hsub)
  · have hfull : s.biUnion (neighbours r) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      by_contra hv
      have hsub : s ⊆ Finset.univ.filter (fun u => ¬r u v) := by
        intro u hu
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro huv
        exact hv (Finset.mem_biUnion.mpr ⟨u, hu, by simpa [neighbours] using huv⟩)
      have hle := Finset.card_le_card hsub
      have hcol := hd.2 v
      omega
    rw [hfull, Finset.card_univ, ← hcard]
    have hlt : s.card < (Finset.univ : Finset L).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, hproper⟩)
    simpa using hlt

/-- A matching containing a prescribed allowed edge, built by erasing its
endpoints and applying Hall to the remaining left vertices. -/
theorem exists_equiv_through_edge
    (hcard : Fintype.card L = Fintype.card R) (hd : HalfDense r)
    (u₀ : L) (v₀ : R) (huv : r u₀ v₀) :
    ∃ f : L ≃ R, (∀ u, r u (f u)) ∧ f u₀ = v₀ := by
  classical
  have hstrict := strict_hall_of_half_dense r hcard hd
  let t' : {u : L // u ≠ u₀} → Finset R :=
    fun u => (neighbours r u.val).erase v₀
  have hHall (s : Finset {u : L // u ≠ u₀}) : s.card ≤ (s.biUnion t').card := by
    exact HallMarriageTheorem.hall_cond_of_erase v₀ hstrict s
  obtain ⟨g, hginj, hgmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t').mp hHall
  let f : L → R := fun u => if h : u = u₀ then v₀ else g ⟨u, h⟩
  have hgavoid (u : {u : L // u ≠ u₀}) : g u ≠ v₀ := by
    exact (Finset.mem_erase.mp (hgmem u)).1
  have hfinj : Function.Injective f := by
    intro u v huv'
    by_cases hu : u = u₀ <;> by_cases hv : v = u₀
    · exact hu.trans hv.symm
    · simp [f, hu, hv] at huv'
      exact False.elim (hgavoid ⟨v, hv⟩ huv'.symm)
    · simp [f, hu, hv] at huv'
      exact False.elim (hgavoid ⟨u, hu⟩ huv')
    · have hgg : g ⟨u, hu⟩ = g ⟨v, hv⟩ := by simpa [f, hu, hv] using huv'
      exact congrArg Subtype.val (hginj hgg)
  have hfsurj : Function.Surjective f := by
    by_contra hn
    have hlt := Fintype.card_lt_of_injective_not_surjective f hfinj hn
    omega
  refine ⟨Equiv.ofBijective f ⟨hfinj, hfsurj⟩, ?_, ?_⟩
  · intro u
    change r u (f u)
    by_cases hu : u = u₀
    · subst u
      simpa [f] using huv
    · have hmem := (Finset.mem_erase.mp (hgmem ⟨u, hu⟩)).2
      simpa [f, hu, neighbours] using hmem
  · simp [f]

/-- Average one perfect matching through each allowed edge. This constructs a
rational uniform coupling positive on every allowed pair. -/
theorem exists_coupling_equal_sides [Nonempty L]
    (hcard : Fintype.card L = Fintype.card R) (hd : HalfDense r) :
    ∃ w : L → R → ℚ,
      (∀ u v, 0 ≤ w u v) ∧
      (∀ u v, 0 < w u v ↔ r u v) ∧
      (∀ u, ∑ v, w u v = (Fintype.card L : ℚ)⁻¹) ∧
      (∀ v, ∑ u, w u v = (Fintype.card R : ℚ)⁻¹) := by
  classical
  let E := {p : L × R // r p.1 p.2}
  have hEdge : Nonempty E := by
    let u : L := Classical.choice inferInstance
    have hv : ∃ v, r u v := by
      by_contra hn
      have hall : ∀ v, ¬r u v := by simpa only [not_exists] using hn
      have hh := hd.1 u
      have hfilter : (Finset.univ.filter fun v => ¬r u v) = (Finset.univ : Finset R) := by
        ext v
        simp [hall]
      rw [hfilter, Finset.card_univ] at hh
      omega
    obtain ⟨v, hv⟩ := hv
    exact ⟨⟨(u, v), hv⟩⟩
  have : Nonempty E := hEdge
  have hm (e : E) : ∃ f : L ≃ R,
      (∀ u, r u (f u)) ∧ f e.val.1 = e.val.2 :=
    exists_equiv_through_edge r hcard hd e.val.1 e.val.2 e.property
  choose f hf hroot using hm
  let C : L → R → ℚ := fun u v => ∑ e : E, if f e u = v then 1 else 0
  let den : ℚ := (Fintype.card E : ℚ) * (Fintype.card L : ℚ)
  have hEpos : 0 < (Fintype.card E : ℚ) := by exact_mod_cast Fintype.card_pos
  have hLpos : 0 < (Fintype.card L : ℚ) := by exact_mod_cast Fintype.card_pos
  have hden : 0 < den := mul_pos hEpos hLpos
  have hCnon (u : L) (v : R) : 0 ≤ C u v := by
    apply Finset.sum_nonneg
    intro e _
    split_ifs <;> norm_num
  have hCpos (u : L) (v : R) : 0 < C u v ↔ r u v := by
    constructor
    · intro hp
      by_contra huv
      have hz : C u v = 0 := by
        apply Finset.sum_eq_zero
        intro e _
        have hne : f e u ≠ v := by
          intro heq
          exact huv (heq ▸ hf e u)
        simp [hne]
      rw [hz] at hp
      exact (lt_irrefl 0 hp)
    · intro huv
      let e₀ : E := ⟨(u, v), huv⟩
      have heq : f e₀ u = v := hroot e₀
      have hle : (if f e₀ u = v then (1 : ℚ) else 0) ≤ C u v := by
        change (if f e₀ u = v then (1 : ℚ) else 0) ≤
          ∑ e : E, if f e u = v then (1 : ℚ) else 0
        exact Finset.single_le_sum
          (f := fun e : E => if f e u = v then (1 : ℚ) else 0)
          (fun e _ => by split_ifs <;> norm_num) (Finset.mem_univ e₀)
      simp only [heq, ite_true] at hle
      linarith
  have hrow (u : L) : (∑ v, C u v) = (Fintype.card E : ℚ) := by
    dsimp [C]
    rw [Finset.sum_comm]
    simp
  have hcol (v : R) : (∑ u, C u v) = (Fintype.card E : ℚ) := by
    dsimp [C]
    rw [Finset.sum_comm]
    simp only [← Equiv.eq_symm_apply]
    simp
  refine ⟨fun u v => C u v / den, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact div_nonneg (hCnon u v) hden.le
  · intro u v
    rw [div_pos_iff_of_pos_right hden, hCpos]
  · intro u
    rw [← Finset.sum_div, hrow]
    dsimp [den]
    field_simp
  · intro v
    rw [← Finset.sum_div, hcol, ← hcard]
    dsimp [den]
    field_simp

end EqualSides

section UnequalSides

variable {A B : Type*} [Fintype A] [Fintype B]
variable (r : A → B → Prop) [DecidableRel r]

/-- Full-support rational uniform coupling from the actual two-sided
missing-degree bound. The two sides need not have the same size. -/
theorem exists_coupling_of_missing_bound (D : ℕ)
    (hA : 2 * D < Fintype.card A) (hB : 2 * D < Fintype.card B)
    (hrow : ∀ a : A, (Finset.univ.filter fun b => ¬r a b).card ≤ D)
    (hcol : ∀ b : B, (Finset.univ.filter fun a => ¬r a b).card ≤ D) :
    ∃ w : A → B → ℚ,
      (∀ a b, 0 ≤ w a b) ∧
      (∀ a b, 0 < w a b ↔ r a b) ∧
      (∀ a, ∑ b, w a b = (Fintype.card A : ℚ)⁻¹) ∧
      (∀ b, ∑ a, w a b = (Fintype.card B : ℚ)⁻¹) := by
  classical
  have hApos : 0 < Fintype.card A := by omega
  have hBpos : 0 < Fintype.card B := by omega
  have : Nonempty A := Fintype.card_pos_iff.mp hApos
  have : Nonempty B := Fintype.card_pos_iff.mp hBpos
  have hAq : 0 < (Fintype.card A : ℚ) := by exact_mod_cast hApos
  have hBq : 0 < (Fintype.card B : ℚ) := by exact_mod_cast hBpos
  let rc : (A × B) → (B × A) → Prop := fun u v => r u.1 v.1
  have hcard : Fintype.card (A × B) = Fintype.card (B × A) := by
    simp [Nat.mul_comm]
  have hrowCount (a : A) :
      (Finset.univ.filter (fun v : B × A => ¬r a v.1)).card =
        (Finset.univ.filter fun b : B => ¬r a b).card * Fintype.card A := by
    have hs : Finset.univ.filter (fun v : B × A => ¬r a v.1) =
        (Finset.univ.filter fun b : B => ¬r a b) ×ˢ (Finset.univ : Finset A) := by
      ext v
      simp
    rw [hs, Finset.card_product, Finset.card_univ]
  have hcolCount (b : B) :
      (Finset.univ.filter (fun u : A × B => ¬r u.1 b)).card =
        (Finset.univ.filter fun a : A => ¬r a b).card * Fintype.card B := by
    have hs : Finset.univ.filter (fun u : A × B => ¬r u.1 b) =
        (Finset.univ.filter fun a : A => ¬r a b) ×ˢ (Finset.univ : Finset B) := by
      ext u
      simp
    rw [hs, Finset.card_product, Finset.card_univ]
  have hhalf : HalfDense rc := by
    constructor
    · intro u
      change 2 * (Finset.univ.filter (fun v : B × A => ¬r u.1 v.1)).card <
        Fintype.card (B × A)
      rw [hrowCount, Fintype.card_prod]
      have hlt : 2 * (Finset.univ.filter fun b : B => ¬r u.1 b).card < Fintype.card B :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hrow u.1)) hB
      have hm := Nat.mul_lt_mul_of_pos_right hlt hApos
      simpa only [Nat.mul_assoc] using hm
    · intro v
      change 2 * (Finset.univ.filter (fun u : A × B => ¬r u.1 v.1)).card <
        Fintype.card (A × B)
      rw [hcolCount, Fintype.card_prod]
      have hlt : 2 * (Finset.univ.filter fun a : A => ¬r a v.1).card < Fintype.card A :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hcol v.1)) hA
      have hm := Nat.mul_lt_mul_of_pos_right hlt hBpos
      simpa only [Nat.mul_assoc] using hm
  obtain ⟨wc, hnon, hpositive, hleft, hright⟩ :=
    exists_coupling_equal_sides rc hcard hhalf
  let w : A → B → ℚ := fun a b => ∑ x : B, ∑ y : A, wc (a, x) (b, y)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro a b
    apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro y _
    exact hnon _ _
  · intro a b
    constructor
    · intro hp
      by_contra hab
      have hz (x : B) (y : A) : wc (a, x) (b, y) = 0 := by
        apply le_antisymm _ (hnon _ _)
        exact le_of_not_gt (fun hh => hab ((hpositive _ _).mp hh))
      have hwz : w a b = 0 := by simp [w, hz]
      rw [hwz] at hp
      exact (lt_irrefl 0 hp)
    · intro hab
      apply Finset.sum_pos
      · intro x _
        apply Finset.sum_pos
        · intro y _
          exact (hpositive _ _).mpr hab
        · exact Finset.univ_nonempty
      · exact Finset.univ_nonempty
  · intro a
    change (∑ b : B, ∑ x : B, ∑ y : A, wc (a, x) (b, y)) = _
    rw [Finset.sum_comm]
    have hi (x : B) : (∑ b : B, ∑ y : A, wc (a, x) (b, y)) =
        (Fintype.card (A × B) : ℚ)⁻¹ := by
      rw [← Fintype.sum_prod_type]
      exact hleft (a, x)
    simp_rw [hi]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_prod, Nat.cast_mul]
    field_simp
  · intro b
    change (∑ a : A, ∑ x : B, ∑ y : A, wc (a, x) (b, y)) = _
    calc
      (∑ a : A, ∑ x : B, ∑ y : A, wc (a, x) (b, y)) =
          ∑ a : A, ∑ y : A, ∑ x : B, wc (a, x) (b, y) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = ∑ y : A, ∑ a : A, ∑ x : B, wc (a, x) (b, y) := by
        rw [Finset.sum_comm]
      _ = ∑ y : A, (Fintype.card (B × A) : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Fintype.sum_prod_type (fun u : A × B => wc u (b, y))]
        exact hright (b, y)
      _ = (Fintype.card B : ℚ)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_prod, Nat.cast_mul]
        field_simp

end UnequalSides
end DLP.S2Coupling
