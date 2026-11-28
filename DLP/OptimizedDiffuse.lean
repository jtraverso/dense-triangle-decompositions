/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.Regularity
public import DLP.TypedHost

@[expose] public section

/-!
# Optimized finite diffuse regularization

Two avoidable losses in the original averaging proof are removed here.  We
saturate at an arbitrary positive threshold `A` and use
`floor (A * R) + 1` rounds: the oracle is queried only before each round, so
only the preceding round count must fit in the deletion budget.  The upper
constant is therefore `(1 + 1/A)/r`, without a lower bound on `r*n`.

An explicit rational split of the DLP slack then gives `14/σ` in place of
`32/σ`.  At complete hosts of order at least 400 this supplies an absolute
seed constant 214 in place of 864; above order 26850 the constant is 180.  All cover oracles are discharged at the
density endpoints.
-/

noncomputable section

open Finset Classical

namespace DLP.Diffuse

universe u v
variable {E : Type u} {T : Type v} [Fintype T]

/-- Columns below the chosen saturation threshold. -/
def activeAt (A : ℝ) (W : T → ℝ) : Finset T :=
  univ.filter (fun t => W t < A)

lemma deletedCount_activeAt_mul_le_load (inc : E → T → Prop) (A : ℝ)
    (W : T → ℝ) (hW : ∀ t, 0 ≤ W t) (e : E) :
    (deletedCount inc (activeAt A W) e : ℝ) * A ≤ Incidence.load inc W e := by
  let B : Finset T := univ.filter (fun t => inc e t ∧ t ∉ activeAt A W)
  let S : Finset T := univ.filter (fun t => inc e t)
  have hBS : B ⊆ S := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ t, (mem_filter.mp ht).2.1⟩
  have hBW : ∀ t ∈ B, A ≤ W t := by
    intro t ht
    have hnot : t ∉ activeAt A W := (mem_filter.mp ht).2.2
    exact le_of_not_gt (by simpa [activeAt] using hnot)
  calc
    (deletedCount inc (activeAt A W) e : ℝ) * A = ∑ _t ∈ B, A := by
      simp [deletedCount, B]
    _ ≤ ∑ t ∈ B, W t := Finset.sum_le_sum hBW
    _ ≤ ∑ t ∈ S, W t :=
      Finset.sum_le_sum_of_subset_of_nonneg hBS (fun t _ _ => hW t)
    _ = Incidence.load inc W e := by rw [Incidence.load_eq_sum_filter]

/-- The budget is needed before the last round, rather than after it. -/
theorem exists_accumulation_at (inc : E → T → Prop) (b : E → ℝ) (R A : ℝ)
    (hA : 0 < A) (hcol : ∀ t, ∃ e, inc e t) (hb : ∀ e, b e ≤ 1)
    (oracle : RobustCoverOracle inc b R)
    (k : ℕ) (hkR : (k : ℝ) - 1 ≤ A * R) :
    ∃ W : T → ℝ,
      (∀ t, 0 ≤ W t ∧ W t ≤ A + 1) ∧
      (∀ e, Incidence.load inc W e = (k : ℝ) * b e) := by
  have hstep : ∀ j : ℕ, j ≤ k →
      ∃ W : T → ℝ,
        (∀ t, 0 ≤ W t ∧ W t ≤ A + 1) ∧
        (∀ e, Incidence.load inc W e = (j : ℝ) * b e) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro t
        constructor <;> linarith
      · intro e
        simp
    | succ j ih =>
      intro hj
      obtain ⟨W, hW, hload⟩ := ih (Nat.le_of_succ_le hj)
      have hbudget : ∀ e, (deletedCount inc (activeAt A W) e : ℝ) ≤ R := by
        intro e
        have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hcount := deletedCount_activeAt_mul_le_load inc A W
          (fun t => (hW t).1) e
        rw [hload] at hcount
        have hb' : (j : ℝ) * b e ≤ j := by nlinarith [hb e]
        nlinarith
      obtain ⟨w, hw⟩ := oracle (activeAt A W) hbudget
      refine ⟨fun t => W t + w t, ?_, ?_⟩
      · intro t
        constructor
        · exact add_nonneg (hW t).1 (hw.nonneg t)
        · by_cases ht : W t < A
          · have hwt := hw.le_one hcol hb t
            linarith
          · have hzero : w t = 0 := hw.supported t (by simp [activeAt, ht])
            simpa [hzero] using (hW t).2
      · intro e
        rw [Incidence.load_add, hload, hw.load_eq]
        push_cast
        ring
  exact hstep k le_rfl

/-- Arbitrary saturation gives the exact coefficient `(A+1)/(A*R)`. -/
theorem exists_bounded_cover_at (inc : E → T → Prop) (b : E → ℝ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 < A)
    (hcol : ∀ t, ∃ e, inc e t) (hb : ∀ e, b e ≤ 1)
    (oracle : RobustCoverOracle inc b R) :
    ∃ w : T → ℝ,
      (∀ t, 0 ≤ w t ∧ w t ≤ (A + 1) / (A * R)) ∧
      (∀ e, Incidence.load inc w e = b e) := by
  let k : ℕ := ⌊A * R⌋₊ + 1
  have hAR : 0 < A * R := mul_pos hA hR
  have hk : 0 < k := by dsimp [k]; omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkR : (k : ℝ) - 1 ≤ A * R := by
    simpa [k] using Nat.floor_le hAR.le
  have hfloor : A * R < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one (A * R)
  obtain ⟨W, hW, hload⟩ := exists_accumulation_at inc b R A hA hcol hb oracle k hkR
  have hcap : (A + 1) / (k : ℝ) ≤ (A + 1) / (A * R) :=
    div_le_div_of_nonneg_left (by linarith) hAR hfloor.le
  refine ⟨fun t => W t / (k : ℝ), ?_, ?_⟩
  · intro t
    exact ⟨div_nonneg (hW t).1 hkpos.le,
      (div_le_div_of_nonneg_right (hW t).2 hkpos.le).trans hcap⟩
  · intro e
    rw [Incidence.load_div, hload]
    field_simp [hkpos.ne']

/-- A general regularization theorem without a minimum averaging size. -/
theorem exists_diffuse_cover_at (inc : E → T → Prop) (n : ℕ) (c r C A : ℝ)
    (hn : 0 < n) (hc : 0 ≤ c) (hr : 0 < r) (hA : 0 < A)
    (hlower : 1 / C ≤ c) (hupper : c + (A + 1) / (A * r) ≤ C)
    (hcol : ∀ t, ∃ e, inc e t)
    (oracle : RobustCoverOracle inc (residualDemand inc n c) (r * n)) :
    ∃ μ : T → ℝ,
      (∀ t, 1 / (C * n) ≤ μ t ∧ μ t ≤ C / n) ∧
      (∀ e, Incidence.load inc μ e = 1) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨w, hw, hload⟩ := exists_bounded_cover_at inc (residualDemand inc n c)
    (r * n) A (mul_pos hr hnpos) hA hcol (residualDemand_le_one inc n c hc) oracle
  refine ⟨fun t => c / (n : ℝ) + w t, ?_, ?_⟩
  · intro t
    constructor
    · calc
        1 / (C * n) = (1 / C) / n := by rw [div_div]
        _ ≤ c / n := div_le_div_of_nonneg_right hlower hnpos.le
        _ ≤ c / n + w t := le_add_of_nonneg_right (hw t).1
    · calc
        c / (n : ℝ) + w t ≤ c / n + (A + 1) / (A * (r * n)) := by
          linarith [(hw t).2]
        _ = (c + (A + 1) / (A * r)) / n := by
          field_simp [hA.ne', hr.ne', hnpos.ne']
        _ ≤ C / n := div_le_div_of_nonneg_right hupper hnpos.le
  · intro e
    rw [Incidence.load_add, Incidence.load_const, hload]
    unfold residualDemand
    ring

/-- Robustness budget after reserving `4/15` of the original density slack. -/
def optimizedBaseline (σ : ℝ) : ℝ := 77 * σ / (1000 + 77 * σ)

/-- Deletion budget corresponding to `4/15` of the original density slack. -/
def optimizedRate (σ : ℝ) : ℝ := 9 * σ / 125

lemma optimizedBaseline_nonneg {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ optimizedBaseline σ := by unfold optimizedBaseline; positivity

lemma optimizedBaseline_le_three_fortieths {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    optimizedBaseline σ ≤ 3 / 40 := by
  unfold optimizedBaseline
  apply (div_le_iff₀ (by positivity : 0 < 1000 + 77 * σ)).mpr
  nlinarith

lemma optimizedBaseline_lower {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    1 / (14 / σ) ≤ optimizedBaseline σ := by
  have hsq : σ * σ ≤ σ := by
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hσ1)]
  have hmain : σ / 14 ≤ 77 * σ / (1000 + 77 * σ) := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 14)
      (by positivity : 0 < 1000 + 77 * σ)).mpr
    nlinarith
  simpa [optimizedBaseline, one_div_div] using hmain

lemma optimized_regularization_upper {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    optimizedBaseline σ + (400 + 1) / (400 * optimizedRate σ) ≤ 14 / σ := by
  have hc := optimizedBaseline_le_three_fortieths hσ hσ1
  have hmul : optimizedBaseline σ * σ ≤ 3 / 40 := by
    have h := mul_le_mul_of_nonneg_right hc hσ.le
    nlinarith
  have hid : (optimizedBaseline σ + (400 + 1) / (400 * optimizedRate σ)) * σ =
      optimizedBaseline σ * σ + 2005 / 144 := by
    unfold optimizedRate
    field_simp [hσ.ne']
    ring
  apply (le_div_iff₀ hσ).mpr
  rw [hid]
  linarith

/-- Uniform `14/σ` regularization, retaining the cover oracle as an explicit premise. -/
theorem exists_diffuse_cover_14 (inc : E → T → Prop) (n : ℕ) (σ : ℝ)
    (hn : 0 < n) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hcol : ∀ t, ∃ e, inc e t)
    (oracle : RobustCoverOracle inc (residualDemand inc n (optimizedBaseline σ))
      (optimizedRate σ * n)) :
    ∃ μ : T → ℝ,
      (∀ t, 1 / ((14 / σ) * n) ≤ μ t ∧ μ t ≤ (14 / σ) / n) ∧
      (∀ e, Incidence.load inc μ e = 1) := by
  exact exists_diffuse_cover_at inc n (optimizedBaseline σ) (optimizedRate σ)
    (14 / σ) 400 hn (optimizedBaseline_nonneg hσ)
    (by unfold optimizedRate; positivity) (by norm_num)
    (optimizedBaseline_lower hσ hσ1) (optimized_regularization_upper hσ hσ1) hcol oracle

end DLP.Diffuse

namespace DLP.ComplexIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Arbitrary rational allocations of the deletion and demand budgets may be
searched externally; this theorem checks their exact hypotheses. -/
theorem density_supplies_allocated_oracle (C : Complex V) {d₁ d₂ c r s : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s) (hn : 0 < Fintype.card V)
    (hregion : d₁ / (21 / 100) + (d₂ + r) / (27 / 100) ≤ 1 - s)
    (hbox : c ≤ 21 * s / (200 + 21 * s)) :
    Diffuse.RobustCoverOracle (incidence C)
      (Diffuse.residualDemand (incidence C) (Fintype.card V) c)
      (r * (Fintype.card V : ℝ)) := by
  intro S hS
  have hd' : (restrict C S).Dense d₁ (d₂ + r) := dense_restrict C hd S hS
  let b := baselineDemand C c
  have hb : ∀ u v, (restrict C S).graph.Adj u v →
      |b s(u, v) - 1| ≤ 21 * s / (200 + 21 * s) := by
    intro u v huv
    let e : Edge C := ⟨(u, v), huv⟩
    change |baselineDemand C c s(e.val.1, e.val.2) - 1| ≤ _
    rw [baselineDemand_edge]
    exact (Diffuse.residualDemand_close (incidence C) (Fintype.card V)
      c hn hc (degree_le_card C) e).trans hbox
  obtain ⟨w, hw, hsupp, hload⟩ := exists_robust_fractional_weights (restrict C S)
    hd' hd₁ (add_nonneg hd₂ hr) hs hregion b hb
  refine ⟨fun t => w t.val, ⟨fun t => hw t.val, ?_, ?_⟩⟩
  · intro t ht
    apply hsupp
    simpa only [mem_restrict_face] using ht
  · intro e
    rw [load_restrict_weights C S w hsupp e, hload e.val.1 e.val.2 e.property]
    exact baselineDemand_edge C c e

/-- The optimized restricted-cover oracle is proved from the DLP density hypotheses. -/
theorem density_supplies_optimized_oracle (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hn : 0 < Fintype.card V)
    (hregion : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1 - σ) :
    Diffuse.RobustCoverOracle (incidence C)
      (Diffuse.residualDemand (incidence C) (Fintype.card V) (Diffuse.optimizedBaseline σ))
      (Diffuse.optimizedRate σ * (Fintype.card V : ℝ)) := by
  apply density_supplies_allocated_oracle C hd hd₁ hd₂
    (Diffuse.optimizedBaseline_nonneg hσ)
    (by unfold Diffuse.optimizedRate; positivity)
    (show 0 ≤ 11 * σ / 15 by positivity) hn
  · unfold Diffuse.optimizedRate
    nlinarith
  · unfold Diffuse.optimizedBaseline
    have hid : 21 * (11 * σ / 15) / (200 + 21 * (11 * σ / 15)) =
        77 * σ / (1000 + 77 * σ) := by field_simp; ring
    rw [hid]


end DLP.ComplexIncidence

namespace DLP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An exact diffuse cover with constant `14/σ`, for every positive order. -/
theorem exists_diffuse_fractional_weights_14 (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1 - σ) :
    ∃ μ : Finset V → ℝ,
      (∀ t, 0 ≤ μ t) ∧
      (∀ t, t ∉ C.faces → μ t = 0) ∧
      (∀ t ∈ C.faces, 1 / ((14 / σ) * Fintype.card V) ≤ μ t ∧
        μ t ≤ (14 / σ) / Fintype.card V) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, μ t = 1 := by
  obtain ⟨μ, hμ, he⟩ := Diffuse.exists_diffuse_cover_14
    (ComplexIncidence.incidence C) (Fintype.card V) σ hn hσ hσ1
    (ComplexIncidence.column_nonempty C)
    (ComplexIncidence.density_supplies_optimized_oracle C hd hd₁ hd₂ hσ hn hregion)
  refine ⟨ComplexIncidence.extendWeight C μ, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ C.faces
    · have htlo := (hμ ⟨t, ht⟩).1
      have hnonneg : 0 ≤ 1 / ((14 / σ) * (Fintype.card V : ℝ)) := by positivity
      simpa [ComplexIncidence.extendWeight, ht] using hnonneg.trans htlo
    · simp [ComplexIncidence.extendWeight, ht]
  · intro t ht
    simp [ComplexIncidence.extendWeight, ht]
  · intro t ht
    simpa [ComplexIncidence.extendWeight, ht] using hμ ⟨t, ht⟩
  · intro u v huv
    let e : ComplexIncidence.Edge C := ⟨(u, v), huv⟩
    have he' := he e
    rw [ComplexIncidence.load_eq_sum_faces_extend] at he'
    exact he'

end DLP

namespace DLP.TypedHost

variable {V I : Type*} [Fintype V]

/-- A complete graph can use any deficit that covers its missing diagonal. -/
theorem dense_of_diagonal_budget (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε d₁ : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hdiagonal : 1 ≤ d₁ * (Fintype.card V : ℝ)) :
    (complex H F).Dense d₁ (1 / 4) := by
  constructor
  · intro u
    have hd := complete_degree_add_one H F hcomplete u
    change (1 - d₁) * (Fintype.card V : ℝ) ≤ _
    nlinarith
  · intro u v huv
    have hlink := hcodeg u v huv.ne
    have he := (complex H F).missing_card_add_link u v
    have he' : (((complex H F).missing u v).card : ℝ) +
        ((complex H F).link u v).card = ((complex H F).common u v).card := by
      exact_mod_cast he
    have hcommon : (((complex H F).common u v).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Finset.card_le_univ ((complex H F).common u v)
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    change _ ≤ (1 / 4 : ℝ) * (Fintype.card V : ℝ)
    nlinarith

/-- Convert an explicit residual-cover oracle to the original typed seed format. -/
theorem exists_diffuseSeed_of_residual_oracle (H : TypedTriangle.Host V I)
    (F : Set (Multiset I)) {c r κ A : ℝ}
    (hn : 0 < Fintype.card V) (hc : 0 ≤ c) (hr : 0 < r) (hA : 0 < A)
    (hlower : 1 / κ ≤ c) (hupper : c + (A + 1) / (A * r) ≤ κ)
    (oracle : Diffuse.RobustCoverOracle (ComplexIncidence.incidence (complex H F))
      (Diffuse.residualDemand (ComplexIncidence.incidence (complex H F))
        (Fintype.card V) c) (r * (Fintype.card V : ℝ))) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F κ μ := by
  obtain ⟨μ, hμ, he⟩ := Diffuse.exists_diffuse_cover_at
    (ComplexIncidence.incidence (complex H F)) (Fintype.card V) c r κ A
    hn hc hr hA hlower hupper (ComplexIncidence.column_nonempty (complex H F)) oracle
  refine ⟨ComplexIncidence.extendWeight (complex H F) μ,
    diffuseSeed_of_weights H F κ _ ?_ ?_⟩
  · intro t ht
    simpa [ComplexIncidence.extendWeight, ht] using hμ ⟨t, ht⟩
  · intro u v huv
    let e : ComplexIncidence.Edge (complex H F) := ⟨(u, v), huv⟩
    have he' := he e
    rw [ComplexIncidence.load_eq_sum_faces_extend] at he'
    exact he'

/-- A reusable exact arithmetic interface for externally optimized seed constants. -/
theorem exists_diffuseSeed_allocated (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε d₁ c r s κ A : ℝ}
    (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : 0 < Fintype.card V) (hd₁ : 0 ≤ d₁)
    (hdiagonal : 1 ≤ d₁ * (Fintype.card V : ℝ))
    (hc : 0 ≤ c) (hr : 0 < r) (hs : 0 ≤ s) (hA : 0 < A)
    (hregion : d₁ / (21 / 100) + (1 / 4 + r) / (27 / 100) ≤ 1 - s)
    (hbox : c ≤ 21 * s / (200 + 21 * s))
    (hlower : 1 / κ ≤ c) (hupper : c + (A + 1) / (A * r) ≤ κ) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F κ μ := by
  have hd := dense_of_diagonal_budget H F hcomplete hε hcodeg hdiagonal
  have horacle := ComplexIncidence.density_supplies_allocated_oracle (complex H F)
    hd hd₁ (by norm_num) hc hr.le hs hn hregion hbox
  exact exists_diffuseSeed_of_residual_oracle H F hn hc hr hA hlower hupper horacle

/-- Complete hosts of order 400 already allow the better graph deficit `1/400`. -/
theorem dense_fixed_400 (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hsize : (400 : ℝ) ≤ Fintype.card V) :
    (complex H F).Dense (1 / 400) (1 / 4) := by
  constructor
  · intro u
    have hd := complete_degree_add_one H F hcomplete u
    change (1 - (1 / 400 : ℝ)) * (Fintype.card V : ℝ) ≤ _
    nlinarith
  · exact (dense_fixed H F hcomplete hε hcodeg (by linarith)).2

/-- An exact rational budget improves the constant to 214 at the same order 400. -/
theorem exists_diffuseSeed_214 (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : (400 : ℝ) ≤ Fintype.card V) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F 214 μ := by
  have hn' : 0 < Fintype.card V := by
    have hp : (0 : ℝ) < Fintype.card V := by linarith
    exact_mod_cast hp
  apply exists_diffuseSeed_allocated H F hcomplete
    (d₁ := 1 / 400) (c := 1 / 214) (r := 1 / 213) (s := 200 / 4473) (A := 400)
    hε hcodeg hn' (by norm_num) (by nlinarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The asymptotic seed constant 180 is available with the explicit order 26850.
The density and robust-demand budget sum to exactly one. -/
theorem exists_diffuseSeed_180 (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : (26850 : ℝ) ≤ Fintype.card V) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F 180 μ := by
  have hn' : 0 < Fintype.card V := by
    have hp : (0 : ℝ) < Fintype.card V := by linarith
    exact_mod_cast hp
  apply exists_diffuseSeed_allocated H F hcomplete
    (d₁ := 1 / 26850) (c := 1 / 180) (r := 1 / 179) (s := 200 / 3759) (A := 400)
    hε hcodeg hn' (by norm_num) (by nlinarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DLP.TypedHost

#print axioms DLP.Diffuse.exists_diffuse_cover_at
#print axioms DLP.exists_diffuse_fractional_weights_14
#print axioms DLP.TypedHost.exists_diffuseSeed_214
#print axioms DLP.TypedHost.exists_diffuseSeed_180
