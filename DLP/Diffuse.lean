module
public import DLP.Incidence
@[expose] public section

/-!
# Diffuse regularization from a robust weighted-cover oracle

This is a finite incidence theorem, not a graph-density theorem.  The explicit
`RobustCoverOracle` hypothesis must be discharged by a genuine weighted-cover
result in the final application.  In particular, this file does not postulate
an oracle as an axiom and does not identify it with the DLP theorem.

At each step we exclude every column whose accumulated weight is at least one.
Exact row loads bound the number excluded at a row.  A new cover adds at most
one to each column, so the accumulated weight stays at most two.  Averaging
produces an upper bound of order `1/n`; a uniform baseline provides the lower
bound.  All statements keep the oracle as a visible hypothesis.
-/

noncomputable section

namespace DLP.Diffuse

open Finset Classical DLP.Incidence

universe u v

variable {E : Type u} {T : Type v} [Fintype T]

/-- A nonnegative exact cover of `b`, supported on the active columns `S`. -/
structure WeightedCover (inc : E → T → Prop) (b : E → ℝ)
    (S : Finset T) (w : T → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ w t
  supported : ∀ t, t ∉ S → w t = 0
  load_eq : ∀ e, load inc w e = b e

/-- Number of excluded columns incident with one row. -/
noncomputable def deletedCount (inc : E → T → Prop) (S : Finset T) (e : E) : ℕ := by
  classical
  exact (univ.filter (fun t => inc e t ∧ t ∉ S)).card

/-- Cover existence after arbitrary deletions with the specified per-row budget.

This is a contract supplied by a separate theorem, never an added axiom. -/
def RobustCoverOracle (inc : E → T → Prop) (b : E → ℝ) (R : ℝ) : Prop :=
  ∀ S : Finset T,
    (∀ e, (deletedCount inc S e : ℝ) ≤ R) →
    ∃ w : T → ℝ, WeightedCover inc b S w

/-- Extend a cover of the restricted incidence relation by zero outside `S`. -/
theorem weightedCover_of_restricted (inc : E → T → Prop) (b : E → ℝ)
    (S : Finset T) (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hload : ∀ e, load (fun e t => inc e t ∧ t ∈ S) w e = b e) :
    WeightedCover inc b S (fun t => if t ∈ S then w t else 0) := by
  classical
  constructor
  · intro t
    by_cases ht : t ∈ S <;> simp [ht, hw t]
  · intro t ht
    simp [ht]
  · intro e
    rw [← hload e]
    unfold load
    apply Finset.sum_congr rfl
    intro t _
    by_cases hi : inc e t <;> by_cases hs : t ∈ S <;> simp [hi, hs]

/-- A restricted-family existence theorem supplies the explicit oracle contract. -/
theorem oracle_of_restricted_covers (inc : E → T → Prop) (b : E → ℝ) (R : ℝ)
    (hcovers : ∀ S : Finset T,
      (∀ e, (deletedCount inc S e : ℝ) ≤ R) →
      ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧
        ∀ e, load (fun e t => inc e t ∧ t ∈ S) w e = b e) :
    RobustCoverOracle inc b R := by
  classical
  intro S hS
  obtain ⟨w, hw, hload⟩ := hcovers S hS
  exact ⟨_, weightedCover_of_restricted inc b S w hw hload⟩

/-- Columns not yet saturated at threshold one. -/
noncomputable def active (W : T → ℝ) : Finset T := by
  classical
  exact univ.filter (fun t => W t < 1)

theorem WeightedCover.le_one {inc : E → T → Prop} {b : E → ℝ}
    {S : Finset T} {w : T → ℝ} (hw : WeightedCover inc b S w)
    (hcol : ∀ t, ∃ e, inc e t) (hb : ∀ e, b e ≤ 1) (t : T) :
    w t ≤ 1 := by
  obtain ⟨e, het⟩ := hcol t
  exact (single_le_load inc w hw.nonneg het).trans ((hw.load_eq e).le.trans (hb e))

theorem deletedCount_active_le_load (inc : E → T → Prop) (W : T → ℝ)
    (hW : ∀ t, 0 ≤ W t) (e : E) :
    (deletedCount inc (active W) e : ℝ) ≤ load inc W e := by
  classical
  let B : Finset T := univ.filter (fun t => inc e t ∧ t ∉ active W)
  let A : Finset T := univ.filter (fun t => inc e t)
  have hBA : B ⊆ A := by
    intro t ht
    exact mem_filter.mpr ⟨mem_univ t, (mem_filter.mp ht).2.1⟩
  have hBW : ∀ t ∈ B, 1 ≤ W t := by
    intro t ht
    have hnot : t ∉ active W := (mem_filter.mp ht).2.2
    have : ¬ W t < 1 := by simpa [active] using hnot
    exact le_of_not_gt this
  calc
    (deletedCount inc (active W) e : ℝ) = ∑ _t ∈ B, (1 : ℝ) := by
      simp [deletedCount, B]
    _ ≤ ∑ t ∈ B, W t := Finset.sum_le_sum hBW
    _ ≤ ∑ t ∈ A, W t :=
      Finset.sum_le_sum_of_subset_of_nonneg hBA (fun t _ _ => hW t)
    _ = load inc W e := by
      rw [load_eq_sum_filter]

/-- `k` cover rounds with per-row deletion budget at least `k`. -/
theorem exists_accumulation (inc : E → T → Prop) (b : E → ℝ) (R : ℝ)
    (hcol : ∀ t, ∃ e, inc e t) (hb : ∀ e, b e ≤ 1)
    (oracle : RobustCoverOracle inc b R)
    (k : ℕ) (hkR : (k : ℝ) ≤ R) :
    ∃ W : T → ℝ,
      (∀ t, 0 ≤ W t ∧ W t ≤ 2) ∧
      (∀ e, load inc W e = (k : ℝ) * b e) := by
  classical
  have hstep : ∀ j : ℕ, j ≤ k →
      ∃ W : T → ℝ,
        (∀ t, 0 ≤ W t ∧ W t ≤ 2) ∧
        (∀ e, load inc W e = (j : ℝ) * b e) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro t
        norm_num
      · intro e
        simp
    | succ j ih =>
      intro hj
      obtain ⟨W, hW, hload⟩ := ih (Nat.le_of_succ_le hj)
      have hbudget : ∀ e, (deletedCount inc (active W) e : ℝ) ≤ R := by
        intro e
        have hjk : (j : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Nat.le_of_succ_le hj
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        calc
          (deletedCount inc (active W) e : ℝ) ≤ load inc W e :=
            deletedCount_active_le_load inc W (fun t => (hW t).1) e
          _ = (j : ℝ) * b e := hload e
          _ ≤ (j : ℝ) := by nlinarith [hb e]
          _ ≤ R := hjk.trans hkR
      obtain ⟨w, hw⟩ := oracle (active W) hbudget
      refine ⟨fun t => W t + w t, ?_, ?_⟩
      · intro t
        constructor
        · exact add_nonneg (hW t).1 (hw.nonneg t)
        · by_cases ht : W t < 1
          · have hwt := hw.le_one hcol hb t
            linarith
          · have hzero : w t = 0 := hw.supported t (by simp [active, ht])
            simpa [hzero] using (hW t).2
      · intro e
        rw [load_add, hload, hw.load_eq]
        push_cast
        ring
  exact hstep k le_rfl

/-- An exact bounded cover obtained by averaging the accumulation. -/
theorem exists_bounded_cover (inc : E → T → Prop) (b : E → ℝ) (R : ℝ)
    (hcol : ∀ t, ∃ e, inc e t) (hb : ∀ e, b e ≤ 1)
    (oracle : RobustCoverOracle inc b R)
    (k : ℕ) (hk : 0 < k) (hkR : (k : ℝ) ≤ R) :
    ∃ w : T → ℝ,
      (∀ t, 0 ≤ w t ∧ w t ≤ 2 / (k : ℝ)) ∧
      (∀ e, load inc w e = b e) := by
  obtain ⟨W, hW, hload⟩ := exists_accumulation inc b R hcol hb oracle k hkR
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun t => W t / (k : ℝ), ?_, ?_⟩
  · intro t
    exact ⟨div_nonneg (hW t).1 hkpos.le,
      div_le_div_of_nonneg_right (hW t).2 hkpos.le⟩
  · intro e
    rw [load_div, hload]
    field_simp [hkpos.ne']

/-- Residual row demand after placing constant weight `c/n` on every column. -/
def residualDemand (inc : E → T → Prop) (n : ℕ) (c : ℝ) (e : E) : ℝ :=
  1 - (c / (n : ℝ)) * (degree inc e : ℝ)

theorem residualDemand_le_one (inc : E → T → Prop) (n : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (e : E) : residualDemand inc n c e ≤ 1 := by
  have hterm : 0 ≤ (c / (n : ℝ)) * (degree inc e : ℝ) := by positivity
  unfold residualDemand
  linarith

theorem residualDemand_nonneg (inc : E → T → Prop) (n : ℕ) (c : ℝ)
    (hn : 0 < n) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hdegree : ∀ e, degree inc e ≤ n) (e : E) :
    0 ≤ residualDemand inc n c e := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdeg : (degree inc e : ℝ) ≤ n := by exact_mod_cast hdegree e
  have hprod : (c / (n : ℝ)) * (degree inc e : ℝ) ≤ c := by
    calc
      (c / (n : ℝ)) * (degree inc e : ℝ) ≤ (c / (n : ℝ)) * n :=
        mul_le_mul_of_nonneg_left hdeg (div_nonneg hc hnpos.le)
      _ = c := div_mul_cancel₀ c hnpos.ne'
  unfold residualDemand
  linarith

/-- The residual demand lies in the radius-`c` box around the all-ones demand. -/
theorem residualDemand_close (inc : E → T → Prop) (n : ℕ) (c : ℝ)
    (hn : 0 < n) (hc : 0 ≤ c) (hdegree : ∀ e, degree inc e ≤ n) (e : E) :
    |residualDemand inc n c e - 1| ≤ c := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdeg : (degree inc e : ℝ) ≤ n := by exact_mod_cast hdegree e
  have hp : 0 ≤ (c / (n : ℝ)) * (degree inc e : ℝ) := by positivity
  have hprod : (c / (n : ℝ)) * (degree inc e : ℝ) ≤ c := by
    calc
      (c / (n : ℝ)) * (degree inc e : ℝ) ≤ (c / (n : ℝ)) * n :=
        mul_le_mul_of_nonneg_left hdeg (div_nonneg hc hnpos.le)
      _ = c := div_mul_cancel₀ c hnpos.ne'
  have hid : residualDemand inc n c e - 1 =
      -((c / (n : ℝ)) * (degree inc e : ℝ)) := by
    unfold residualDemand
    ring
  rw [hid, abs_neg, abs_of_nonneg hp]
  exact hprod

/-- Diffuse regularization, with constants left explicit for reuse. -/
theorem exists_diffuse_cover (inc : E → T → Prop) (n : ℕ) (c r C : ℝ)
    (hn : 0 < n) (hc : 0 ≤ c) (hr : 0 < r) (hC : 0 < C)
    (hsize : 2 ≤ r * n) (hlower : 1 / C ≤ c) (hupper : c + 4 / r ≤ C)
    (hcol : ∀ t, ∃ e, inc e t)
    (oracle : RobustCoverOracle inc (residualDemand inc n c) (r * n)) :
    ∃ μ : T → ℝ,
      (∀ t, 1 / (C * n) ≤ μ t ∧ μ t ≤ C / n) ∧
      (∀ e, load inc μ e = 1) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hRpos : 0 < r * n := mul_pos hr hnpos
  let k : ℕ := ⌊r * (n : ℝ)⌋₊
  have hk : 0 < k := by
    apply Nat.floor_pos.mpr
    linarith
  have hkR : (k : ℝ) ≤ r * n := Nat.floor_le hRpos.le
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfloor : r * (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhalf : r * (n : ℝ) / 2 ≤ (k : ℝ) := by linarith
  obtain ⟨w, hw, hload⟩ := exists_bounded_cover inc (residualDemand inc n c)
    (r * n) hcol (residualDemand_le_one inc n c hc) oracle k hk hkR
  have hcap : 2 / (k : ℝ) ≤ 4 / (r * n) := by
    apply (div_le_div_iff₀ hkpos hRpos).mpr
    nlinarith
  refine ⟨fun t => c / (n : ℝ) + w t, ?_, ?_⟩
  · intro t
    constructor
    · calc
        1 / (C * n) = (1 / C) / n := by rw [div_div]
        _ ≤ c / n := div_le_div_of_nonneg_right hlower hnpos.le
        _ ≤ c / n + w t := le_add_of_nonneg_right (hw t).1
    · calc
        c / (n : ℝ) + w t ≤ c / n + 2 / (k : ℝ) := by
          linarith [(hw t).2]
        _ ≤ c / n + 4 / (r * n) := by linarith
        _ = (c + 4 / r) / n := by field_simp [hr.ne', hnpos.ne']
        _ ≤ C / n := div_le_div_of_nonneg_right hupper hnpos.le
  · intro e
    rw [load_add, load_const, hload]
    unfold residualDemand
    ring

/-- Baseline chosen for the DLP weighted robustness margin. -/
def baseline (σ : ℝ) : ℝ := 21 * σ / (400 + 21 * σ)

/-- Half of the missing-codegree budget supplied by the DLP domain margin. -/
def deletionRate (σ : ℝ) : ℝ := 27 * σ / 200

/-- A convenient common upper/lower diffusion constant. -/
def diffusionConstant (σ : ℝ) : ℝ := 32 / σ

theorem baseline_nonneg {σ : ℝ} (hσ : 0 < σ) : 0 ≤ baseline σ := by
  unfold baseline
  positivity

theorem baseline_le_one {σ : ℝ} (hσ : 0 < σ) : baseline σ ≤ 1 := by
  unfold baseline
  apply (div_le_one (by positivity : 0 < 400 + 21 * σ)).mpr
  linarith

theorem baseline_lower {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    1 / diffusionConstant σ ≤ baseline σ := by
  have hsq : σ * σ ≤ σ := by
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hσ1)]
  have hmain : σ / 32 ≤ 21 * σ / (400 + 21 * σ) := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 32)
      (by positivity : 0 < 400 + 21 * σ)).mpr
    nlinarith
  simpa [diffusionConstant, baseline, one_div_div] using hmain

theorem regularization_upper {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    baseline σ + 4 / deletionRate σ ≤ diffusionConstant σ := by
  have hc := baseline_le_one hσ
  have hid : (1 + 4 / deletionRate σ) * σ = σ + (800 : ℝ) / 27 := by
    unfold deletionRate
    field_simp [hσ.ne']
    ring
  have hbound : 1 + 4 / deletionRate σ ≤ 32 / σ := by
    apply (le_div_iff₀ hσ).mpr
    rw [hid]
    linarith
  change baseline σ + 4 / deletionRate σ ≤ 32 / σ
  linarith

/-- The quantitative `32/σ` regularization theorem.

The robust weighted-cover premise remains explicit. A graph theorem using this
result must prove that premise from its density assumptions. -/
theorem exists_diffuse_cover_32 (inc : E → T → Prop) (n : ℕ) (σ : ℝ)
    (hn : 0 < n) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hsize : 2 ≤ deletionRate σ * n)
    (hcol : ∀ t, ∃ e, inc e t)
    (oracle : RobustCoverOracle inc (residualDemand inc n (baseline σ))
      (deletionRate σ * n)) :
    ∃ μ : T → ℝ,
      (∀ t, 1 / (diffusionConstant σ * n) ≤ μ t ∧
        μ t ≤ diffusionConstant σ / n) ∧
      (∀ e, load inc μ e = 1) := by
  apply exists_diffuse_cover inc n (baseline σ) (deletionRate σ) (diffusionConstant σ)
    hn (baseline_nonneg hσ)
    (by unfold deletionRate; positivity)
    (by unfold diffusionConstant; positivity)
    hsize (baseline_lower hσ hσ1) (regularization_upper hσ hσ1) hcol oracle

/-- The fixed-margin specialization used above the `3/4` codegree threshold.

At domain margin `1/27`, the baseline is `7/3607`, the deletion budget is
`n/200`, and `n ≥ 400` suffices for the averaging-round size condition. -/
theorem exists_diffuse_cover_864 (inc : E → T → Prop) (n : ℕ)
    (hn : 400 ≤ n) (hcol : ∀ t, ∃ e, inc e t)
    (oracle : RobustCoverOracle inc (residualDemand inc n (7 / 3607))
      ((n : ℝ) / 200)) :
    ∃ μ : T → ℝ,
      (∀ t, 1 / (864 * n) ≤ μ t ∧ μ t ≤ 864 / n) ∧
      (∀ e, load inc μ e = 1) := by
  have hnpos : 0 < n := by omega
  have hsize : 2 ≤ deletionRate (1 / 27) * (n : ℝ) := by
    have hncast : (400 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num [deletionRate]
    nlinarith
  have horacle : RobustCoverOracle inc
      (residualDemand inc n (baseline (1 / 27)))
      (deletionRate (1 / 27) * (n : ℝ)) := by
    have hbase : baseline (1 / 27) = 7 / 3607 := by norm_num [baseline]
    have hrate : deletionRate (1 / 27) = 1 / 200 := by norm_num [deletionRate]
    rw [hbase, hrate]
    simpa [div_eq_mul_inv, mul_comm] using oracle
  have hresult := exists_diffuse_cover_32 inc n (1 / 27) hnpos
    (by norm_num) (by norm_num) hsize hcol horacle
  have hconst : diffusionConstant (1 / 27) = 864 := by norm_num [diffusionConstant]
  rw [hconst] at hresult
  exact hresult

#print axioms exists_diffuse_cover_32
#print axioms exists_diffuse_cover_864

end DLP.Diffuse
