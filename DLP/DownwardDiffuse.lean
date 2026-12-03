/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.OptimizedDiffuse
public import DLP.OneSidedRobust

@[expose] public section

/-!
# Diffusion with one-sided residual demands

Residual demands lie below one.  Applying the larger one-sided demand radius
improves the uniform diffusion constant to `73/(8*σ)`.  Exact LP allocations
also give seed constants 137, 116 and 115 with explicit order bounds.  The LP
search is advisory; the rational inequalities and all existence endpoints are
checked here in Lean.
-/

noncomputable section

open Finset Classical

namespace DLP.ComplexIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A one-sided allocation exploits the sign of the residual perturbation. -/
theorem density_supplies_downward_oracle (C : Complex V) {d₁ d₂ c r s : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s) (hn : 0 < Fintype.card V)
    (hregion : d₁ / (21 / 100) + (d₂ + r) / (27 / 100) ≤ 1 - s)
    (hbox : c ≤ 21 * s / (100 + 21 * s)) :
    Diffuse.RobustCoverOracle (incidence C)
      (Diffuse.residualDemand (incidence C) (Fintype.card V) c)
      (r * (Fintype.card V : ℝ)) := by
  intro S hS
  have hd' : (restrict C S).Dense d₁ (d₂ + r) := dense_restrict C hd S hS
  let b := baselineDemand C c
  have hb : ∀ u v, (restrict C S).graph.Adj u v →
      1 - 21 * s / (100 + 21 * s) ≤ b s(u, v) ∧ b s(u, v) ≤ 1 := by
    intro u v huv
    let e : Edge C := ⟨(u, v), huv⟩
    change 1 - 21 * s / (100 + 21 * s) ≤ baselineDemand C c s(e.val.1, e.val.2) ∧
      baselineDemand C c s(e.val.1, e.val.2) ≤ 1
    rw [baselineDemand_edge]
    refine ⟨?_, Diffuse.residualDemand_le_one (incidence C) (Fintype.card V) c hc e⟩
    have hclose := Diffuse.residualDemand_close (incidence C) (Fintype.card V)
      c hn hc (degree_le_card C) e
    have hlower := (abs_le.mp hclose).1
    linarith
  obtain ⟨w, hw, hsupp, hload⟩ := exists_downward_fractional_weights (restrict C S)
    hd' hd₁ (add_nonneg hd₂ hr) hs hregion b hb
  refine ⟨fun t => w t.val, ⟨fun t => hw t.val, ?_, ?_⟩⟩
  · intro t ht
    apply hsupp
    simpa only [mem_restrict_face] using ht
  · intro e
    rw [load_restrict_weights C S w hsupp e, hload e.val.1 e.val.2 e.property]
    exact baselineDemand_edge C c e

end DLP.ComplexIncidence

namespace DLP.Diffuse

/-- Baseline obtained from the one-sided radius with `47/80` of the slack. -/
def downwardBaseline (σ : ℝ) : ℝ := 987 * σ / (8000 + 987 * σ)

/-- The other `33/80` of the slack supports the deletion budget. -/
def downwardRate (σ : ℝ) : ℝ := 891 * σ / 8000

lemma downwardBaseline_nonneg {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ downwardBaseline σ := by unfold downwardBaseline; positivity

lemma downwardBaseline_le_ninth {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    downwardBaseline σ ≤ 1 / 9 := by
  unfold downwardBaseline
  apply (div_le_iff₀ (by positivity : 0 < 8000 + 987 * σ)).mpr
  nlinarith

lemma downwardBaseline_lower {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    1 / ((73 / 8) / σ) ≤ downwardBaseline σ := by
  have hsq : σ * σ ≤ σ := by
    nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hσ1)]
  have hmain : σ / (73 / 8) ≤ 987 * σ / (8000 + 987 * σ) := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 73 / 8)
      (by positivity : 0 < 8000 + 987 * σ)).mpr
    nlinarith
  simpa [downwardBaseline, one_div_div] using hmain

lemma downward_regularization_upper {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    downwardBaseline σ + (400 + 1) / (400 * downwardRate σ) ≤ (73 / 8) / σ := by
  have hc := downwardBaseline_le_ninth hσ hσ1
  have hmul : downwardBaseline σ * σ ≤ 1 / 9 := by
    have h := mul_le_mul_of_nonneg_right hc hσ.le
    nlinarith
  have hid : (downwardBaseline σ + (400 + 1) / (400 * downwardRate σ)) * σ =
      downwardBaseline σ * σ + 8020 / 891 := by
    unfold downwardRate
    field_simp [hσ.ne']
    ring
  apply (le_div_iff₀ hσ).mpr
  rw [hid]
  linarith

end DLP.Diffuse

namespace DLP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform diffusion constant `9.125/σ`, with no lower order condition. -/
theorem exists_diffuse_fractional_weights_downward (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1 - σ) :
    ∃ μ : Finset V → ℝ,
      (∀ t, 0 ≤ μ t) ∧
      (∀ t, t ∉ C.faces → μ t = 0) ∧
      (∀ t ∈ C.faces, 1 / (((73 / 8) / σ) * Fintype.card V) ≤ μ t ∧
        μ t ≤ ((73 / 8) / σ) / Fintype.card V) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, μ t = 1 := by
  have hc := Diffuse.downwardBaseline_nonneg hσ
  have hr : 0 < Diffuse.downwardRate σ := by unfold Diffuse.downwardRate; positivity
  have horacle := ComplexIncidence.density_supplies_downward_oracle C hd hd₁ hd₂ hc hr.le
    (show 0 ≤ 47 * σ / 80 by positivity) hn
    (show d₁ / (21 / 100) + (d₂ + Diffuse.downwardRate σ) / (27 / 100) ≤
        1 - 47 * σ / 80 by unfold Diffuse.downwardRate; nlinarith)
    (show Diffuse.downwardBaseline σ ≤
        21 * (47 * σ / 80) / (100 + 21 * (47 * σ / 80)) by
      unfold Diffuse.downwardBaseline
      have hid : 21 * (47 * σ / 80) / (100 + 21 * (47 * σ / 80)) =
          987 * σ / (8000 + 987 * σ) := by field_simp; ring
      rw [hid])
  obtain ⟨μ, hμ, he⟩ := Diffuse.exists_diffuse_cover_at (ComplexIncidence.incidence C)
    (Fintype.card V) (Diffuse.downwardBaseline σ) (Diffuse.downwardRate σ)
    ((73 / 8) / σ) 400 hn hc hr (by norm_num)
    (Diffuse.downwardBaseline_lower hσ hσ1) (Diffuse.downward_regularization_upper hσ hσ1)
    (ComplexIncidence.column_nonempty C) horacle
  refine ⟨ComplexIncidence.extendWeight C μ, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ C.faces
    · have htlo := (hμ ⟨t, ht⟩).1
      have hnonneg : 0 ≤ 1 / (((73 / 8) / σ) * (Fintype.card V : ℝ)) := by positivity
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

/-- Exact arithmetic interface for the stronger, one-sided allocations. -/
theorem exists_diffuseSeed_downward_allocated (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε d₁ c r s κ A : ℝ}
    (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : 0 < Fintype.card V) (hd₁ : 0 ≤ d₁)
    (hdiagonal : 1 ≤ d₁ * (Fintype.card V : ℝ))
    (hc : 0 ≤ c) (hr : 0 < r) (hs : 0 ≤ s) (hA : 0 < A)
    (hregion : d₁ / (21 / 100) + (1 / 4 + r) / (27 / 100) ≤ 1 - s)
    (hbox : c ≤ 21 * s / (100 + 21 * s))
    (hlower : 1 / κ ≤ c) (hupper : c + (A + 1) / (A * r) ≤ κ) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F κ μ := by
  have hd := dense_of_diagonal_budget H F hcomplete hε hcodeg hdiagonal
  have horacle := ComplexIncidence.density_supplies_downward_oracle (complex H F)
    hd hd₁ (by norm_num) hc hr.le hs hn hregion hbox
  exact exists_diffuseSeed_of_residual_oracle H F hn hc hr hA hlower hupper horacle

/-- A constant of 137 is valid already at order 399. -/
theorem exists_diffuseSeed_137 (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : (399 : ℝ) ≤ Fintype.card V) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F 137 μ := by
  have hn' : 0 < Fintype.card V := by
    have hp : (0 : ℝ) < Fintype.card V := by linarith
    exact_mod_cast hp
  apply exists_diffuseSeed_downward_allocated H F hcomplete
    (d₁ := 1 / 399) (c := 1 / 137) (r := 54937 / 7507200) (s := 25 / 714) (A := 400)
    hε hcodeg hn' (by norm_num) (by nlinarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The intermediate constant/order tradeoff is 116 at order 7265. -/
theorem exists_diffuseSeed_116 (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : (7265 : ℝ) ≤ Fintype.card V) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F 116 μ := by
  have hn' : 0 < Fintype.card V := by
    have hp : (0 : ℝ) < Fintype.card V := by linarith
    exact_mod_cast hp
  apply exists_diffuseSeed_downward_allocated H F hcomplete
    (d₁ := 1 / 7265) (c := 1 / 116) (r := 11629 / 1345500) (s := 20 / 483) (A := 400)
    hε hcodeg hn' (by norm_num) (by nlinarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The optimized asymptotic constant 115 is available from order 342493. -/
theorem exists_diffuseSeed_115 (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : (342493 : ℝ) ≤ Fintype.card V) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F 115 μ := by
  have hn' : 0 < Fintype.card V := by
    have hp : (0 : ℝ) < Fintype.card V := by linarith
    exact_mod_cast hp
  apply exists_diffuseSeed_downward_allocated H F hcomplete
    (d₁ := 1 / 342493) (c := 1 / 115) (r := 9223 / 1057920) (s := 50 / 1197) (A := 400)
    hε hcodeg hn' (by norm_num) (by nlinarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DLP.TypedHost

#print axioms DLP.exists_diffuse_fractional_weights_downward
#print axioms DLP.TypedHost.exists_diffuseSeed_137
#print axioms DLP.TypedHost.exists_diffuseSeed_116
#print axioms DLP.TypedHost.exists_diffuseSeed_115
