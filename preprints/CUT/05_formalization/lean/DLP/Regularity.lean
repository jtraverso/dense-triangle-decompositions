/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.Main
public import DLP.Restriction

@[expose] public section

/-!
# Diffuse fractional decompositions from the actual DLP density region

The cover oracle used by the finite averaging argument is discharged here:
deleting at most `(27 σ / 200)n` faces at each edge leaves half the original
parameter slack, and the robust-demand theorem supplies the residual cover.
-/

noncomputable section

open Finset Classical

namespace DLP

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace ComplexIncidence

def baselineDemand (C : Complex V) (c : ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => 1 - (c / C.order) * ((C.link u v).card : ℝ),
    fun u v => by dsimp only; rw [C.link_comm u v]⟩

@[simp] lemma baselineDemand_edge (C : Complex V) (c : ℝ) (e : Edge C) :
    baselineDemand C c s(e.val.1, e.val.2) =
      Diffuse.residualDemand (incidence C) (Fintype.card V) c e := by
  simp only [baselineDemand, Sym2.lift_mk, Diffuse.residualDemand,
    degree_eq_link_card, Complex.order]

lemma half_slack_radius (σ : ℝ) :
    21 * (σ / 2) / (200 + 21 * (σ / 2)) = Diffuse.baseline σ := by
  unfold Diffuse.baseline
  field_simp
  <;> ring

/-- The required restricted-cover existence follows from density, not an extra assumption. -/
theorem density_supplies_oracle (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hn : 0 < Fintype.card V)
    (hregion : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1 - σ) :
    Diffuse.RobustCoverOracle (incidence C)
      (Diffuse.residualDemand (incidence C) (Fintype.card V) (Diffuse.baseline σ))
      (Diffuse.deletionRate σ * (Fintype.card V : ℝ)) := by
  classical
  intro S hS
  have hd' : (restrict C S).Dense d₁ (d₂ + Diffuse.deletionRate σ) :=
    dense_restrict C hd S hS
  have hnonneg : 0 ≤ d₂ + Diffuse.deletionRate σ := by
    unfold Diffuse.deletionRate
    positivity
  have hregion' : d₁ / (21 / 100) +
      (d₂ + Diffuse.deletionRate σ) / (27 / 100) ≤ 1 - σ / 2 := by
    unfold Diffuse.deletionRate
    nlinarith
  let b := baselineDemand C (Diffuse.baseline σ)
  have hb : ∀ u v, (restrict C S).graph.Adj u v →
      |b s(u, v) - 1| ≤ 21 * (σ / 2) / (200 + 21 * (σ / 2)) := by
    intro u v huv
    let e : Edge C := ⟨(u, v), huv⟩
    change |baselineDemand C (Diffuse.baseline σ) s(e.val.1, e.val.2) - 1| ≤ _
    rw [baselineDemand_edge, half_slack_radius]
    exact Diffuse.residualDemand_close (incidence C) (Fintype.card V)
      (Diffuse.baseline σ) hn (Diffuse.baseline_nonneg hσ) (degree_le_card C) e
  obtain ⟨w, hw, hs, hload⟩ := exists_robust_fractional_weights (restrict C S)
    hd' hd₁ hnonneg (show 0 ≤ σ / 2 by positivity) hregion' b hb
  refine ⟨fun t => w t.val, ⟨fun t => hw t.val, ?_, ?_⟩⟩
  · intro t ht
    apply hs
    simpa only [mem_restrict_face] using ht
  · intro e
    rw [load_restrict_weights C S w hs e, hload e.val.1 e.val.2 e.property]
    exact baselineDemand_edge C (Diffuse.baseline σ) e

end ComplexIncidence

/-- A positive exact diffuse seed with constant `32 / σ` on every prescribed face. -/
theorem exists_diffuse_fractional_weights (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hn : 0 < Fintype.card V)
    (hsize : 2 ≤ ((27 * σ / 200 : ℝ) * Fintype.card V))
    (hregion : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1 - σ) :
    ∃ μ : Finset V → ℝ,
      (∀ t, 0 ≤ μ t) ∧
      (∀ t, t ∉ C.faces → μ t = 0) ∧
      (∀ t ∈ C.faces, 1 / ((32 / σ) * Fintype.card V) ≤ μ t ∧
        μ t ≤ (32 / σ) / Fintype.card V) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, μ t = 1 := by
  classical
  have hsize' : 2 ≤ Diffuse.deletionRate σ * (Fintype.card V : ℝ) := by
    simpa only [Diffuse.deletionRate] using hsize
  obtain ⟨μ, hμ, he⟩ := Diffuse.exists_diffuse_cover_32
    (ComplexIncidence.incidence C) (Fintype.card V) σ hn hσ hσ1 hsize'
    (ComplexIncidence.column_nonempty C)
    (ComplexIncidence.density_supplies_oracle C hd hd₁ hd₂ hσ hn hregion)
  refine ⟨ComplexIncidence.extendWeight C μ, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ C.faces
    · have htlo := (hμ ⟨t, ht⟩).1
      have hnonneg : 0 ≤ 1 / (Diffuse.diffusionConstant σ * (Fintype.card V : ℝ)) := by
        unfold Diffuse.diffusionConstant
        positivity
      simpa [ComplexIncidence.extendWeight, ht] using hnonneg.trans htlo
    · simp [ComplexIncidence.extendWeight, ht]
  · intro t ht
    simp [ComplexIncidence.extendWeight, ht]
  · intro t ht
    simpa [ComplexIncidence.extendWeight, ht, Diffuse.diffusionConstant] using hμ ⟨t, ht⟩
  · intro u v huv
    let e : ComplexIncidence.Edge C := ⟨(u, v), huv⟩
    have he' := he e
    rw [ComplexIncidence.load_eq_sum_faces_extend] at he'
    exact he'

end DLP
