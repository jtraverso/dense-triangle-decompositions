/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.DownwardDiffuse
public import DLP.OptimizedMain

@[expose] public section

/-!
# Combined optimized domain, one-sided demand and diffusion bounds

This endpoint uses all three improvements together.  The larger certified
DLP domain, the one-sided demand interval and optimized finite averaging give
an absolute seed constant 96 from order 8749, or 110 from order 399.
-/

noncomputable section
open Finset Classical

namespace DLP.Optimized

open OptimizedAnalytic ComplexIncidence
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The larger analytic domain supplies the optimized residual-demand oracle. -/
theorem density_supplies_downward_oracle (C : Complex V) {d₁ d₂ c r s : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s) (hn : 0 < Fintype.card V)
    (hregion : d₁ / alpha + (d₂ + r) / beta ≤ 1 - s)
    (hbox : c ≤ (alpha * s) / (1 + alpha * s)) :
    Diffuse.RobustCoverOracle (incidence C)
      (Diffuse.residualDemand (incidence C) (Fintype.card V) c)
      (r * (Fintype.card V : ℝ)) := by
  intro S hS
  have hd' : (restrict C S).Dense d₁ (d₂ + r) := dense_restrict C hd S hS
  let b := baselineDemand C c
  have hb : ∀ u v, (restrict C S).graph.Adj u v →
      1 - (alpha * s) / (1 + alpha * s) ≤ b s(u, v) ∧ b s(u, v) ≤ 1 := by
    intro u v huv
    let e : Edge C := ⟨(u, v), huv⟩
    change 1 - (alpha * s) / (1 + alpha * s) ≤ baselineDemand C c s(e.val.1, e.val.2) ∧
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

end DLP.Optimized

namespace DLP.TypedHost

variable {V I : Type*} [Fintype V]

/-- The arithmetic interface combines the larger domain with one-sided robustness. -/
theorem exists_diffuseSeed_optimized_allocated (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε d₁ c r s κ A : ℝ}
    (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : 0 < Fintype.card V) (hd₁ : 0 ≤ d₁)
    (hdiagonal : 1 ≤ d₁ * (Fintype.card V : ℝ))
    (hc : 0 ≤ c) (hr : 0 < r) (hs : 0 ≤ s) (hA : 0 < A)
    (hregion : d₁ / OptimizedAnalytic.alpha + (1 / 4 + r) / OptimizedAnalytic.beta ≤ 1 - s)
    (hbox : c ≤ (OptimizedAnalytic.alpha * s) / (1 + OptimizedAnalytic.alpha * s))
    (hlower : 1 / κ ≤ c) (hupper : c + (A + 1) / (A * r) ≤ κ) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F κ μ := by
  have hd := dense_of_diagonal_budget H F hcomplete hε hcodeg hdiagonal
  have horacle := Optimized.density_supplies_downward_oracle (complex H F)
    hd hd₁ (by norm_num) hc hr.le hs hn hregion hbox
  exact exists_diffuseSeed_of_residual_oracle H F hn hc hr hA hlower hupper horacle

/-- At the same finite order as before, all improvements give constant 110. -/
theorem exists_diffuseSeed_110 (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : (399 : ℝ) ≤ Fintype.card V) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F 110 μ := by
  have hn' : 0 < Fintype.card V := by
    have hp : (0 : ℝ) < Fintype.card V := by linarith
    exact_mod_cast hp
  apply exists_diffuseSeed_optimized_allocated H F hcomplete
    (d₁ := 1 / 399) (c := 1 / 110) (r := 4411 / 483960) (s := 637 / 14933) (A := 400)
    hε hcodeg hn' (by norm_num) (by nlinarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [OptimizedAnalytic.alpha, OptimizedAnalytic.beta])
    (by norm_num [OptimizedAnalytic.alpha]) (by norm_num) (by norm_num)

/-- Combining all optimized ingredients gives constant 96 above order 8749. -/
theorem exists_diffuseSeed_96 (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : (8749 : ℝ) ≤ Fintype.card V) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F 96 μ := by
  have hn' : 0 < Fintype.card V := by
    have hp : (0 : ℝ) < Fintype.card V := by linarith
    exact_mod_cast hp
  apply exists_diffuseSeed_optimized_allocated H F hcomplete
    (d₁ := 1 / 8749) (c := 1 / 96) (r := 2406 / 230375) (s := 637 / 13015) (A := 400)
    hε hcodeg hn' (by norm_num) (by nlinarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [OptimizedAnalytic.alpha, OptimizedAnalytic.beta])
    (by norm_num [OptimizedAnalytic.alpha]) (by norm_num) (by norm_num)

/-- A stronger seed may be exposed through a legacy, larger diffusion constant. -/
theorem diffuseSeed_widen (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    {C D : ℝ} {μ : Finset V → ℝ} (hC : 0 < C) (hCD : C ≤ D)
    (hn : 0 < Fintype.card V) (hμ : TypedTriangle.IsDiffuseSeed H F C μ) :
    TypedTriangle.IsDiffuseSeed H F D μ := by
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  refine ⟨?_, hμ.2⟩
  intro T hT
  obtain ⟨hlo, hhi⟩ := hμ.1 T hT
  constructor
  · apply le_trans ?_ hlo
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hC hn')
      (mul_le_mul_of_nonneg_right hCD hn'.le)
  · exact hhi.trans (div_le_div_of_nonneg_right hCD hn'.le)

end DLP.TypedHost

#print axioms DLP.TypedHost.exists_diffuseSeed_110
#print axioms DLP.TypedHost.exists_diffuseSeed_96
