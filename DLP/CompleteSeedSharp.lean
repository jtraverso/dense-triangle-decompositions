/-
Copyright (c) 2026 Juan Pablo Traverso Gianini.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DLP.CombinedDiffuse

@[expose] public section

/-!
# Finite complete-host correction and the optimized uniform constant

For distinct vertices of a complete graph the common neighbourhood has exactly
`n-2` vertices.  Keeping this correction compensates for the graph diagonal,
so the seed constant 96 is valid already for every order at least eight.

The same one-sided machinery gives the uniform constant `9/σ` throughout the
larger certified DLP domain.  Neither endpoint assumes an unproved cover oracle.
-/

noncomputable section
open Finset Classical

namespace DLP.TypedHost

variable {V I : Type*} [Fintype V]

lemma complete_common_card_add_two (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {u v : V} (huv : u ≠ v) :
    (((complex H F).common u v).card : ℝ) + 2 = Fintype.card V := by
  have he : (complex H F).common u v = ((univ : Finset V).erase u).erase v := by
    ext w
    simp [Complex.mem_common, complex, hcomplete, ne_comm, and_comm]
  have hv : v ∈ (univ : Finset V).erase u := by simp [huv.symm]
  have h₁ := Finset.card_erase_add_one (Finset.mem_univ u)
  have h₂ := Finset.card_erase_add_one hv
  have hnat : (((univ : Finset V).erase u).erase v).card + 2 = Fintype.card V := by
    simp only [Finset.card_univ] at h₁
    omega
  rw [he]
  exact_mod_cast hnat

/-- Preserve the two excluded endpoints in the missing-codegree budget. -/
theorem dense_complete_exact (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : 0 < Fintype.card V) :
    (complex H F).Dense (1 / (Fintype.card V : ℝ))
      (1 / 4 - 2 / (Fintype.card V : ℝ)) := by
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hcancel₁ : (1 / (Fintype.card V : ℝ)) * Fintype.card V = 1 :=
    div_mul_cancel₀ 1 hn'.ne'
  have hcancel₂ : (2 / (Fintype.card V : ℝ)) * Fintype.card V = 2 :=
    div_mul_cancel₀ 2 hn'.ne'
  constructor
  · intro u
    have hd := complete_degree_add_one H F hcomplete u
    change (1 - 1 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ) ≤ _
    nlinarith
  · intro u v huv
    have hlink := hcodeg u v huv.ne
    have hcommon := complete_common_card_add_two H F hcomplete huv.ne
    have he := (complex H F).missing_card_add_link u v
    have he' : (((complex H F).missing u v).card : ℝ) +
        ((complex H F).link u v).card = ((complex H F).common u v).card := by
      exact_mod_cast he
    change _ ≤ (1 / 4 - 2 / (Fintype.card V : ℝ)) * (Fintype.card V : ℝ)
    nlinarith [mul_nonneg hε hn'.le]

/-- The optimized seed constant 96 needs only order eight, not an asymptotic cutoff. -/
theorem exists_diffuseSeed_96_finite (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    (hcomplete : H.G = ⊤) {ε : ℝ} (hε : 0 ≤ ε) (hcodeg : Codegree H F ε)
    (hn : (8 : ℝ) ≤ Fintype.card V) :
    ∃ μ : Finset V → ℝ, TypedTriangle.IsDiffuseSeed H F 96 μ := by
  have hnpos : (0 : ℝ) < Fintype.card V := by linarith
  have hn' : 0 < Fintype.card V := by exact_mod_cast hnpos
  have hd := dense_complete_exact H F hcomplete hε hcodeg hn'
  have hd₁ : 0 ≤ 1 / (Fintype.card V : ℝ) := by positivity
  have hd₂ : 0 ≤ 1 / 4 - 2 / (Fintype.card V : ℝ) := by
    have hdiv : 2 / (Fintype.card V : ℝ) ≤ 1 / 4 :=
      (div_le_iff₀ hnpos).mpr (by nlinarith)
    linarith
  have hcoefficient : 1 / OptimizedAnalytic.alpha - 2 / OptimizedAnalytic.beta ≤ 0 := by
    norm_num [OptimizedAnalytic.alpha, OptimizedAnalytic.beta]
  have hstatic : (1 / 4 + (2406 / 230375 : ℝ)) / OptimizedAnalytic.beta ≤
      1 - (637 / 13015 : ℝ) := by norm_num [OptimizedAnalytic.beta]
  have hregion : (1 / (Fintype.card V : ℝ)) / OptimizedAnalytic.alpha +
      (1 / 4 - 2 / (Fintype.card V : ℝ) + 2406 / 230375) / OptimizedAnalytic.beta ≤
        1 - (637 / 13015 : ℝ) := by
    have hterm := mul_nonpos_of_nonpos_of_nonneg hcoefficient hd₁
    have hid : (1 / (Fintype.card V : ℝ)) / OptimizedAnalytic.alpha +
        (1 / 4 - 2 / (Fintype.card V : ℝ) + 2406 / 230375) / OptimizedAnalytic.beta =
        (1 / 4 + (2406 / 230375 : ℝ)) / OptimizedAnalytic.beta +
          (1 / OptimizedAnalytic.alpha - 2 / OptimizedAnalytic.beta) *
            (1 / (Fintype.card V : ℝ)) := by ring
    rw [hid]
    linarith
  have horacle := Optimized.density_supplies_downward_oracle (complex H F) hd hd₁ hd₂
    (show 0 ≤ (1 / 96 : ℝ) by norm_num)
    (show 0 ≤ (2406 / 230375 : ℝ) by norm_num)
    (show 0 ≤ (637 / 13015 : ℝ) by norm_num) hn' hregion
    (show (1 / 96 : ℝ) ≤ (OptimizedAnalytic.alpha * (637 / 13015 : ℝ)) /
      (1 + OptimizedAnalytic.alpha * (637 / 13015 : ℝ)) by
        norm_num [OptimizedAnalytic.alpha])
  exact exists_diffuseSeed_of_residual_oracle H F (A := 400) hn'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) horacle

end DLP.TypedHost

namespace DLP.Optimized

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform diffusion constant `9/σ` throughout the larger certified DLP domain. -/
theorem exists_diffuse_fractional_weights (C : Complex V) {d₁ d₂ σ : ℝ}
    (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ) :
    ∃ μ : Finset V → ℝ,
      (∀ t, 0 ≤ μ t) ∧
      (∀ t, t ∉ C.faces → μ t = 0) ∧
      (∀ t ∈ C.faces, 1 / ((9 / σ) * Fintype.card V) ≤ μ t ∧
        μ t ≤ (9 / σ) / Fintype.card V) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, μ t = 1 := by
  have hsq : σ * σ ≤ σ := by nlinarith [mul_nonneg hσ.le (sub_nonneg.mpr hσ1)]
  have hbox : σ / 9 ≤ (OptimizedAnalytic.alpha * (7 * σ / 12)) /
      (1 + OptimizedAnalytic.alpha * (7 * σ / 12)) := by
    have hid : (OptimizedAnalytic.alpha * (7 * σ / 12)) /
        (1 + OptimizedAnalytic.alpha * (7 * σ / 12)) = 959 * σ / (7644 + 959 * σ) := by
      unfold OptimizedAnalytic.alpha
      field_simp
      ring
    rw [hid]
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9)
      (by positivity : 0 < 7644 + 959 * σ)).mpr
    nlinarith
  have hupper : σ / 9 + (80 + 1) / (80 * (137 * σ / 1200)) ≤ 9 / σ := by
    have hid : (σ / 9 + (80 + 1) / (80 * (137 * σ / 1200))) * σ =
        σ * σ / 9 + 1215 / 137 := by
      field_simp [hσ.ne']
      ring
    apply (le_div_iff₀ hσ).mpr
    rw [hid]
    nlinarith
  have horacle := density_supplies_downward_oracle C hd hd₁ hd₂
    (show 0 ≤ σ / 9 by positivity) (show 0 ≤ 137 * σ / 1200 by positivity)
    (show 0 ≤ 7 * σ / 12 by positivity) hn
    (show d₁ / OptimizedAnalytic.alpha +
      (d₂ + 137 * σ / 1200) / OptimizedAnalytic.beta ≤ 1 - 7 * σ / 12 by
      unfold OptimizedAnalytic.beta at *
      nlinarith) hbox
  obtain ⟨μ, hμ, he⟩ := Diffuse.exists_diffuse_cover_at (ComplexIncidence.incidence C)
    (Fintype.card V) (σ / 9) (137 * σ / 1200) (9 / σ) 80 hn
    (by positivity) (by positivity) (by norm_num)
    (by simp) hupper (ComplexIncidence.column_nonempty C) horacle
  refine ⟨ComplexIncidence.extendWeight C μ, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ C.faces
    · have htlo := (hμ ⟨t, ht⟩).1
      have hnonneg : 0 ≤ 1 / ((9 / σ) * (Fintype.card V : ℝ)) := by positivity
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

end DLP.Optimized

#print axioms DLP.TypedHost.exists_diffuseSeed_96_finite
#print axioms DLP.Optimized.exists_diffuse_fractional_weights
