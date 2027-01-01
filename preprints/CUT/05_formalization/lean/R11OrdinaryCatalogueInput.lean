module

public import RefinedAbsorption.Original2024.Host

@[expose] public section

namespace DLP.Round11
open Finset RefinedAbsorption RefinedAbsorption.Original2024

/-- The imported refined-absorption theorem on a complete graph
supplies the ordinary catalogue used before routing into the DLP host. -/
theorem ordinary_refined_catalogue_complete :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (X : Finset (Finset (Fin n))) (D : ℝ),
        X ⊆ completeRGraph (Fin n) 2 → MaxDegLE 2 X D → D ≤ n/M → 1 ≤ ε*n →
        ∃ (A W : Finset (Finset (Fin n))) (Q : Finset (Finset (Fin n)) → Finset (Finset (Fin n))),
          IsOmniAbsorberOn 3 2 univ X A W Q ∧ IsRefinedOmni M X A W ∧
          MaxDegLE 2 A (M*max D (budget n 2)) := by
  obtain ⟨M,hM,ε,hε,h⟩ := theorem_1_7_two_le (q := 3) (r := 2) (by decide) (by decide)
  refine ⟨M,hM,ε,hε,?_⟩
  intro n X D hX hD hDn hn
  have hn' : 1 ≤ n := by
    by_contra! he
    have hzero : n = 0 := by omega
    norm_num [hzero] at hn
  have hgraph : IsRGraph 2 (completeRGraph (Fin n) 2) := fun _ he => (mem_powersetCard.mp he).2
  have hdeg : MinDegGE 2 (completeRGraph (Fin n) 2) ((1-ε)*n) := by
    intro S hS
    have hs : S.card = 1 := by omega
    rw [deg_completeRGraph (by omega),hs,Nat.choose_one_right,Nat.cast_sub hn']
    push_cast
    linarith only [hn]
  obtain ⟨A,W,Q,hQ,_,hW,hAD⟩ := h n (completeRGraph (Fin n) 2) X D hgraph hdeg hX hD hDn
  exact ⟨A,W,Q,hQ,hW,hAD⟩

open Filter
open scoped Topology

/-- Power-scale catalogue input, using the absorption budget estimate
from `KqR75.OmniBridge.eventually_absorption_budget` in STEINER-PROFILES. -/
theorem eventually_ordinary_refined_catalogue {ζ U : ℝ}
    (hζ : 0 < ζ) (hζ' : ζ < 1 / 2) (hU : 0 ≤ U) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ X : Finset (Finset (Fin n)), X ⊆ completeRGraph (Fin n) 2 →
        MaxDegLE 2 X (U * (n : ℝ) ^ (1 - ζ)) →
        ∃ (A W : Finset (Finset (Fin n))) (Q : Finset (Finset (Fin n)) → Finset (Finset (Fin n))),
          IsOmniAbsorberOn 3 2 univ X A W Q ∧ IsRefinedOmni M X A W ∧
          MaxDegLE 2 A ((M : ℝ) * max U 1 * (n : ℝ) ^ (1 - ζ)) := by
  obtain ⟨M, hM, ε, hε, h⟩ := ordinary_refined_catalogue_complete
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  let γ := 1 / 2 - ζ
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := hnat.eventually ((isLittleO_log_rpow_atTop hγ).eventuallyLE)
  have hdec : Tendsto (fun n : ℕ => (n : ℝ) ^ (-ζ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hζ).comp hnat
  have hsmall : Tendsto (fun n : ℕ => ((M : ℝ) * U) * (n : ℝ) ^ (-ζ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hdec
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hlog, hsmall.eventually_lt_const zero_lt_one, eventually_ge_atTop (max N 1)] with n hlog hsmall hn
  intro X hX hdeg
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1 |>.trans hn)
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hsize : 1 ≤ ε * n := by
    have hle : (1 / ε) ≤ (n : ℝ) := hN.trans (by exact_mod_cast (le_max_left N 1 |>.trans hn))
    simpa [mul_comm] using (div_le_iff₀ hε).mp hle
  have hlog' : Real.log (n : ℝ) ≤ (n : ℝ) ^ γ := by
    change ‖Real.log (n : ℝ)‖ ≤ ‖(n : ℝ) ^ γ‖ at hlog
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn₁),
      abs_of_nonneg (Real.rpow_nonneg hn₀.le _)] at hlog
  have hbudget : budget n 2 ≤ (n : ℝ) ^ (1 - ζ) := by
    calc
      budget n 2 = (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) := by norm_num [budget]
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ γ := by gcongr
      _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; dsimp [γ]; ring
  have hfit : U * (n : ℝ) ^ (1 - ζ) ≤ (n : ℝ) / M := by
    have hid : (n : ℝ) * (n : ℝ) ^ (-ζ) = (n : ℝ) ^ (1 - ζ) := by
      rw [sub_eq_add_neg, Real.rpow_add hn₀, Real.rpow_one]
    apply (le_div_iff₀ hMpos).mpr
    rw [← hid]
    calc
      U * ((n : ℝ) * (n : ℝ) ^ (-ζ)) * M = (n : ℝ) * ((M * U) * (n : ℝ) ^ (-ζ)) := by ring
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hsmall.le hn₀.le
      _ = n := mul_one _
  obtain ⟨A, W, Q, hOmni, hRef, hA⟩ := h n X _ hX hdeg hfit hsize
  refine ⟨A, W, Q, hOmni, hRef, fun S hS => (hA S hS).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hMpos.le
  refine max_le ?_ (hbudget.trans ?_)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn₀.le _)
  · simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_right U 1) (Real.rpow_nonneg hn₀.le (1 - ζ))

end DLP.Round11

#print axioms DLP.Round11.ordinary_refined_catalogue_complete
#print axioms DLP.Round11.eventually_ordinary_refined_catalogue
