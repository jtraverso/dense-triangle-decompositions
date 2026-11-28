module

public import PaperAIntegralTriangleDecomposition
public import PaperBUniformUpper
public import PaperBUniformLower

@[expose] public section

namespace DLP
open Finset TypedTriangle ComplexIncidence OptimizedAnalytic Round16 R10

noncomputable section
open Classical

set_option maxHeartbeats 1200000 in
/-- Paper B. The multiplicative upper bound applies to every fiber.
On a compatible host the entropy error is uniform at each exponent
strictly below one twenty-fourth. -/
theorem paperB_entropy_enumeration (σ s : ℝ) (hσ : 0 < σ)
    (hs : 0 < s) (hs₁ : s < 1/24) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁/alpha+d₂/beta ≤ 1-σ →
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        let S := ∑ T, Real.negMulLog (x T)
        let m := (C.graph.edgeFinset.card : ℝ)
        ((exactDesigns C).card : ℝ) ≤ Real.exp (S-(2/3:ℝ)*m+K*C.order^(3/2 : ℝ)) ∧
        (ind (edges (TypedEncoding.host C)) ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C) →
          (exactDesigns C).Nonempty ∧
          |Real.log (exactDesigns C).card-(S-(2/3:ℝ)*m)| ≤ K*C.order^(2-s)) := by
  let slack := min σ 1
  have hslack : 0 < slack := lt_min hσ zero_lt_one
  have hslack₁ : slack ≤ 1 := min_le_right _ _
  obtain ⟨K₁,hK₁,hUpper⟩ := paperB_uniform_upper slack hslack hslack₁
  obtain ⟨K₂,_,N₂,hLower⟩ := paperB_uniform_lower slack s hslack hslack₁ hs hs₁
  obtain ⟨N₃,hA⟩ := paperA_integral_triangle_decomposition σ hσ
  let K := max K₁ K₂
  have hk₁ : K₁ ≤ K := le_max_left _ _
  have hk₂ : K₂ ≤ K := le_max_right _ _
  have hk : 0 < K := hK₁.trans_le hk₁
  refine ⟨K,hk,max (max N₂ N₃) 1,?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hReg
  have hRegSlack : d₁/alpha+d₂/beta ≤ 1-slack :=
    hReg.trans (sub_le_sub_left (min_le_left _ _) 1)
  have hN₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hN₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₁ : 1 ≤ n := (le_max_right _ _).trans hn
  have hOrd : 1 ≤ C.order := by
    unfold Complex.order
    simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hn₁)
  have hFin : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have hInst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hInst ▸ hd
  obtain ⟨x,hx,hload,hOpt,hup⟩ := hUpper C hFin hd' h₁ h₂ hRegSlack
  rw [← hInst] at hload hOpt
  refine ⟨x,hx,hload,hOpt,?_,?_⟩
  · refine hup.trans (Real.exp_le_exp.mpr ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_right hk₁ (Real.rpow_nonneg (by linarith : 0 ≤ C.order) _)) _
  · intro hCompat
    obtain ⟨F,hF⟩ := (hA n C hN₃ hd h₁ h₂ hReg).2.2.mpr hCompat
    have hDesign : (exactDesigns C).Nonempty := ⟨F,mem_filter.mpr ⟨mem_univ _,hF⟩⟩
    have hPhys := isPhysical_of_isDecomposition hF
    obtain ⟨y,hy,hyLoad,hyOpt,hlo⟩ := hLower n C hN₂ hd h₁ h₂ hRegSlack hPhys
    have hEqual : (∑ T, Real.negMulLog (y T)) = ∑ T, Real.negMulLog (x T) :=
      le_antisymm (hOpt y (fun T => (hy T).le) hyLoad) (hyOpt x (fun T => (hx T).le) hload)
    rw [hEqual] at hlo
    have hlog := (Real.log_le_iff_le_exp (by exact_mod_cast hDesign.card_pos)).mpr hup
    have hp : C.order^(3/2 : ℝ) ≤ C.order^(2-s) :=
      Real.rpow_le_rpow_of_exponent_le hOrd (by linarith)
    have hEu := mul_le_mul_of_nonneg_left hp hK₁.le
    have hE1 := mul_le_mul_of_nonneg_right hk₁ (Real.rpow_nonneg (by linarith : 0 ≤ C.order) (2-s))
    have hE2 := mul_le_mul_of_nonneg_right hk₂ (Real.rpow_nonneg (by linarith : 0 ≤ C.order) (2-s))
    refine ⟨hDesign,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith only [hlo,hE2]
    · linarith only [hlog,hEu,hE1]

end
end DLP

#print axioms DLP.paperA_integral_triangle_decomposition
#print axioms DLP.paperB_entropy_enumeration
