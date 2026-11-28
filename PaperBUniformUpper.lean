module

public import R10PhysicalGibbsUpper

@[expose] public section

namespace DLP
open Finset ComplexIncidence OptimizedAnalytic R10

noncomputable section
open Classical

/-- The uniform counting upper bound, including empty fibers, for
the strict optimized DLP region used by Paper B. -/
theorem paperB_uniform_upper (σ : ℝ) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
        0 < Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
        d₁/alpha+d₂/beta ≤ 1-σ →
        ∃ x : Face C → ℝ,
          (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
          (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
            (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
            (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
          ((exactDesigns C).card : ℝ) ≤ Real.exp
            ((∑ T, Real.negMulLog (x T))-(2/3:ℝ)*C.graph.edgeFinset.card+
              K*C.order^(3/2 : ℝ)) := by
  let U := uniformPotentialBound (9/σ) (globalPotentialFactor σ)
  let W := Real.exp (3*U)
  let K := Real.pi*Real.sqrt W/6
  have hW : 0 < W := Real.exp_pos _
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro V _ C d₁ d₂ hV hC h₁ h₂ hReg
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hV
  have hn := C.order_pos u
  obtain ⟨x,q,hload,hmax,hG,hCap,_⟩ :=
    exists_diffuse_gibbs_optimizer_with_potential_bound C hC h₁ h₂ hσ hσ₁ hV hReg
  have hx (T : Face C) : 0 < x T := (div_pos (Real.exp_pos _) hn).trans_le (hCap T).1
  refine ⟨x,hx,hload,hmax,(physical_gibbs_count_upper C x q hn (fun T => ⟨hx T,(hCap T).2⟩)
    hload hG).trans (Real.exp_le_exp.mpr ?_)⟩
  have hE : 2*(C.graph.edgeFinset.card : ℝ) ≤ C.order^2 := by
    have h := C.graph.two_mul_card_edgeFinset
    have hcard : 2*C.graph.edgeFinset.card ≤ (Fintype.card V)^2 := by
      rw [h]
      simpa only [card_univ,Fintype.card_prod,pow_two] using
        (Finset.card_filter_le (s := (univ : Finset (V × V))) (p := fun e => C.graph.Adj e.1 e.2))
    unfold Complex.order
    exact_mod_cast hcard
  have hcoef : Real.pi*Real.sqrt (W/C.order)/3 = 2*(K/(Real.sqrt C.order)) := by
    rw [Real.sqrt_div hW.le]
    unfold K
    ring
  have hp : C.order^2/(Real.sqrt C.order) = C.order^(3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_sub hn]
    congr 1
    norm_num
  have h := (mul_le_mul_of_nonneg_right hE
    (show 0 ≤ K/(Real.sqrt C.order) by dsimp only [K]; positivity))
  have heq : C.order^2*(K/(Real.sqrt C.order)) = K*C.order^(3/2 : ℝ) := by
    rw [← hp]
    ring
  rw [heq] at h
  have hh : (C.graph.edgeFinset.card : ℝ) * ((-2+Real.pi*Real.sqrt (W/C.order))/3) =
      -(2/3:ℝ)*C.graph.edgeFinset.card+
        (2*(C.graph.edgeFinset.card : ℝ))*(K/(Real.sqrt C.order)) := by
    rw [show Real.pi*Real.sqrt (W/C.order) = 3*(2*(K/Real.sqrt C.order)) by linarith only [hcoef]]
    ring
  rw [hh]
  linarith only [h]

end
end DLP

#print axioms DLP.paperB_uniform_upper
