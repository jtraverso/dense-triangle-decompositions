module

public import R10PowerReserveLower
public import R10CountingSkeletonMass
public import R14PowerPhysicalReserve

@[expose] public section

namespace DLP
open Finset Filter SimpleGraph TypedTriangle ComplexIncidence OptimizedAnalytic
  R10 Round8 Round14 Round16 DLP.Published.Lee
open scoped Topology

noncomputable section
open Classical

set_option maxHeartbeats 2400000 in
/-- The lower bound in Paper B. The reservoir is installed in the
original host and the greedy process uses the exact Gibbs optimizer
after deleting the reserve and its absorber. -/
theorem paperB_uniform_lower (σ s : ℝ) (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hs : 0 < s) (hs₁ : s < 1/24) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁/alpha+d₂/beta ≤ 1-σ →
      IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) →
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        (∑ T, Real.negMulLog (x T))-(2/3:ℝ)*C.graph.edgeFinset.card-
          K*C.order^(2-s) ≤ Real.log (exactDesigns C).card := by
  obtain ⟨a,ζ,δ,β,χ,hsζ,hζa,_,hδ,hβ,_,_,hχ,hχ₁⟩ := counting_exponent_window hs hs₁
  have hζ : 0 < ζ := hs.trans hsζ
  obtain ⟨U,hU,N₁,hReserve⟩ := power_physical_reserve_supply ζ hζ (by linarith)
  let p := uniformPotentialBound (9/σ) (globalPotentialFactor σ)
  let p' := uniformPotentialBound (9/(σ/2)) (globalPotentialFactor (σ/2))
  let K := max (Real.exp (6*p)) (max 1 (Real.exp (3*p)))
  let P := 2*|p|
  let B := 2*|p'|
  let W := Real.exp (3*p')
  let L := (P+2/3)/2+K/3+480*K/σ^2
  let M := max (7+6*B+2*U*L) (7+U/6)
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hW : 0 < W := Real.exp_pos _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hM : 0 < M :=
    (show 0 < 7+6*B+2*U*L by positivity).trans_le (le_max_left _ _)
  have hα : 0 < alpha := by norm_num [alpha]
  have hβD : 0 < beta := by norm_num [beta]
  obtain ⟨N₂,hLower⟩ := eventually_gibbs_reserve_lower hζ hζa hβ hχ hδ hχ₁
    (show (0 : ℝ) < 1/12 by norm_num) hW.le hB
  let ρ := min (σ*alpha/(2*U)) (σ^2/(1920*K^2*U))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨N₃,hSmall⟩ := eventually_atTop.mp
    (RefinedAbsorption.eventually_rpow_le_mul_rpow (show 1-ζ < 1 by linarith) hρ).natCast_atTop
  obtain ⟨N₄,hErr⟩ := eventually_power_log_error hsζ (show 0 ≤ (1 : ℝ) by norm_num)
  refine ⟨2*M,by positivity,max (max N₁ N₂) (max (max N₃ N₄) 1),?_⟩
  intro n C d₁ d₂ hn hC h₁ h₂ hReg hPhys
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hN₃ : N₃ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hN₄ : N₄ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hN : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hOrd : C.order = (n : ℝ) := by simp [Complex.order]
  have hn₁ : 1 ≤ C.order := by rw [hOrd]; exact_mod_cast hN
  have hn₀ : 0 < C.order := zero_lt_one.trans_le hn₁
  have hFin : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hFin
  letI : Nonempty (Fin n) := ⟨u⟩
  have hReg' : 637*d₁+500*d₂ ≤ 137 := by
    have h := hReg
    norm_num [alpha,beta,div_div,div_eq_mul_inv] at h
    linarith only [h,hσ]
  obtain ⟨X,A,hX,hA,hXA,hDeg,hCandidates,hAbsorb⟩ := hReserve n C hN₁ hC h₁ h₂ hReg'
  have hInst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hInst] at hDeg hCandidates hAbsorb
  letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hCclassical : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ := hInst ▸ hC
  let dG := U*C.order^(1-ζ)
  let J := restrictGraph C (C.graph.deleteEdges ((X ∪ A : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))
  obtain ⟨hG,hF,hJE,hNLoss,hFLoss⟩ := reserve_deletion_geometry C (X ∪ A) (dG := dG) (by
    intro v
    convert hDeg v using 3 <;> first | rfl | (ext e; simp) | exact Subsingleton.elim _ _)
  have hD : 0 ≤ dG := by dsimp only [dG]; positivity
  have hSmall' : dG ≤ U*ρ*C.order := by
    have hb := hSmall n hN₃
    rw [Real.rpow_one,← hOrd] at hb
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hU.le
  have hσloss : dG ≤ (σ*alpha/2)*C.order := by
    have hρ' : ρ ≤ (σ*alpha/2)/U := by
      simpa only [div_div] using (min_le_left (σ*alpha/(2*U)) (σ^2/(1920*K^2*U)))
    apply hSmall'.trans
    apply mul_le_mul_of_nonneg_right _ hn₀.le
    rw [mul_comm U]
    exact (le_div_iff₀ hU).mp hρ'
  have hδ' : dG/C.order/alpha ≤ σ/2 := by
    apply (div_le_iff₀ hα).mpr
    apply (div_le_iff₀ hn₀).mpr
    convert hσloss using 1 <;> ring
  have hRepair : 480*K*(2*dG+0)/(σ^2*C.order^2) < 1/(K*C.order) := by
    have hρ' : ρ ≤ (σ^2/(1920*K^2))/U := by
      simpa only [div_div] using (min_le_right (σ*alpha/(2*U)) (σ^2/(1920*K^2*U)))
    have hh := hSmall'.trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hU).mp hρ' |> fun h => by simpa only [mul_comm ρ U] using h) hn₀.le)
    have heq : 480*K*(2*((σ^2/(1920*K^2))*C.order)+0)/(σ^2*C.order^2) =
        1/(2*(K*C.order)) := by field_simp [hσ.ne',hK₀.ne',hn₀.ne'] <;> ring
    have hh' : 480*K*(2*dG+0)/(σ^2*C.order^2) ≤ 1/(2*(K*C.order)) := by
      rw [← heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hh]) (by positivity)) (by positivity)
    apply hh'.trans_lt
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith only [mul_pos hK₀ hn₀]
  have hJD : J.Dense (d₁+dG/C.order) d₂ := by
    simpa only [zero_div,add_zero] using (sparse_deletion_geometry C J u hCclassical hG hNLoss hFLoss).1
  have hJReg : (d₁+dG/C.order)/alpha+d₂/beta ≤ 1-σ/2 := by
    rw [add_div]
    linarith only [hReg,hδ']
  have hJ₁ : 0 ≤ d₁+dG/C.order := add_nonneg h₁ (div_nonneg hD hn₀.le)
  have hJHalf : d₁+dG/C.order ≤ 1/2 := by
    have h := (div_le_iff₀ hα).mp (show (d₁+dG/C.order)/alpha ≤ 1 by
      linarith only [hJReg,div_nonneg h₂ hβD.le,hσ])
    norm_num [alpha] at h
    linarith
  obtain ⟨hMass₀,hMass₁⟩ := dense_host_quadratic_mass J hJD hJHalf
  obtain ⟨w,q,hwLoad,hwOpt,hwG,hwCap,hq⟩ := exists_diffuse_gibbs_optimizer_with_potential_bound
    C hCclassical h₁ h₂ hσ hσ₁ hFin hReg
  obtain ⟨y,r,hyLoad,hyOpt,hyG,hyCap,hr⟩ := exists_diffuse_gibbs_optimizer_with_potential_bound
    J hJD hJ₁ h₂ (by positivity : 0 < σ/2) (by linarith : σ/2 ≤ 1) hFin hJReg
  have hy (T : Face J) : 0 < y T ∧ y T ≤ W/J.order :=
    ⟨(div_pos (Real.exp_pos _) hn₀).trans_le (hyCap T).1,(hyCap T).2⟩
  have hw (T : Face C) : 1/(K*C.order) ≤ w T ∧ w T ≤ K/C.order := by
    have hK₁ : Real.exp (6*p) ≤ K := le_max_left _ _
    have hK₂ : Real.exp (3*p) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨?_,(hwCap T).2.trans (div_le_div_of_nonneg_right hK₂ hn₀.le)⟩
    calc
      _ = (1/K)/C.order := by ring
      _ ≤ Real.exp (-(6*p))/C.order := div_le_div_of_nonneg_right
        (by rw [Real.exp_neg,← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hK₁) hn₀.le
      _ ≤ _ := by simpa only [p,neg_mul] using (hwCap T).1
  have hwPos (T : Face C) : 0 < w T := (div_pos zero_lt_one (mul_pos hK₀ hn₀)).trans_le (hw T).1
  have hp (e : UnorderedEdge C) : |q e| ≤ P :=
    (hq e).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hr' (e : UnorderedEdge J) : |r e| ≤ B :=
    (hr e).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hStable := sparse_deletion_normalized_entropy_stability C J hCclassical h₁ h₂ hσ hσ₁ hFin
    hK hP hReg hG hF hD (le_refl 0) hNLoss hFLoss
    (by simpa only [zero_div,add_zero,div_div,mul_comm alpha C.order] using hδ') hRepair w q hw hp hwLoad hwG
    y (fun T => (hy T).1) hyLoad hyOpt
  obtain ⟨heLoss₀,heLoss₁⟩ := skeleton_edge_loss C J hG hNLoss
  have hTransfer := transfer_counting_entropy C J w y hwLoad hyLoad hn₁ heLoss₀ heLoss₁ hStable
  have hHostE : edges (TypedEncoding.host C) = C.graph.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [TypedTriangle.edges,mem_filter,mem_univ,true_and,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      rfl
  have hCount := hLower C J (by simpa using hN₂) hMass₀ hMass₁ X A hF (by rwa [hHostE])
    hX hA hXA hPhys (by
      simpa only [show J.order = C.order from rfl] using hCandidates) hAbsorb y r hy hyLoad hyG hr'
  have hLog : 0 ≤ Real.log C.order := Real.log_nonneg hn₁
  have hPow : C.order^(2-a) ≤ C.order^(2-ζ) :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hScale : C.order*C.order^(1-ζ) = C.order^(2-ζ) := by
    calc
      _ = C.order^(1 : ℝ)*C.order^(1-ζ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; ring
  have hErrC : (Real.log C.order+1)*C.order^(2-ζ) ≤ 2*C.order^(2-s) := by
    simpa only [hOrd,show (1 : ℝ)+1=2 by norm_num] using hErr n hN₄
  have hBudget : L*C.order*(2*dG+0)+(C.order*dG/2)*Real.log C.order/3+
      (7*Real.log C.order+7+6*B)*C.order^(2-a) ≤ (2*M)*C.order^(2-s) := by
    have hb := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 7*Real.log C.order+7+6*B by positivity)
    have he := mul_le_mul_of_nonneg_left hErrC hM.le
    have hcoeff : 2*U*L + U*Real.log C.order/6 + (7*Real.log C.order+7+6*B) ≤
        M*(Real.log C.order+1) := by
      have hconstant : 7+6*B+2*U*L ≤ M := le_max_left _ _
      have hlogCoeff : 7+U/6 ≤ M := le_max_right _ _
      have hlogTerm := mul_le_mul_of_nonneg_right hlogCoeff hLog
      nlinarith only [hconstant,hlogTerm]
    have hc := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn₀.le (2-ζ))
    dsimp only [dG]
    have hR (a b : ℝ) : a * (C.order * (U*C.order^(1-ζ))) * b =
        a*U*C.order^(2-ζ)*b := by rw [← hScale]; ring
    have hs₁' := hR (2*L) 1
    have hs₂' := hR (1/6) (Real.log C.order)
    nlinarith only [hb,he,hc,hs₁',hs₂']
  rw [hInst]
  refine ⟨w,hwPos,hwLoad,hwOpt,?_⟩
  rw [show J.order = C.order from rfl] at hCount
  dsimp only [L] at hBudget
  linarith only [hTransfer,hCount,hBudget]

end
end DLP

#print axioms DLP.paperB_uniform_lower
