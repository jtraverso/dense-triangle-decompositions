module

public import R10PhysicalLocalBudget
public import R10StarLinkLog

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

private theorem matrix_nonneg (C : Complex V) (e : UnorderedEdge C) (t : Face C) :
    0 ≤ unorderedMatrix C e t := by
  unfold unorderedMatrix
  split <;> norm_num

private theorem gibbs_lower_potential_of_upper (C : Complex V) (m : Face C → ℝ)
    (p : UnorderedEdge C → ℝ) (hm : ∀ t, 0 < m t)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    {U : ℝ} (hU : ∀ e, p e ≤ U) (u : V) (e : UnorderedEdge C) :
    -2*U ≤ p e := by
  let A := unorderedMatrix C
  let F := (univ : Finset (UnorderedEdge C)).erase e
  have hon (t : Face C) (ht : A e t = 1) : Real.log (m t) ≤ p e+2*U := by
    have hsumA : (∑ j ∈ F, A j t)+1 = 3 := by
      rw [← ht,sum_erase_add _ _ (mem_univ e)]
      exact unordered_column_sum C t
    have hrem : (∑ j ∈ F, A j t*p j) ≤ (∑ j ∈ F, A j t)*U := by
      rw [sum_mul]
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hU j) (matrix_nonneg C j t))
    have hdecomp : (∑ j ∈ F, A j t*p j)+p e = Real.log (m t) := by
      rw [← one_mul (p e),← ht,sum_erase_add _ _ (mem_univ e)]
      exact (hg t).symm
    have htwo : (∑ j ∈ F, A j t) = 2 := by linarith only [hsumA]
    rw [htwo] at hrem
    linarith only [hrem,hdecomp]
  have hrow : C.order ≤ C.order*Real.exp (p e+2*U) := calc
    _ = ∑ t, A e t*m t := (hload e).symm
    _ ≤ ∑ t, A e t*Real.exp (p e+2*U) := by
      apply sum_le_sum
      intro t _
      have hcases : A e t = 0 ∨ A e t = 1 := by
        dsimp only [A,unorderedMatrix]
        split <;> simp
      rcases hcases with hzero | hone
      · simp only [hzero,zero_mul,le_refl]
      · have h := Real.exp_le_exp.mpr (hon t hone)
        rw [Real.exp_log (hm t)] at h
        simpa only [hone,one_mul] using h
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (unordered_row_sum C e) (Real.exp_pos _).le
  have h1 : 1 ≤ Real.exp (p e+2*U) :=
    (mul_le_mul_iff_of_pos_left (C.order_pos u)).mp (by simpa only [mul_one] using hrow)
  have hz := Real.exp_le_exp.mp (by simpa only [Real.exp_zero] using h1 :
    Real.exp 0 ≤ Real.exp (p e+2*U))
  linarith

def localLogBudgetFactor (K L : ℝ) : ℝ :=
  K*((Real.log K+4)/2+17*K*L)+(Real.log K+2)/2

def uniformPotentialBound (K L : ℝ) : ℝ :=
  Real.log 4+960*(localLogBudgetFactor K L+L)

/-- A normalized Gibbs family on the actual DLP host is uniformly diffuse.
The input scalar L bounds the global potential mass by L times the square
of the host order. The output constants depend only on the two budgets. -/
theorem physical_gibbs_uniform (C : Complex V) {d₁ d₂ K L : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁/OptimizedAnalytic.alpha+d₂/OptimizedAnalytic.beta ≤ 1)
    (u₀ : V) (seed m : Face C → ℝ) (p : UnorderedEdge C → ℝ) (hK : 1 ≤ K)
    (hs : ∀ t, 1/K ≤ seed t ∧ seed t ≤ K) (hm : ∀ t, 0 < m t)
    (hsLoad : ∀ e, ∑ t, unorderedMatrix C e t*seed t = C.order)
    (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    (hbudget : (∑ e, |p e|) ≤ L*C.order^2) :
    (∀ e, -2*uniformPotentialBound K L ≤ p e ∧ p e ≤ uniformPotentialBound K L) ∧
    ∀ t, Real.exp (-6*uniformPotentialBound K L) ≤ m t ∧
      m t ≤ Real.exp (3*uniformPotentialBound K L) := by
  let D := localLogBudgetFactor K L
  let S := 60*(D+L)
  let U := uniformPotentialBound K L
  have hUeq : U = Real.log 4+16*S := by
    dsimp only [U,uniformPotentialBound,S,D]
    ring
  let s := averageIncidentPotential C p
  have hK' : 0 ≤ K := by linarith
  have hlocal (u : V) : (∑ t ∈ faceStar C u, |Real.log (m t)|) ≤ D*C.order^2 := by
    have h := physical_local_log_budget C hC h₂ hregion seed m p hK hs hm hsLoad hmLoad hg u
    have hb := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 17*K*K by positivity)
    dsimp only [D,localLogBudgetFactor]
    nlinarith only [h,hb]
  have hAve (u : V) : s u ≤ S := by
    have h := incident_average_le_log_budget C hC h₂ hregion m p hg u
    change ((∑ a ∈ C.nbrs u, |physicalPotential C p u a|)/C.order) ≤ S
    apply (div_le_iff₀ (C.order_pos u)).mpr
    apply (mul_le_mul_iff_of_pos_left (C.order_pos u)).mp
    dsimp only [S]
    linarith only [h,hlocal u,hbudget,
      (show C.order*(60*(D+L)*C.order) = 60*(D*C.order^2+L*C.order^2) by ring).le]
  have hstar (u : V) : (∑ v ∈ C.nbrs u, |physicalPotential C p u v|) ≤ C.order*s u := by
    dsimp [s,averageIncidentPotential]
    rw [mul_comm,div_mul_cancel₀ _ (C.order_pos u).ne']
  have hup (e : UnorderedEdge C) : p e ≤ U := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ a b =>
      have hab : C.graph.Adj a b := mem_edgeFinset.mp hj
      have h := physical_potential_le_of_star_bounds C hC h₂ hregion m p hm hmLoad hg a b hab
        (average_incident_potential_nonneg C p a) (average_incident_potential_nonneg C p b)
        (hstar a) (hstar b)
      rw [physicalPotential,dite_eq_left hab] at h
      change p ⟨s(a,b),hj⟩ ≤ U
      rw [hUeq]
      linarith only [h,hAve a,hAve b]
  have hlo := gibbs_lower_potential_of_upper C m p hm hmLoad hg hup u₀
  refine ⟨fun e => ⟨hlo e,hup e⟩,fun t => ?_⟩
  have hl : (-2*U)*3 ≤ Real.log (m t) := by
    rw [hg t,← unordered_column_sum C t, mul_sum]
    exact sum_le_sum (fun e _ => by
      rw [mul_comm (-2*U)]
      exact mul_le_mul_of_nonneg_left (hlo e) (matrix_nonneg C e t))
  have hu : Real.log (m t) ≤ 3*U := by
    rw [hg t,← unordered_column_sum C t,sum_mul]
    exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hup e) (matrix_nonneg C e t))
  constructor
  · have h := Real.exp_le_exp.mpr (show -6*U ≤ Real.log (m t) by linarith only [hl])
    simpa only [Real.exp_log (hm t)] using h
  · have h := Real.exp_le_exp.mpr hu
    simpa only [Real.exp_log (hm t)] using h

end
end DLP.R10

#print axioms DLP.R10.physical_gibbs_uniform
