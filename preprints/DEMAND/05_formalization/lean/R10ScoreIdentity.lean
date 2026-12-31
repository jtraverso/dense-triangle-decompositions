module

public import R10HostBudgets

@[expose] public section

namespace DLP.R10
open Finset ComplexIncidence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full normalized Gibbs score equals the sum of edge potentials
at unit fractional load. -/
theorem gibbs_score_potential_sum (C : Complex V) (x : Face C → ℝ)
    (q : UnorderedEdge C → ℝ) {n : ℝ} (hn : 0 < n) (hx : ∀ t, 0 < x t)
    (hxLoad : ∀ e, ∑ t, unorderedMatrix C e t*x t = 1)
    (hg : ∀ t, Real.log (n*x t) = ∑ e, unorderedMatrix C e t*q e) :
    (∑ e, q e) = (Fintype.card (UnorderedEdge C) : ℝ)/3 * Real.log n -
      ∑ t, Real.negMulLog (x t) := by
  classical
  have hpair := incidence_pairing (unorderedMatrix C) x q
  have hfrac : (∑ e, q e) = ∑ t, x t*Real.log (n*x t) := by
    simpa only [hxLoad,mul_one,← hg] using hpair
  have hmass : (∑ t, x t) = (Fintype.card (UnorderedEdge C) : ℝ)/3 := by
    have h := incidence_pairing (unorderedMatrix C) x (fun _ => (1 : ℝ))
    simp only [hxLoad,unordered_column_sum C,one_mul,mul_one,sum_const,
      card_univ,nsmul_eq_mul,← sum_mul] at h
    linarith
  have hlog (t) := Real.log_mul hn.ne' (hx t).ne'
  rw [hfrac]
  simp only [hlog,mul_add,sum_add_distrib,← sum_mul,hmass,
    Real.negMulLog,neg_mul,sum_neg_distrib,sub_neg_eq_add]

/-- A family of faces covering each physical edge once has precisely the
Gibbs log score of the fractional optimizer, in normalized coordinates. -/
theorem exact_cover_gibbs_score (C : Complex V) (x : Face C → ℝ)
    (q : UnorderedEdge C → ℝ) (S : Finset (Face C)) {n : ℝ}
    (hn : 0 < n) (hx : ∀ t, 0 < x t)
    (hxLoad : ∀ e, ∑ t, unorderedMatrix C e t*x t = 1)
    (hSLoad : ∀ e, ∑ t ∈ S, unorderedMatrix C e t = 1)
    (hg : ∀ t, Real.log (n*x t) = ∑ e, unorderedMatrix C e t*q e) :
    ∑ t ∈ S, Real.log (n*x t) =
      (Fintype.card (UnorderedEdge C) : ℝ)/3 * Real.log n -
        ∑ t, Real.negMulLog (x t) := by
  classical
  have hscore : (∑ t ∈ S, Real.log (n*x t)) = ∑ e, q e := by
    simp only [hg]
    rw [sum_comm]
    simp only [← sum_mul, hSLoad, one_mul]
  exact hscore.trans (gibbs_score_potential_sum C x q hn hx hxLoad hg)

/-- A partial cover sampled from its own exact Gibbs optimizer has a
deterministic score error controlled by the number of uncovered rows.
The score discrepancy is exactly their missing potential mass. -/
theorem partial_cover_gibbs_score (C : Complex V) (x : Face C → ℝ)
    (q : UnorderedEdge C → ℝ) (S : Finset (Face C)) (U : Finset (UnorderedEdge C)) {n P : ℝ}
    (hn : 0 < n) (hx : ∀ t, 0 < x t)
    (hxLoad : ∀ e, ∑ t, unorderedMatrix C e t*x t = 1)
    (hSLoad : ∀ e, ∑ t ∈ S, unorderedMatrix C e t = if e ∈ U then 0 else 1)
    (hg : ∀ t, Real.log (n*x t) = ∑ e, unorderedMatrix C e t*q e)
    (hP : ∀ e, |q e| ≤ P) :
    let target := (Fintype.card (UnorderedEdge C) : ℝ)/3 * Real.log n -
      ∑ t, Real.negMulLog (x t)
    (∑ t ∈ S, Real.log (n*x t)) = target-∑ e ∈ U, q e ∧
      |(∑ t ∈ S, Real.log (n*x t))-target| ≤ (U.card : ℝ)*P := by
  classical
  intro target
  have hscore : (∑ t ∈ S, Real.log (n*x t)) = ∑ e, if e ∈ U then 0 else q e := by
    simp only [hg]
    rw [sum_comm]
    simp only [← sum_mul,hSLoad,ite_mul,one_mul,zero_mul]
  have htotal : (∑ e, q e) = target := gibbs_score_potential_sum C x q hn hx hxLoad hg
  have hsplit : (∑ e, q e) = (∑ e ∈ U, q e)+(∑ e, if e ∈ U then 0 else q e) := by
    have h := sum_filter_add_sum_filter_not (univ : Finset (UnorderedEdge C)) (fun e => e ∈ U) q
    simpa only [filter_mem_eq_inter,univ_inter,sum_filter,ite_not] using h.symm
  have hdet : (∑ t ∈ S, Real.log (n*x t)) = target-∑ e ∈ U, q e := by linarith
  refine ⟨hdet,?_⟩
  rw [hdet,sub_sub_cancel_left,abs_neg]
  calc
    _ ≤ ∑ e ∈ U, |q e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ U, P := sum_le_sum (fun _ _ => hP _)
    _ = _ := by simp [nsmul_eq_mul]

end DLP.R10

#print axioms DLP.R10.exact_cover_gibbs_score
#print axioms DLP.R10.partial_cover_gibbs_score
