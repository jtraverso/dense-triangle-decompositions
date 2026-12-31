module

public import R10UnorderedIncidence
public import R10NormalizedMass
public import R10GlobalBudget
public import DLP.LocalCounts
public import RequestProject.TypedTriangle.Packing

@[expose] public section

noncomputable section
namespace DLP.R10
open Finset Classical SimpleGraph TypedTriangle ComplexIncidence OptimizedAnalytic

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem unordered_column_sum (C : Complex V) (t : Face C) :
    ∑ e, unorderedMatrix C e t = 3 := by
  let f : UnorderedEdge C ↪ Sym2 V := ⟨Subtype.val,Subtype.val_injective⟩
  let S := (univ : Finset (UnorderedEdge C)).filter fun e => e.val ∈ triEdges t.val
  have hsub : triEdges t.val ⊆ C.graph.edgeFinset := by
    have hallowed := (TypedEncoding.isAllowed_iff C t.val).mpr t.property
    intro e he
    have he' := triEdges_subset_edges hallowed he
    exact mem_edgeFinset.mpr ((mem_filter.mp he').2)
  have hmap : S.map f = triEdges t.val := by
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_map.mp he
      exact (mem_filter.mp ha).2
    · intro he
      exact mem_map.mpr ⟨⟨e,hsub he⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have hcard : S.card = 3 := by
    rw [← card_map f,hmap]
    exact card_triEdges_three (C.face_valid t.val t.property).card_eq
  calc
    _ = ∑ _e ∈ S, (1 : ℝ) := by simp only [S,unorderedMatrix,sum_filter]
    _ = _ := by simp [hcard]

theorem unordered_row_sum (C : Complex V) (e : UnorderedEdge C) :
    ∑ t, unorderedMatrix C e t ≤ (Fintype.card V : ℝ) := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ u v =>
    let a : Edge C := ⟨(u,v),mem_edgeFinset.mp he⟩
    have h := unordered_load C (fun _ => 1) a
    simp only [Incidence.load_const,mul_one] at h
    change (∑ t, unorderedMatrix C ⟨s(u,v),he⟩ t) = (Incidence.degree (incidence C) a : ℝ) at h
    rw [h]
    exact_mod_cast degree_le_card C a

/-- Every physical row has the extension margin needed in the local
potential argument, even on the closed optimized DLP triangle. -/
theorem unordered_row_sum_lower (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁/alpha+d₂/beta ≤ 1) (e : UnorderedEdge C) :
    (11/20 : ℝ)*(Fintype.card V : ℝ) ≤ ∑ t, unorderedMatrix C e t := by
  have hform : d₁/alpha+d₂/beta = (637*d₁+500*d₂)/137 := by
    unfold alpha beta
    ring
  rw [hform] at hregion
  have hm : (11/20 : ℝ) ≤ 1-2*d₁-d₂ := by linarith
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv := mem_edgeFinset.mp he
    have h := unordered_load C (fun _ => 1) (⟨(u,v),huv⟩ : Edge C)
    rw [Incidence.load_const, degree_eq_link_card] at h
    simp only [mul_one] at h
    rw [h]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans
      (C.link_card_lower hC huv)

/-- A fractional seed and the Gibbs optimizer on a DLP host satisfy the
global potential and absolute-log bounds on the same physical rows. -/
theorem host_global_gibbs_budget (C : Complex V) {d₁ d₂ σ K : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : d₁/alpha+d₂/beta ≤ 1-σ)
    (p m : Face C → ℝ) (potential : UnorderedEdge C → ℝ)
    (hK : 1 ≤ K) (hp : ∀ t, 1/K ≤ p t ∧ p t ≤ K) (hm : ∀ t, 0 < m t)
    (hpLoad : ∀ e, ∑ t, unorderedMatrix C e t*p t = Fintype.card V)
    (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = Fintype.card V)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*potential e) :
    (∑ t, |Real.log (m t)|) ≤ ((K+1)*(Real.log K+1)+1)*∑ t, p t ∧
    (∑ e, |potential e|) ≤ (120/(σ^2*(Fintype.card V : ℝ))) *
      (((K+1)*(Real.log K+1)+1)*∑ t, p t) := by
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  obtain ⟨hpMass,hcard⟩ := normalized_mass_and_card (unorderedMatrix C) p (Fintype.card V)
    (unordered_column_sum C) hpLoad (unordered_row_sum C)
  obtain ⟨hmMass,_⟩ := normalized_mass_and_card (unorderedMatrix C) m (Fintype.card V)
    (unordered_column_sum C) hmLoad (unordered_row_sum C)
  exact global_gibbs_budgets (unorderedMatrix C) p m potential hK (by positivity) hp hm
    (hmMass.trans hpMass.symm) hcard hg (fun e => (hpLoad e).trans (hmLoad e).symm)
    (unordered_signed_repair C hC h₁ h₂ hσ hσ1 hn hregion)

/-- On the optimized domain the normalized Gibbs optimizer satisfies the
global R10 budgets, with the diffuse seed constant (9/σ). -/
theorem exists_host_gibbs_budgets (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : d₁/alpha+d₂/beta ≤ 1-σ) :
    ∃ (x : Face C → ℝ) (q : UnorderedEdge C → ℝ),
      (∀ t, 0 < x t) ∧ (∀ e, ∑ t, unorderedMatrix C e t*x t = 1) ∧
      (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) →
        (∀ e, ∑ t, unorderedMatrix C e t*y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      (∀ t, Real.log ((Fintype.card V : ℝ)*x t) = ∑ e, unorderedMatrix C e t*q e) ∧
      (∑ t, |Real.log ((Fintype.card V : ℝ)*x t)|) ≤
        ((9/σ+1)*(Real.log (9/σ)+1)+1) *
        ((Fintype.card V : ℝ)*(Fintype.card (UnorderedEdge C) : ℝ)/3) ∧
      (∑ e, |q e|) ≤ (120/(σ^2*(Fintype.card V : ℝ))) *
        (((9/σ+1)*(Real.log (9/σ)+1)+1) *
        ((Fintype.card V : ℝ)*(Fintype.card (UnorderedEdge C) : ℝ)/3)) := by
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := by
    change 0 < (Fintype.card V : ℝ)
    exact_mod_cast hn
  let K : ℝ := 9/σ
  have hK : 1 ≤ K := (le_div_iff₀ hσ).2 (by linarith)
  obtain ⟨x,⟨hx,hxload,hmax,potential,hpot⟩,_⟩ :=
    unordered_gibbs_optimum C hC h₁ h₂ hσ hσ1 hn hregion
  obtain ⟨q,hq⟩ := normalized_gibbs_potential (unorderedMatrix C) x potential hn'
    hx (unordered_column_sum C) hpot
  let m (t : Face C) := n*x t
  have hlog (t) : Real.log (m t) = ∑ e, unorderedMatrix C e t*q e := by
    exact (congrArg Real.log (hq t)).trans (Real.log_exp _)
  obtain ⟨w,_,_,hw,hl⟩ := Optimized.exists_diffuse_fractional_weights
    C hC h₁ h₂ hσ hσ1 hn hregion
  let seed (t : Face C) := n*w t.val
  have hseed (t) : 1/K ≤ seed t ∧ seed t ≤ K := by
    obtain ⟨hlo,hhi⟩ := hw t.val t.property
    constructor
    · have hK' : K ≠ 0 := by linarith
      calc
        1/K = n*(1/(K*n)) := by field_simp [hn'.ne', hK']
        _ ≤ seed t := mul_le_mul_of_nonneg_left hlo hn'.le
    · change n*w t.val ≤ K
      rw [mul_comm]
      exact (le_div_iff₀ hn').mp hhi
  have hscale (y : Face C → ℝ)
      (hy : ∀ e, ∑ t, unorderedMatrix C e t*y t = 1) (e : UnorderedEdge C) :
      (∑ t, unorderedMatrix C e t*(n*y t)) = n := by
    calc
      _ = ∑ t, n*(unorderedMatrix C e t*y t) :=
        sum_congr rfl (fun t _ => mul_left_comm _ _ _)
      _ = n := by rw [← mul_sum, hy e, mul_one]
  have hsload : ∀ e, ∑ t, unorderedMatrix C e t * w t.val = 1 := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv := mem_edgeFinset.mp he
      rw [unordered_load C (fun t => w t.val) ⟨(u,v),huv⟩,load_eq_sum_faces]
      exact hl u v huv
  have hseedload := hscale (fun t => w t.val) hsload
  obtain ⟨hmass,_⟩ := normalized_mass_and_card (unorderedMatrix C) seed n
    (unordered_column_sum C) hseedload (unordered_row_sum C)
  obtain ⟨hlogs,hpotential⟩ := host_global_gibbs_budget C hC h₁ h₂ hσ hσ1 hn hregion
    seed m q hK hseed (fun t => mul_pos hn' (hx t)) hseedload (hscale x hxload) hlog
  rw [hmass] at hlogs hpotential
  exact ⟨x,q,hx,hxload,hmax,hlog,hlogs,hpotential⟩

end DLP.R10

#print axioms DLP.R10.unordered_column_sum
#print axioms DLP.R10.unordered_row_sum
#print axioms DLP.R10.unordered_row_sum_lower
#print axioms DLP.R10.host_global_gibbs_budget
#print axioms DLP.R10.exists_host_gibbs_budgets
