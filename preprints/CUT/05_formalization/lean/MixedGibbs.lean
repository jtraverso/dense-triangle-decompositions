import DiffuseBox
import R10DiffuseOptimum
import R10PhysicalGibbsUpper
import Mathlib.Tactic

/- Adapted from the R10 formalization in Paper B. -/
noncomputable section
namespace DLP.R10
open Finset Classical SimpleGraph ComplexIncidence LiuBridge

-- The internal parameter σ reserves one fourth of the mixed slack.
section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem mixed_cap_radius {σ : ℝ} (hs : 0 < σ) (hs1 : σ ≤ 1) :
    σ/9 ≤ 174*σ/(500+201*σ) := by
  rw [le_div_iff₀ (by positivity : 0 < 500+201*σ)]
  nlinarith [mul_le_mul_of_nonneg_left hs1 hs.le]

theorem mixed_seed (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (_h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : 4*d₁+3*d₂ ≤ 1-4*σ) :
    ∃ w : Finset V → ℝ,
      (∀ t ∈ C.faces, 1/((9/σ)*C.order) ≤ w t ∧ w t ≤ (9/σ)/C.order) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = 1 := by
  have hn' : 0 < C.order := by unfold Complex.order; exact_mod_cast hn
  obtain ⟨w,hw,hl⟩ := diffuse_split C hC h₁ hσ.le hσ (ρ := 0) (by norm_num)
    (a := σ/9) (by positivity) hn' (by linarith) (by simpa using mixed_cap_radius hσ hσ1)
    (fun _ => 1) (by intros; norm_num)
  refine ⟨extendWeight C w,?_,?_⟩
  · intro t ht
    have hc : σ/9+(1+σ)*(1+0)/σ ≤ 9/σ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hσ1 hσ.le]
    have hh := hw ⟨t,ht⟩
    simp only [extendWeight, dite_eq_left ht]
    exact ⟨le_trans (by apply le_of_eq; field_simp) hh.1,
      hh.2.trans (div_le_div_of_nonneg_right hc hn'.le)⟩
  · intro u v huv
    exact (load_eq_sum_faces_extend C w ⟨(u,v),huv⟩).symm.trans (hl ⟨(u,v),huv⟩)

theorem mixed_bounded_demand_of_density (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (_h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : 4*d₁+3*d₂ ≤ 1-4*σ)
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ σ/20) :
    ∃ w : Face C → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 12/(σ * (Fintype.card V : ℝ))) ∧
      ∀ e : Edge C, Incidence.load (incidence C) w e = b s(e.val.1,e.val.2) := by
  have hn' : 0 < C.order := by unfold Complex.order; exact_mod_cast hn
  obtain ⟨w,hw,hl⟩ := bounded_box C hC h₁ hσ.le hσ (B := 2) (by norm_num)
    hn' (by linarith) b (fun u v huv => (hb u v huv).trans (by linarith [mixed_cap_radius hσ hσ1]))
    (fun u v huv => by linarith [(abs_le.mp (hb u v huv)).2])
  refine ⟨w,fun t => ⟨(hw t).1,(hw t).2.trans ?_⟩,hl⟩
  change _ ≤ 12/(σ*C.order)
  field_simp
  linarith

end
theorem mixed_signed_repair_of_density {V : Type*} [Fintype V] [DecidableEq V]
    (C : Complex V) {d₁ d₂ σ : ℝ} (hC : C.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hn : 0 < Fintype.card V) (hregion : 4*d₁+3*d₂ ≤ 1-4*σ)
    (z : Sym2 V → ℝ) (hz : ∀ u v, C.graph.Adj u v → |z s(u,v)| ≤ 1) :
    ∃ w : Face C → ℝ,
      (∀ t, |w t| ≤ 120/(σ^2 * (Fintype.card V : ℝ))) ∧
      ∀ e : Edge C, Incidence.load (incidence C) w e = z s(e.val.1,e.val.2) := by
  let r := σ/20
  let n : ℝ := Fintype.card V
  have hr : 0 < r := by dsimp [r]; positivity
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hscale (u v : V) (huv : C.graph.Adj u v) : |r*z s(u,v)| ≤ r := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hz u v huv)
  obtain ⟨p,hp,hpl⟩ := mixed_bounded_demand_of_density C hC h₁ h₂ hσ hσ1 hn hregion
    (fun e => 1+r*z e) (fun u v huv => by simpa only [add_sub_cancel_left] using hscale u v huv)
  obtain ⟨m,hm,hml⟩ := mixed_bounded_demand_of_density C hC h₁ h₂ hσ hσ1 hn hregion
    (fun e => 1-r*z e) (fun u v huv => by
      change |1-r*z s(u,v)-1| ≤ r
      rw [show 1-r*z s(u,v)-1 = -(r*z s(u,v)) by ring, abs_neg]
      exact hscale u v huv)
  refine ⟨fun t => (p t-m t)/(2*r),?_,?_⟩
  · intro t
    have hdiff : |p t-m t| ≤ 12/(σ*n) :=
      abs_le.mpr ⟨by linarith [(hp t).1,(hm t).2], by linarith [(hm t).1,(hp t).2]⟩
    rw [abs_div, abs_of_pos (show 0 < 2*r by positivity)]
    calc
      _ ≤ (12/(σ*n))/(2*r) := div_le_div_of_nonneg_right hdiff (by positivity)
      _ = _ := by
        dsimp only [r,n]
        field_simp [hσ.ne', hn'.ne']
        ring
  · intro e
    rw [Incidence.load_div]
    have hsub : Incidence.load (incidence C) (fun t => p t-m t) e =
        Incidence.load (incidence C) p e - Incidence.load (incidence C) m e := by
      simp only [Incidence.load_eq_sum_filter, sum_sub_distrib]
    rw [hsub,hpl,hml]
    field_simp [hr.ne']
    ring


section
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [DecidableEq V] in
private theorem mixed_exists_orientation (C : Complex V) (e : UnorderedEdge C) :
    ∃ a : Edge C, s(a.val.1,a.val.2) = e.val := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨⟨(u,v), mem_edgeFinset.mp he⟩,rfl⟩


theorem mixed_unordered_signed_repair (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : 4*d₁+3*d₂ ≤ 1-4*σ)
    (z : UnorderedEdge C → ℝ) (hz : ∀ e, |z e| ≤ 1) :
    ∃ w : Face C → ℝ, (∀ t, |w t| ≤ 120/(σ^2 * (Fintype.card V : ℝ))) ∧
      ∀ e, (∑ t, unorderedMatrix C e t * w t) = z e := by
  let b (e : Sym2 V) := if h : e ∈ C.graph.edgeFinset then z ⟨e,h⟩ else 0
  have hb (u v : V) (huv : C.graph.Adj u v) : |b s(u,v)| ≤ 1 := by
    have he : s(u,v) ∈ C.graph.edgeFinset := mem_edgeFinset.mpr huv
    simpa only [b, dite_eq_left he] using hz ⟨s(u,v),he⟩
  obtain ⟨w,hw,hl⟩ := mixed_signed_repair_of_density C hC h₁ h₂ hσ hσ1 hn hregion b hb
  refine ⟨w,hw,fun e => ?_⟩
  obtain ⟨a,ha⟩ := mixed_exists_orientation C e
  have he : (⟨s(a.val.1,a.val.2),mem_edgeFinset.mpr a.property⟩ : UnorderedEdge C) = e :=
    Subtype.ext ha
  rw [← he,unordered_load,hl]
  exact dite_eq_left (mem_edgeFinset.mpr a.property)


theorem mixed_unordered_gibbs_optimum (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : 4*d₁+3*d₂ ≤ 1-4*σ) :
    ∃! x : Face C → ℝ, (∀ t, 0 < x t) ∧ (∀ e, ∑ t, unorderedMatrix C e t * x t = 1) ∧
      (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, unorderedMatrix C e t * y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      ∃ p : UnorderedEdge C → ℝ, ∀ t, Real.log (x t)+1 = ∑ e, unorderedMatrix C e t*p e := by
  obtain ⟨w,hw,hl⟩ := mixed_seed
    C hC h₁ h₂ hσ hσ1 hn hregion
  refine existsUnique_gibbs_entropy_maximizer (unorderedMatrix C)
    (fun e t => by unfold unorderedMatrix; split <;> norm_num)
    (unordered_column_nonempty C) (fun t => w t.val)
    (fun t => ?_) (fun e => ?_)
  · have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
    exact (by positivity : 0 < 1/((9/σ)*(Fintype.card V : ℝ))).trans_le (hw t.val t.property).1
  · obtain ⟨a,ha⟩ := mixed_exists_orientation C e
    have he : (⟨s(a.val.1,a.val.2),mem_edgeFinset.mpr a.property⟩ : UnorderedEdge C) = e :=
      Subtype.ext ha
    rw [← he, unordered_load, load_eq_sum_faces]
    exact hl a.val.1 a.val.2 a.property


theorem mixed_host_global_gibbs_budget (C : Complex V) {d₁ d₂ σ K : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : 4*d₁+3*d₂ ≤ 1-4*σ)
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
    (mixed_unordered_signed_repair C hC h₁ h₂ hσ hσ1 hn hregion)


theorem mixed_exists_host_gibbs_budgets (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : 4*d₁+3*d₂ ≤ 1-4*σ) :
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
    mixed_unordered_gibbs_optimum C hC h₁ h₂ hσ hσ1 hn hregion
  obtain ⟨q,hq⟩ := normalized_gibbs_potential (unorderedMatrix C) x potential hn'
    hx (unordered_column_sum C) hpot
  let m (t : Face C) := n*x t
  have hlog (t) : Real.log (m t) = ∑ e, unorderedMatrix C e t*q e := by
    exact (congrArg Real.log (hq t)).trans (Real.log_exp _)
  obtain ⟨w,hw,hl⟩ := mixed_seed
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
  obtain ⟨hlogs,hpotential⟩ := mixed_host_global_gibbs_budget C hC h₁ h₂ hσ hσ1 hn hregion
    seed m q hK hseed (fun t => mul_pos hn' (hx t)) hseedload (hscale x hxload) hlog
  rw [hmass] at hlogs hpotential
  exact ⟨x,q,hx,hxload,hmax,hlog,hlogs,hpotential⟩


end
private theorem mixed_large_coordinates_card {T : Type*} [DecidableEq T]
    (F : Finset T) (w : T → ℝ) {n s : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s)
    (hbudget : ∑ t ∈ F, |w t| ≤ n*s) :
    ((F.filter fun t => 8*s < |w t|).card : ℝ) ≤ n/8 := by
  classical
  let B := F.filter fun t => 8*s < |w t|
  have sub : B ⊆ F := filter_subset _ _
  rcases eq_or_lt_of_le hs with hs0 | hsp
  · subst s
    have hB : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hlarge := (mem_filter.mp ht).2
      have hsmall := (single_le_sum (f := fun t => |w t|)
        (fun j _ => abs_nonneg (w j)) (sub ht)).trans hbudget
      linarith only [hlarge,hsmall]
    change (B.card : ℝ) ≤ n/8
    rw [hB, card_empty, Nat.cast_zero]
    linarith
  · have hc : (B.card : ℝ)*(8*s) ≤ n*s := calc
      _ = ∑ _t ∈ B, 8*s := by simp
      _ ≤ ∑ t ∈ B, |w t| := sum_le_sum fun _ ht => (mem_filter.mp ht).2.le
      _ ≤ ∑ t ∈ F, |w t| := sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => abs_nonneg (w t))
      _ ≤ _ := hbudget
    change (B.card : ℝ) ≤ n/8
    apply (mul_le_mul_iff_of_pos_right hsp).mp
    nlinarith only [hc]


theorem mixed_potential_le_log_four_of_endpoint_budgets {T : Type*} [Fintype T] [DecidableEq T]
    (F : Finset T) (u v : T → ℝ) (potential : ℝ) {n s₁ s₂ : ℝ}
    (hn : 0 < n) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hF : (1/2 : ℝ)*n ≤ F.card)
    (h₁ : ∑ t ∈ F, |u t| ≤ n*s₁) (h₂ : ∑ t ∈ F, |v t| ≤ n*s₂)
    (hload : ∑ t ∈ F, Real.exp (potential+u t+v t) ≤ n) :
    potential ≤ Real.log 4 + 8*(s₁+s₂) := by
  classical
  let B₁ := F.filter fun t => 8*s₁ < |u t|
  let B₂ := F.filter fun t => 8*s₂ < |v t|
  let Q := F \ (B₁ ∪ B₂)
  have hB₁ : (B₁.card : ℝ) ≤ n/8 := mixed_large_coordinates_card F u hn.le hs₁ h₁
  have hB₂ : (B₂.card : ℝ) ≤ n/8 := mixed_large_coordinates_card F v hn.le hs₂ h₂
  have hbad : (((B₁ ∪ B₂).card : ℕ) : ℝ) ≤ B₁.card + B₂.card := by
    exact_mod_cast card_union_le B₁ B₂
  have hQ : n/4 ≤ (Q.card : ℝ) := by
    have h := card_sdiff_lower F (B₁ ∪ B₂)
    change (F.card : ℝ) - (B₁ ∪ B₂).card ≤ Q.card at h
    linarith only [h,hF,hbad,hB₁,hB₂,hn.le]
  have hterm (t : T) (ht : t ∈ Q) :
      Real.exp (potential-8*(s₁+s₂)) ≤ Real.exp (potential+u t+v t) := by
    obtain ⟨htF,htbad⟩ := mem_sdiff.mp ht
    have hu : ¬ 8*s₁ < |u t| := fun h => htbad (mem_union_left _ (mem_filter.mpr ⟨htF,h⟩))
    have hv : ¬ 8*s₂ < |v t| := fun h => htbad (mem_union_right _ (mem_filter.mpr ⟨htF,h⟩))
    apply Real.exp_le_exp.mpr
    linarith only [(abs_le.mp (le_of_not_gt hu)).1, (abs_le.mp (le_of_not_gt hv)).1]
  have he : n/4*Real.exp (potential-8*(s₁+s₂)) ≤ n := calc
    _ ≤ (Q.card : ℝ)*Real.exp (potential-8*(s₁+s₂)) :=
      mul_le_mul_of_nonneg_right hQ (Real.exp_pos _).le
    _ = ∑ _t ∈ Q, Real.exp (potential-8*(s₁+s₂)) := by simp
    _ ≤ ∑ t ∈ Q, Real.exp (potential+u t+v t) := sum_le_sum hterm
    _ ≤ ∑ t ∈ F, Real.exp (potential+u t+v t) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun t _ _ => (Real.exp_pos _).le)
    _ ≤ _ := hload
  have hexp : Real.exp (potential-8*(s₁+s₂)) ≤ 4 := by
    apply (mul_le_mul_iff_of_pos_left hn).mp
    nlinarith only [he]
  have hlog := Real.exp_le_exp.mp (hexp.trans_eq (Real.exp_log (by norm_num : (0:ℝ)<4)).symm)
  linarith only [hlog]



variable {V : Type*} [Fintype V]
private theorem mixed_link (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (hregion : 4*d₁+3*d₂ ≤ 1)
    (u v : V) (huv : C.graph.Adj u v) :
    (1/2:ℝ)*C.order ≤ (C.link u v).card ∧
    (11/20:ℝ)*C.degree u ≤ (C.link u v).card := by
  have hi : C.degree u + C.degree v - C.order ≤ ((C.common u v).card : ℝ) :=
    card_inter_lower (C.nbrs u) (C.nbrs v)
  have he : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card :=
    by exact_mod_cast C.missing_card_add_link u v
  constructor <;> linarith only [hi,he,hC.degree u,hC.degree v,hC.missing u v huv,
    C.order_nonneg, Nat.cast_nonneg (α := ℝ) (C.missing u v).card,
    mul_le_mul_of_nonneg_right hregion C.order_nonneg]

theorem mixed_physical_link_inversion (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hregion : 4*d₁+3*d₂ ≤ 1)
    (u : V) (label : StarNeighbor C u → ℝ) :
    (∑ a, |label a|) ≤ (40/C.order) *
      ∑ a, ∑ b ∈ (physicalLink C u).neighborFinset a, |label a+label b| := by
  have hn := C.order_pos u
  have hd : 3*C.order ≤ 4*C.degree u := by
    linarith [hC.degree u,mul_nonneg h₂ hn.le,mul_le_mul_of_nonneg_right hregion hn.le]
  have hp : 0 < C.degree u := by linarith
  have hsize : (Fintype.card (StarNeighbor C u) : ℝ) ≤ C.degree u := by
    simp only [StarNeighbor, Fintype.card_coe, Complex.degree, le_refl]
  have hdeg (a : StarNeighbor C u) :
      11/20*C.degree u ≤ (((physicalLink C u).neighborFinset a).card : ℝ) := by
    rw [physicalLink_card]
    exact (mixed_link C hC hregion u a.val (C.mem_nbrs.mp a.property)).2
  apply (dense_link_inversion (physicalLink C u) label hp hsize hdeg).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ hp hn]
  linarith

theorem mixed_physical_potential_le_of_star_bounds (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (_h₂ : 0 ≤ d₂)
    (hregion : 4*d₁+3*d₂ ≤ 1)
    (m : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hm : ∀ t, 0 < m t) (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    (u v : V) (huv : C.graph.Adj u v) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hu : ∑ z ∈ C.nbrs u, |physicalPotential C p u z| ≤ C.order*s₁)
    (hv : ∑ z ∈ C.nbrs v, |physicalPotential C p v z| ≤ C.order*s₂) :
    physicalPotential C p u v ≤ Real.log 4+8*(s₁+s₂) := by

  let e : UnorderedEdge C := ⟨s(u,v),mem_edgeFinset.mpr huv⟩
  have hF := (mixed_link C hC hregion u v huv).1
  have hs (w : V) (hw : w ∈ C.link u v) :
      Real.exp (physicalPotential C p u v+physicalPotential C p u w+
        physicalPotential C p v w) = m (extensionFace C u v w hw) := by
    have ht : C.Tri u v w := C.mem_link.mp hw
    rw [← face_potential_sum C p ht,← hg,Real.exp_log (hm _)]
    rfl
  apply mixed_potential_le_log_four_of_endpoint_budgets (C.link u v)
    (physicalPotential C p u) (physicalPotential C p v) (physicalPotential C p u v)
    (C.order_pos u) hs₁ hs₂ hF
  · exact (sum_le_sum_of_subset_of_nonneg
      ((C.link_subset_common u v).trans inter_subset_left) (fun _ _ _ => abs_nonneg _)).trans hu
  · exact (sum_le_sum_of_subset_of_nonneg
      ((C.link_subset_common u v).trans inter_subset_right) (fun _ _ _ => abs_nonneg _)).trans hv
  · calc
      _ = ∑ z ∈ (C.link u v).attach, Real.exp (physicalPotential C p u v+
          physicalPotential C p u z.val+physicalPotential C p v z.val) :=
        (sum_attach (C.link u v) (fun z => Real.exp (physicalPotential C p u v+
          physicalPotential C p u z+physicalPotential C p v z))).symm
      _ = ∑ z ∈ (C.link u v).attach, m (extensionFace C u v z.val z.property) :=
        sum_congr rfl (fun z _ => hs z.val z.property)
      _ ≤ C.order := le_of_eq ((sum_physical_link C u v huv m).symm.trans (hmLoad e))


theorem mixed_physical_local_log_budget (C : Complex V) {d₁ d₂ K : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : 4*d₁+3*d₂ ≤ 1)
    (seed m : Face C → ℝ) (p : UnorderedEdge C → ℝ) (hK : 1 ≤ K)
    (hs : ∀ t, 1/K ≤ seed t ∧ seed t ≤ K) (hm : ∀ t, 0 < m t)
    (hsLoad : ∀ e, ∑ t, unorderedMatrix C e t*seed t = C.order)
    (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e) (u : V) :
    (∑ t ∈ faceStar C u, |Real.log (m t)|) ≤
      K*((Real.log K+4)*(C.order^2/2)+K*(17*(∑ e, |p e|)))+
        (Real.log K+2)*(C.order^2/2) := by
  let s := averageIncidentPotential C p
  let q := starReference C u s p m
  let S := faceStar C u
  have hu := C.order_pos u
  have hdeg : C.degree u ≤ C.order := by
    unfold Complex.degree Complex.order
    exact_mod_cast card_le_univ (C.nbrs u)
  have hprod : C.degree u*C.order/2 ≤ C.order^2/2 := by
    have h := mul_le_mul_of_nonneg_right hdeg hu.le
    nlinarith only [h]
  have hsize : (Fintype.card (↥S) : ℝ) ≤ C.order^2/2 := by
    rw [Fintype.card_coe]
    have h := star_card_le_normalized_budget C u
    rw [incident_indicator_sum C u] at h
    exact h.trans hprod
  have hmass (w : Face C → ℝ) (hw : ∀ e, ∑ t, unorderedMatrix C e t*w t = C.order) :
      (∑ t : ↥S, w t.val) ≤ C.order^2/2 := by
    calc
      _ = ∑ t ∈ S, w t := by simpa only [attach_eq_univ] using (sum_attach S w)
      _ = C.degree u*C.order/2 := by
        change (∑ t ∈ faceStar C u, w t) = _
        rw [normalized_star_mass C u w hw,incident_indicator_sum C u]
      _ ≤ _ := hprod
  have hs' (v : V) : 0 ≤ s v := average_incident_potential_nonneg C p v
  have hstar (v : V) : (∑ a ∈ C.nbrs v, |physicalPotential C p v a|) ≤ C.order*s v := by
    dsimp [s,averageIncidentPotential]
    rw [mul_comm,div_mul_cancel₀ _ (C.order_pos v).ne']
  have hpu (a b : V) (hab : C.graph.Adj a b) :
      physicalPotential C p a b ≤ Real.log 4+8*(s a+s b) :=
    mixed_physical_potential_le_of_star_bounds C hC h₂ hregion m p hm hmLoad hg a b hab
      (hs' a) (hs' b) (hstar a) (hstar b)
  have hq (t : ↥S) : 0 < q t.val ∧ q t.val ≤ 4 := by
    refine ⟨mul_pos (hm _) (Real.exp_pos _),?_⟩
    obtain ⟨a,b,hT,hf⟩ := star_face_vertices C u t.val t.property
    have hval : t.val = (⟨{u,a,b},hT⟩ : Face C) := Subtype.ext hf
    rw [hval]
    exact star_reference_le_four C u s p m hm hg hpu hT
  have hlog : (∑ t : ↥S, max 0 (-Real.log (q t.val))) ≤ 17*(∑ e, |p e|) := by
    have h := star_reference_negative_log_budget C u s p m hs' hm hg
    change (∑ t ∈ S.attach, max 0 (-Real.log (q t.val))) ≤
      (∑ e, |p e|)+8*C.order*(∑ v, s v) at h
    have htotal := order_mul_sum_average_incident C p u
    change C.order*(∑ v, s v) = 2*(∑ e, |p e|) at htotal
    rw [attach_eq_univ,mul_assoc,htotal] at h
    nlinarith only [h]
  have hsPos (t : Face C) : 0 < seed t :=
    (by positivity : 0 < 1/K).trans_le (hs t).1
  have hkl :
      (∑ t : ↥S, generalizedKL (seed t.val) (m t.val)) ≤
        ∑ t : ↥S, generalizedKL (seed t.val) (q t.val) := by
    have h := physical_star_KL C u seed m (fun e => starReplacement u s e.val-p e)
      hsPos hm (fun e => (hsLoad e).trans (hmLoad e).symm)
    change (∑ t ∈ S, generalizedKL (seed t) (m t)) ≤
      ∑ t ∈ S, generalizedKL (seed t) (q t) at h
    simpa only [← sum_attach S (fun t => generalizedKL (seed t) (m t)),
      ← sum_attach S (fun t => generalizedKL (seed t) (q t)),attach_eq_univ] using h
  have h := local_absolute_log_budget
    (fun t : ↥S => seed t.val) (fun t : ↥S => m t.val) (fun t : ↥S => q t.val) hK
    (fun t => hs t.val) (fun t => hm t.val) hq hsize (hmass seed hsLoad) (hmass m hmLoad) hlog hkl
  calc
    _ = ∑ t : ↥S, |Real.log (m t.val)| := by
      symm
      simpa only [attach_eq_univ] using sum_attach S (fun t => |Real.log (m t)|)
    _ ≤ _ := h


private def mixed_orientedLinkFace (C : Complex V) (u : V) (a : StarNeighbor C u)
    (b : ↥((physicalLink C u).neighborFinset a)) : Face C :=
  ⟨{u,a.val,b.val.val}, ((physicalLink C u).mem_neighborFinset a b.val).mp b.property⟩

private theorem mixed_sum_oriented_link_faces (C : Complex V) (u : V) (w : Face C → ℝ) :
    (∑ a : StarNeighbor C u,
      ∑ b ∈ ((physicalLink C u).neighborFinset a).attach, w (mixed_orientedLinkFace C u a b)) =
      2*(∑ t ∈ faceStar C u, w t) := by
  have h := star_mass_pairing C u w
  rw [incident_sum_neighbors C u (fun e => ∑ t, unorderedMatrix C e t*w t)] at h
  calc
    _ = ∑ a ∈ (C.nbrs u).attach,
        physicalPotential C (fun e => ∑ t, unorderedMatrix C e t*w t) u a.val := by
      rw [attach_eq_univ]
      apply sum_congr rfl
      intro a _
      have ha := C.mem_nbrs.mp a.property
      rw [physicalPotential,dite_eq_left ha,sum_physical_link C u a.val ha w]
      let f (b : ↥((physicalLink C u).neighborFinset a)) : ↥(C.link u a.val) :=
        ⟨b.val.val,C.mem_link.mpr (((physicalLink C u).mem_neighborFinset a b.val).mp b.property)⟩
      apply sum_bij (fun b _ => f b)
      · intro b _
        exact mem_attach _ _
      · intro b _ c _ hbc
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun v : ↥(C.link u a.val) => v.val) hbc
      · intro v _
        have ht := C.mem_link.mp v.property
        let v' : StarNeighbor C u := ⟨v.val,C.mem_nbrs.mpr (C.tri_adj ht).2.1⟩
        let b : ↥((physicalLink C u).neighborFinset a) :=
          ⟨v', ((physicalLink C u).mem_neighborFinset a v').mpr ht⟩
        exact ⟨b,mem_attach _ _,Subtype.ext rfl⟩
      · intro b _
        rfl
    _ = _ := by rw [sum_attach (C.nbrs u)]; exact h


theorem mixed_incident_average_le_log_budget (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : 4*d₁+3*d₂ ≤ 1)
    (m : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e) (u : V) :
    C.order*(∑ a ∈ C.nbrs u, |physicalPotential C p u a|) ≤
      80*((∑ t ∈ faceStar C u, |Real.log (m t)|)+(∑ e, |p e|)) := by
  let label (a : StarNeighbor C u) := physicalPotential C p u a.val
  let z (t : Face C) :=
    |Real.log (m t)|+ (if h : t ∈ faceStar C u then |p (starOpposite C u ⟨t,h⟩)| else 0)
  have hi := mixed_physical_link_inversion C hC h₂ hregion u label
  have hpair :
      (∑ a, ∑ b ∈ (physicalLink C u).neighborFinset a, |label a+label b|) ≤
        2*(∑ t ∈ faceStar C u, z t) := by
    rw [← mixed_sum_oriented_link_faces C u z]
    apply sum_le_sum
    intro a _
    rw [← sum_attach ((physicalLink C u).neighborFinset a) (fun b => |label a+label b|)]
    apply sum_le_sum
    intro b _
    have hT : C.Tri u a.val b.val.val :=
      ((physicalLink C u).mem_neighborFinset a b.val).mp b.property
    let t := mixed_orientedLinkFace C u a b
    have ht : t ∈ faceStar C u :=
      mem_filter.mpr ⟨mem_univ _,by simp [t,mixed_orientedLinkFace]⟩
    have ho : starOpposite C u ⟨t,ht⟩ =
        ⟨s(a.val,b.val.val),mem_edgeFinset.mpr (C.tri_adj hT).2.2⟩ :=
      Subtype.ext (opposite_eq_on_triangle C u ⟨t,ht⟩ hT rfl)
    have hlog := hg t
    change Real.log (m t) = ∑ e, unorderedMatrix C e ⟨{u,a.val,b.val.val},hT⟩*p e at hlog
    rw [face_potential_sum C p hT] at hlog
    have hlast : physicalPotential C p a.val b.val.val = p (starOpposite C u ⟨t,ht⟩) := by
      rw [ho]
      simp only [physicalPotential,dite_eq_left (C.tri_adj hT).2.2]
    change |label a+label b.val| ≤ z t
    dsimp only [z]
    rw [dite_eq_left ht]
    have he : label a+label b.val = Real.log (m t)-p (starOpposite C u ⟨t,ht⟩) := by
      dsimp only [label]
      rw [hlog,hlast]
      ring
    rw [he,sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le (Real.log (m t)) (-p (starOpposite C u ⟨t,ht⟩))
  have hz :
      (∑ t ∈ faceStar C u, z t) ≤ (∑ t ∈ faceStar C u, |Real.log (m t)|)+(∑ e, |p e|) := by
    rw [← sum_attach (faceStar C u) z]
    have h :
        (∑ t ∈ (faceStar C u).attach, z t.val) =
          (∑ t ∈ (faceStar C u).attach, |Real.log (m t.val)|)+
            (∑ t ∈ (faceStar C u).attach, |p (starOpposite C u t)|) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun t _ => by simp only [z,dite_eq_left t.property])
    rw [h,sum_attach (faceStar C u) (fun t => |Real.log (m t)|)]
    linarith only [star_opposite_absolute_budget C u p]
  have hleft : (∑ a : StarNeighbor C u, |label a|) =
      ∑ a ∈ C.nbrs u, |physicalPotential C p u a| := by
    simpa only [attach_eq_univ] using
      (sum_attach (C.nbrs u) (fun a => |physicalPotential C p u a|))
  have hu := C.order_pos u
  have hscale := mul_le_mul_of_nonneg_left hi hu.le
  have hcancel : C.order*(40/C.order) = 40 := by field_simp [hu.ne']
  rw [hleft,← mul_assoc,hcancel] at hscale
  linarith only [hscale,hpair,hz]


private theorem mixed_matrix_nonneg (C : Complex V) (e : UnorderedEdge C) (t : Face C) :
    0 ≤ unorderedMatrix C e t := by
  unfold unorderedMatrix
  split <;> norm_num

private theorem mixed_gibbs_lower_potential_of_upper (C : Complex V) (m : Face C → ℝ)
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
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hU j) (mixed_matrix_nonneg C j t))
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


def mixed_uniformPotentialBound (K L : ℝ) : ℝ :=
  Real.log 4+1280*(localLogBudgetFactor K L+L)


theorem mixed_physical_gibbs_uniform (C : Complex V) {d₁ d₂ K L : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : 4*d₁+3*d₂ ≤ 1)
    (u₀ : V) (seed m : Face C → ℝ) (p : UnorderedEdge C → ℝ) (hK : 1 ≤ K)
    (hs : ∀ t, 1/K ≤ seed t ∧ seed t ≤ K) (hm : ∀ t, 0 < m t)
    (hsLoad : ∀ e, ∑ t, unorderedMatrix C e t*seed t = C.order)
    (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    (hbudget : (∑ e, |p e|) ≤ L*C.order^2) :
    (∀ e, -2*mixed_uniformPotentialBound K L ≤ p e ∧ p e ≤ mixed_uniformPotentialBound K L) ∧
    ∀ t, Real.exp (-6*mixed_uniformPotentialBound K L) ≤ m t ∧
      m t ≤ Real.exp (3*mixed_uniformPotentialBound K L) := by
  let D := localLogBudgetFactor K L
  let S := 80*(D+L)
  let U := mixed_uniformPotentialBound K L
  have hUeq : U = Real.log 4+16*S := by
    dsimp only [U,mixed_uniformPotentialBound,S,D]
    ring
  let s := averageIncidentPotential C p
  have hK' : 0 ≤ K := by linarith
  have hlocal (u : V) : (∑ t ∈ faceStar C u, |Real.log (m t)|) ≤ D*C.order^2 := by
    have h := mixed_physical_local_log_budget C hC h₂ hregion seed m p hK hs hm hsLoad hmLoad hg u
    have hb := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 17*K*K by positivity)
    dsimp only [D,localLogBudgetFactor]
    nlinarith only [h,hb]
  have hAve (u : V) : s u ≤ S := by
    have h := mixed_incident_average_le_log_budget C hC h₂ hregion m p hg u
    change ((∑ a ∈ C.nbrs u, |physicalPotential C p u a|)/C.order) ≤ S
    apply (div_le_iff₀ (C.order_pos u)).mpr
    apply (mul_le_mul_iff_of_pos_left (C.order_pos u)).mp
    dsimp only [S]
    linarith only [h,hlocal u,hbudget,
      (show C.order*(80*(D+L)*C.order) = 80*(D*C.order^2+L*C.order^2) by ring).le]
  have hstar (u : V) : (∑ v ∈ C.nbrs u, |physicalPotential C p u v|) ≤ C.order*s u := by
    dsimp [s,averageIncidentPotential]
    rw [mul_comm,div_mul_cancel₀ _ (C.order_pos u).ne']
  have hup (e : UnorderedEdge C) : p e ≤ U := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ a b =>
      have hab : C.graph.Adj a b := mem_edgeFinset.mp hj
      have h := mixed_physical_potential_le_of_star_bounds C hC h₂ hregion m p hm hmLoad hg a b hab
        (average_incident_potential_nonneg C p a) (average_incident_potential_nonneg C p b)
        (hstar a) (hstar b)
      rw [physicalPotential,dite_eq_left hab] at h
      change p ⟨s(a,b),hj⟩ ≤ U
      rw [hUeq]
      linarith only [h,hAve a,hAve b]
  have hlo := mixed_gibbs_lower_potential_of_upper C m p hm hmLoad hg hup u₀
  refine ⟨fun e => ⟨hlo e,hup e⟩,fun t => ?_⟩
  have hl : (-2*U)*3 ≤ Real.log (m t) := by
    rw [hg t,← unordered_column_sum C t, mul_sum]
    exact sum_le_sum (fun e _ => by
      rw [mul_comm (-2*U)]
      exact mul_le_mul_of_nonneg_left (hlo e) (mixed_matrix_nonneg C e t))
  have hu : Real.log (m t) ≤ 3*U := by
    rw [hg t,← unordered_column_sum C t,sum_mul]
    exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hup e) (mixed_matrix_nonneg C e t))
  constructor
  · have h := Real.exp_le_exp.mpr (show -6*U ≤ Real.log (m t) by linarith only [hl])
    simpa only [Real.exp_log (hm t)] using h
  · have h := Real.exp_le_exp.mpr hu
    simpa only [Real.exp_log (hm t)] using h


theorem mixed_optimum (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : 4*d₁+3*d₂ ≤ 1-4*σ) :
    ∃ (x : Face C → ℝ) (p : UnorderedEdge C → ℝ),
      (∀ e, ∑ t, unorderedMatrix C e t*x t = 1) ∧
      (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) →
        (∀ e, ∑ t, unorderedMatrix C e t*y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      (∀ t, Real.log (C.order*x t) = ∑ e, unorderedMatrix C e t*p e) ∧
      (∀ t, Real.exp (-6*mixed_uniformPotentialBound (9/σ) (globalPotentialFactor σ))/C.order ≤ x t ∧
        x t ≤ Real.exp (3*mixed_uniformPotentialBound (9/σ) (globalPotentialFactor σ))/C.order) ∧
      ∀ e, |p e| ≤ 2*mixed_uniformPotentialBound (9/σ) (globalPotentialFactor σ) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  have hn' := C.order_pos u
  let n := C.order
  have hn₀ : n ≠ 0 := hn'.ne'
  let K : ℝ := 9/σ
  let L := globalPotentialFactor σ
  have hK : 1 ≤ K := (le_div_iff₀ hσ).mpr (by linarith)
  obtain ⟨x,p,hx,hxload,hmax,hg,_,hp⟩ :=
    mixed_exists_host_gibbs_budgets C hC h₁ h₂ hσ hσ1 hn hregion
  obtain ⟨w,hw,hl⟩ := mixed_seed
    C hC h₁ h₂ hσ hσ1 hn hregion
  let seed (t : Face C) := n*w t.val
  let m (t : Face C) := n*x t
  have hs (t : Face C) : 1/K ≤ seed t ∧ seed t ≤ K := by
    obtain ⟨hlo,hhi⟩ := hw t.val t.property
    constructor
    · have hK' : K ≠ 0 := by linarith
      calc
        1/K = n/(K*n) := by
          apply (eq_div_iff (mul_ne_zero hK' hn₀)).mpr
          rw [← mul_assoc,div_mul_cancel₀ _ hK',one_mul]
        _ = n*(1/(K*n)) := by simp [div_eq_mul_inv]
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
      _ = n := by rw [← mul_sum,hy e,mul_one]
  have hwload : ∀ e, ∑ t, unorderedMatrix C e t*w t.val = 1 := by
    intro e
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ a b =>
      have hab := mem_edgeFinset.mp hj
      rw [unordered_load C (fun t => w t.val) ⟨(a,b),hab⟩,load_eq_sum_faces]
      exact hl a b hab
  have hp' : (∑ e, |p e|) ≤ L*n^2 := by
    let D := (K+1)*(Real.log K+1)+1
    have hD : 0 ≤ D := by
      dsimp [D]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith [Real.log_nonneg hK])) (by norm_num)
    calc
      _ ≤ (120/(σ^2*n))*(D*(n*(Fintype.card (UnorderedEdge C) : ℝ)/3)) := hp
      _ = L*(Fintype.card (UnorderedEdge C) : ℝ) := by
        have hσ₀ := hσ.ne'
        dsimp only [L,globalPotentialFactor,D,K]
        field_simp [hn₀,hσ₀]
        ring
      _ ≤ _ := by
        have hL : 0 ≤ L := by
          change 0 ≤ (40/σ^2)*D
          exact mul_nonneg (by positivity) hD
        exact mul_le_mul_of_nonneg_left (unordered_edge_count_le_order_sq C) hL
  have hc : 4*d₁+3*d₂ ≤ 1 := hregion.trans (by linarith)
  obtain ⟨hpot,hbound⟩ := mixed_physical_gibbs_uniform C hC h₂ hc u seed m p hK hs
    (fun t => mul_pos hn' (hx t)) (hscale (fun t => w t.val) hwload)
    (hscale x hxload) hg hp'
  refine ⟨x,p,hxload,hmax,hg,?_,?_⟩
  · intro t
    obtain ⟨hlo,hhi⟩ := hbound t
    change Real.exp (-6*mixed_uniformPotentialBound K L) ≤ C.order*x t at hlo
    change C.order*x t ≤ Real.exp (3*mixed_uniformPotentialBound K L) at hhi
    exact ⟨(div_le_iff₀ hn').mpr (by simpa only [mul_comm] using hlo),
      (le_div_iff₀ hn').mpr (by simpa only [mul_comm] using hhi)⟩
  · intro e
    obtain ⟨hlo,hhi⟩ := hpot e
    change |p e| ≤ 2*mixed_uniformPotentialBound K L
    apply abs_le.mpr
    constructor <;> linarith only [hlo,hhi]


/-- The entropy upper bound on the entire strict mixed triangle. Here
σ is the actual slack. No design or lattice compatibility is assumed. -/
theorem mixed_count_upper (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hσ : 0 < σ) (hn : 0 < Fintype.card V)
    (hregion : 4*d₁+3*d₂ ≤ 1-σ) :
    let W := Real.exp (3*mixed_uniformPotentialBound (9/(σ/4)) (globalPotentialFactor (σ/4)))
    ∃ x : Face C → ℝ, (∀ t, 0 < x t ∧ x t ≤ W/C.order) ∧
      (∀ e, ∑ t, unorderedMatrix C e t*x t = 1) ∧
      (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) →
        (∀ e, ∑ t, unorderedMatrix C e t*y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      ((exactDesigns C).card : ℝ) ≤ Real.exp
        ((∑ t, Real.negMulLog (x t))+
        (C.graph.edgeFinset.card : ℝ)*((-2+Real.pi*Real.sqrt (W/C.order))/3)) := by
  intro W
  have hn' : 0 < C.order := by unfold Complex.order; exact_mod_cast hn
  obtain ⟨x,p,hl,hm,hg,hb,_⟩ := mixed_optimum C hC h₁ h₂ (σ := σ/4)
    (by positivity) (by linarith) hn (by linarith)
  have hx : ∀ t, 0 < x t ∧ x t ≤ W/C.order :=
    fun t => ⟨lt_of_lt_of_le (by positivity) (hb t).1,(hb t).2⟩
  exact ⟨x,hx,hl,hm,physical_gibbs_count_upper C x p hn' hx hl hg⟩

end DLP.R10
end
#print axioms DLP.R10.mixed_seed
#print axioms DLP.R10.mixed_physical_gibbs_uniform
#print axioms DLP.R10.mixed_optimum
#print axioms DLP.R10.mixed_count_upper
