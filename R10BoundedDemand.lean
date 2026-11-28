module

public import DLP.OptimizedDiffuse
public import DLP.OptimizedMain
public import R10PotentialAlgebra

@[expose] public section

noncomputable section
namespace DLP.R10
open Finset Classical ComplexIncidence OptimizedAnalytic

/-- R10's bounded demand oracle on the strict optimized DLP region.
Demands live on unordered edges, so the two oriented incidence rows
for an edge receive the same demand. -/
theorem bounded_demand_of_density {V : Type*} [Fintype V] [DecidableEq V]
    (C : Complex V) {d₁ d₂ σ : ℝ} (hC : C.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hn : 0 < Fintype.card V) (hregion : d₁/alpha+d₂/beta ≤ 1-σ)
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ σ/20) :
    ∃ w : Face C → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 12/(σ * (Fintype.card V : ℝ))) ∧
      ∀ e : Edge C, Incidence.load (incidence C) w e = b s(e.val.1,e.val.2) := by
  let B : ℝ := 21/20
  let r := beta*σ/2
  let n : ℝ := Fintype.card V
  let demand (e : Edge C) : ℝ := b s(e.val.1,e.val.2) / B
  have hB : 0 < B := by norm_num [B]
  have hr : 0 < r := by dsimp [r,beta]; positivity
  have hn' : 0 < n := by
    change (0 : ℝ) < (Fintype.card V : ℝ)
    exact_mod_cast hn
  have hbox (u v : V) (huv : C.graph.Adj u v) :
      |b s(u,v)-1| ≤ (alpha*(σ/2))/(2+alpha*(σ/2)) := by
    exact (hb u v huv).trans (by simpa [alpha, mul_div_assoc] using demand_radius_budget σ hσ hσ1)
  have hregion' : d₁/alpha+(d₂+r)/beta ≤ 1-σ/2 := by
    norm_num [alpha,beta,r] at hregion ⊢
    linarith
  have hnorm (e : Edge C) : demand e ≤ 1 := by
    have he := (abs_le.mp (hb e.val.1 e.val.2 e.property)).2
    apply (div_le_one hB).mpr
    dsimp [B]
    linarith
  have horacle : Diffuse.RobustCoverOracle (incidence C) demand (r*n) := by
    intro S hS
    have hd' : (restrict C S).Dense d₁ (d₂+r) := dense_restrict C hC S hS
    obtain ⟨w,hw,hsupp,hload⟩ :=
      Optimized.exists_robust_fractional_weights (restrict C S) hd' h₁ (add_nonneg h₂ hr.le)
        (show 0 ≤ σ/2 by positivity) hregion' b (fun u v huv => hbox u v huv)
    refine ⟨fun t => w t.val/B, ⟨fun t => div_nonneg (hw t.val) hB.le, ?_, ?_⟩⟩
    · intro t ht
      have hzero := hsupp t.val (by simpa only [mem_restrict_face] using ht)
      simp [hzero]
    · intro e
      rw [Incidence.load_div, load_restrict_weights C S w hsupp e, hload e.val.1 e.val.2 e.property]
  obtain ⟨w,hw,hl⟩ := Diffuse.exists_bounded_cover_at (incidence C) demand (r*n) (2/B)
    (mul_pos hr hn') (by positivity) (column_nonempty C) hnorm horacle
  have hcap : ((2/B+1)/((2/B)*(r*n)))/(1/B) ≤ 12/(σ*n) := by
    calc
      _ = ((2+B)*B/(2*r))/n := by field_simp [hB.ne',hr.ne',hn'.ne']
      _ ≤ (12/σ)/n := div_le_div_of_nonneg_right
        (by simpa [r,B,beta,mul_div_assoc] using demand_cap_budget σ hσ) hn'.le
      _ = _ := by rw [div_div]
  refine ⟨fun t => w t/(1/B), fun t => ⟨div_nonneg (hw t).1 (by positivity),
    (div_le_div_of_nonneg_right (hw t).2 (by positivity)).trans hcap⟩,?_⟩
  intro e
  rw [Incidence.load_div, hl]
  dsimp [demand]
  field_simp [hB.ne']

/-- Unit-bounded signed loads on unordered edges have a bounded signed
repair on the actual faces of the DLP complex. -/
theorem signed_repair_of_density {V : Type*} [Fintype V] [DecidableEq V]
    (C : Complex V) {d₁ d₂ σ : ℝ} (hC : C.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hn : 0 < Fintype.card V) (hregion : d₁/alpha+d₂/beta ≤ 1-σ)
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
  obtain ⟨p,hp,hpl⟩ := bounded_demand_of_density C hC h₁ h₂ hσ hσ1 hn hregion
    (fun e => 1+r*z e) (fun u v huv => by simpa only [add_sub_cancel_left] using hscale u v huv)
  obtain ⟨m,hm,hml⟩ := bounded_demand_of_density C hC h₁ h₂ hσ hσ1 hn hregion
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
        <;> ring
  · intro e
    rw [Incidence.load_div]
    have hsub : Incidence.load (incidence C) (fun t => p t-m t) e =
        Incidence.load (incidence C) p e - Incidence.load (incidence C) m e := by
      simp only [Incidence.load_eq_sum_filter, sum_sub_distrib]
    rw [hsub,hpl,hml]
    field_simp [hr.ne'] <;> ring

end DLP.R10

#print axioms DLP.R10.bounded_demand_of_density
#print axioms DLP.R10.signed_repair_of_density
