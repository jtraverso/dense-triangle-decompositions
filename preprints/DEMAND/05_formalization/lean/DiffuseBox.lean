import WeightedCheck
import DLP.OptimizedDiffuse
import Mathlib.Tactic

noncomputable section
open Finset Classical
namespace DLP.LiuBridge
open ComplexIncidence
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

/-- Normalize before invoking the saturation lemma of DLP.OptimizedDiffuse.
The normalized residual is independent of the deleted set of faces. -/
theorem bounded_box {d₁ d₂ τ r B : ℝ} (hd : C.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (ht : 0 ≤ τ) (hr : 0 < r) (hB : 0 < B)
    (hn : 0 < C.order) (hs : 4*d₁+3*(d₂+r) ≤ 1-τ)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ 174*τ/(500+201*τ))
    (cap : ∀ u v, C.graph.Adj u v → b s(u,v) ≤ B) :
    ∃ w : Face C → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ (1+r)*B/r/C.order) ∧
      ∀ e : Edge C, Incidence.load (incidence C) w e = b s(e.val.1,e.val.2) := by
  let demand (e : Edge C) := b s(e.val.1,e.val.2)/B
  have hnorm (e : Edge C) : demand e ≤ 1 :=
    (div_le_one hB).mpr (cap _ _ e.property)
  have horacle : Diffuse.RobustCoverOracle (incidence C) demand (r*C.order) := by
    intro S hS
    have hd' : (restrict C S).Dense d₁ (d₂+r) := dense_restrict C hd S hS
    obtain ⟨w,hw,hsupp,hload⟩ := robust_clipped_region (restrict C S) hd' hs h₁ ht b hb
    refine ⟨fun t => w t.val/B, ⟨fun t => div_nonneg (hw t.val) hB.le, ?_, ?_⟩⟩
    · intro t ht'
      have hzero := hsupp t.val (by simpa only [mem_restrict_face] using ht')
      simp [hzero]
    · intro e
      rw [Incidence.load_div, load_restrict_weights C S w hsupp e, hload e.val.1 e.val.2 e.property]
  obtain ⟨w,hw,hl⟩ := Diffuse.exists_bounded_cover_at (incidence C) demand
    (r*C.order) (1/r) (mul_pos hr hn) (by positivity) (column_nonempty C) hnorm horacle
  refine ⟨fun t => w t/(1/B), ?_, ?_⟩
  · intro t
    refine ⟨div_nonneg (hw t).1 (by positivity), ?_⟩
    apply (div_le_div_of_nonneg_right (hw t).2 (by positivity : 0 ≤ 1/B)).trans
    apply le_of_eq
    field_simp
  · intro e
    rw [Incidence.load_div,hl]
    unfold demand
    field_simp

theorem diffuse_split {d₁ d₂ τ r ρ a : ℝ} (hd : C.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (ht : 0 ≤ τ) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (ha : 0 < a) (hn : 0 < C.order) (hs : 4*d₁+3*(d₂+r) ≤ 1-τ)
    (hbox : ρ+a ≤ 174*τ/(500+201*τ))
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ ρ) :
    ∃ w : Face C → ℝ,
      (∀ t, a/C.order ≤ w t ∧ w t ≤ (a+(1+r)*(1+ρ)/r)/C.order) ∧
      ∀ e : Edge C, Incidence.load (incidence C) w e = b s(e.val.1,e.val.2) := by
  let rem (e : Sym2 V) := b e - 1 + baselineDemand C a e
  have he (u v : V) (huv : C.graph.Adj u v) :
      |rem s(u,v)-1| ≤ 174*τ/(500+201*τ) ∧ rem s(u,v) ≤ 1+ρ := by
    let e : Edge C := ⟨(u,v),huv⟩
    have hcount := degree_le_order C e
    have hl := mul_le_mul_of_nonneg_left hcount (show 0 ≤ a/C.order by positivity)
    rw [div_mul_cancel₀ _ hn.ne'] at hl
    have hz : 0 ≤ a/C.order * (Incidence.degree (incidence C) e : ℝ) := by positivity
    have hx := abs_le.mp (hb u v huv)
    unfold rem
    rw [show baselineDemand C a s(u,v) = 1 - a/C.order *
      (Incidence.degree (incidence C) e : ℝ) from baselineDemand_edge C a e]
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩
  obtain ⟨w,hw,hl⟩ := bounded_box C hd h₁ ht hr (by positivity : 0 < 1+ρ) hn hs rem
    (fun u v huv => (he u v huv).1) (fun u v huv => (he u v huv).2)
  refine ⟨fun t => a/C.order + w t, ?_, ?_⟩
  · intro t
    rw [add_div]
    exact ⟨le_add_of_nonneg_right (hw t).1,add_le_add_right (hw t).2 _⟩
  · intro e
    rw [Incidence.load_add,Incidence.load_const,hl]
    unfold rem
    rw [baselineDemand_edge]
    unfold Diffuse.residualDemand Complex.order
    ring

#print axioms DLP.LiuBridge.bounded_box
#print axioms DLP.LiuBridge.diffuse_split

def clippedRadius (s : ℝ) := 174*s/(500+201*s)

theorem split_budget {σ ρ : ℝ} (hs : 0 ≤ σ) (hρ : 0 ≤ ρ) (hh : ρ < clippedRadius σ) :
    let g := clippedRadius σ-ρ
    0 ≤ σ-g ∧ ρ+g/2 ≤ clippedRadius (σ-g) := by
  let g := clippedRadius σ-ρ
  have hg : 0 < g := sub_pos.mpr hh
  have hb : clippedRadius σ ≤ σ/2 := by
    unfold clippedRadius
    rw [div_le_iff₀ (by positivity : 0 < 500+201*σ)]
    nlinarith [sq_nonneg σ]
  have ht : 0 ≤ σ-g := by unfold g; linarith
  have hi : clippedRadius σ - clippedRadius (σ-g) ≤ g/2 := by
    unfold clippedRadius
    have hd : 0 < 500+201*(σ-g) := by positivity
    have he : 0 < 500+201*σ := by positivity
    have hm := mul_le_mul (show (500:ℝ) ≤ 500+201*σ by linarith)
      (show (500:ℝ) ≤ 500+201*(σ-g) by linarith) (by norm_num) he.le
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hm hg.le,hg]
  change 0 ≤ σ-g ∧ ρ+g/2 ≤ clippedRadius (σ-g)
  exact ⟨ht,by unfold g at *; linarith⟩

#print axioms DLP.LiuBridge.split_budget

/-- Finite diffuse realization at every strict subradius. The gap g sets
both the initial positive floor and the saturation budget. -/
theorem diffuse_box {d₁ d₂ σ ρ : ℝ} (hd : C.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (hs : 0 ≤ σ) (hρ : 0 ≤ ρ) (hn : 0 < C.order)
    (hreg : 4*d₁+3*d₂ ≤ 1-σ) (hh : ρ < clippedRadius σ)
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ ρ) :
    let g := clippedRadius σ-ρ
    ∃ w : Face C → ℝ,
      (∀ t, (g/2)/C.order ≤ w t ∧ w t ≤ (g/2+(1+g/3)*(1+ρ)/(g/3))/C.order) ∧
      ∀ e : Edge C, Incidence.load (incidence C) w e = b s(e.val.1,e.val.2) := by
  let g := clippedRadius σ-ρ
  have hg : 0 < g := sub_pos.mpr hh
  obtain ⟨ht,hbox⟩ := split_budget hs hρ hh
  exact diffuse_split C hd h₁ ht (r := g/3) (by positivity) hρ
    (a := g/2) (by positivity) hn (by unfold g; linarith) hbox b hb
end DLP.LiuBridge
end
#print axioms DLP.LiuBridge.diffuse_box
