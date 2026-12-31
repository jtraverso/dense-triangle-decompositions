module
public import Global
import all WeightedCheck

noncomputable section
namespace DLP.LiuBridge.Global
open TripartiteCost

variable {σ : ℝ}

/-- The second radius is valid on the closed box, including the switching point. -/
public theorem explicit_clipped (hs : 0 < σ) :
    BoxRadius σ (174*σ/(500+201*σ)) := by
  refine ⟨by positivity, ?_⟩
  intro U _ _ H x y hd hx _hy reg b hb
  exact robust_clipped_region H hd (by linarith) hx hs.le b hb

public theorem best_explicit_box (hs : 0 < σ) (hu : σ < 1) :
    BoxRadius σ (max (σ/3) (174*σ/(500+201*σ))) := by
  rcases le_total (σ/3) (174*σ/(500+201*σ)) with h|h
  · rw [max_eq_right h]
    exact explicit_clipped hs
  · rw [max_eq_left h]
    exact universal_third hs hu

public theorem best_explicit_lower (hs : 0 < σ) (hu : σ < 1) :
    max (σ/3) (174*σ/(500+201*σ)) ≤ radius σ := by
  exact le_csSup (s := {r | BoxRadius σ r})
    ⟨1/3, fun _ h => complete_upper hu h⟩ (best_explicit_box hs hu)

public theorem crossover (hs : 0 < σ) :
    (σ/3 < 174*σ/(500+201*σ) ↔ σ < 22/201) ∧
    (σ/3 = 174*σ/(500+201*σ) ↔ σ = 22/201) := by
  have h : 0 < 500+201*σ := by positivity
  rw [lt_div_iff₀ h, eq_div_iff h.ne']
  constructor
  · constructor
    · intro p
      by_contra! hle
      linarith only [p, mul_le_mul_of_nonneg_left hle hs.le]
    · intro p
      linarith only [mul_lt_mul_of_pos_left p hs]
  · constructor
    · intro p
      have ha : σ * (σ - 22/201) = 0 := by linarith only [p]
      exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hs.ne')
    · intro p
      rw [p]
      norm_num

/-- The concrete witness used in Rows.universal_half_lower. -/
@[expose] public def smallSlack (c : ℝ) : ℝ :=
  let τ := (1-2*c)/7
  let ε := (1:ℝ)/10^18
  let d := ε^10/1000
  let p := min (d^2/1000) (τ/2)
  let e := p^2/20000
  let θ := min (τ^2/64) (e^3*τ/10000000)
  min e (θ^10*τ/945)

public theorem effective_half {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/2) :
    0 < smallSlack c ∧ ∀ σ : ℝ, 0 ≤ σ → σ ≤ smallSlack c → BoxRadius σ (c*σ) := by
  let τ := (1-2*c)/7
  have ht : 0 < τ := by unfold τ; linarith
  have ht1 : τ ≤ 1 := by unfold τ; linarith
  let ε := (1:ℝ)/10^18
  let d := ε^10/1000
  let p := min (d^2/1000) (τ/2)
  let e := p^2/20000
  let θ := min (τ^2/64) (e^3*τ/10000000)
  have εp : 0 < ε := by unfold ε; positivity
  have dp : 0 < d := by unfold d; positivity
  have pp : 0 < p := lt_min (by positivity) (by positivity)
  have ep : 0 < e := by unfold e; positivity
  have tp : 0 < θ := lt_min (by positivity) (by positivity)
  have pt : 2*p ≤ τ := by unfold p; linarith only [min_le_right (d^2/1000) (τ/2)]
  have et : e ≤ 1/10000 := by unfold e; nlinarith only [pt,ht1,pp]
  have te : 10000000*θ ≤ e^3*τ := by
    unfold θ; linarith only [min_le_right (τ^2/64) (e^3*τ/10000000)]
  have tt : 64*θ ≤ τ^2 := by
    unfold θ; linarith only [min_le_left (τ^2/64) (e^3*τ/10000000)]
  have pd : 1000*p ≤ d^2 := by unfold p; linarith only [min_le_left (d^2/1000) (τ/2)]
  refine ⟨lt_min ep (show 0 < θ^10*τ/945 by positivity), ?_⟩
  intro σ hs hu
  change σ ≤ min e (θ^10*τ/945) at hu
  refine ⟨mul_nonneg hc hs, ?_⟩
  intro U _ _ H d₁ d₂ hd hd₁ hd₂ hr b hb
  have small : 945*σ ≤ θ^10*τ := by linarith only [hu.trans (min_le_right _ _)]
  apply robust_rows H hd hd₁ hd₂ hs hr ht ht1 pp pt ep et (by unfold e; linarith only [])
    tp te tt (hu.trans (min_le_left _ _)) small dp (by norm_num [d,ε]) pd
    εp (by norm_num [ε]) (by unfold d; linarith only []) b
  intro u v huv
  refine (hb u v huv).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  have h : c*(2+13*τ) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hc'.le ht.le,ht,
      show 7*τ = 1-2*c by unfold τ; ring]
  linarith only [mul_le_mul_of_nonneg_right h hs]


end DLP.LiuBridge.Global

#print axioms DLP.LiuBridge.Global.explicit_clipped
#print axioms DLP.LiuBridge.Global.best_explicit_box
#print axioms DLP.LiuBridge.Global.best_explicit_lower
#print axioms DLP.LiuBridge.Global.crossover
#print axioms DLP.LiuBridge.Global.effective_half
