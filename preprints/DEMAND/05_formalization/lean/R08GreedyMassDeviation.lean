module

public import R08RelativeScale
public import R08LiveNormalization
public import R08DegreeTracking

@[expose] public section

namespace DLP.Round8
open Finset

variable {E : Type*} [Fintype E] [DecidableEq E] {n t : ℕ} {b : ℝ}

set_option maxHeartbeats 1600000 in
/-- A controlled relative-load prefix gives the live mass denominator
in the likelihood formula, with the same relative-error budget. -/
theorem runningGreedy_quadratic_mass_deviations (F : Finset E) (H : Finset (Finset E))
    (hF : (F.card : ℝ) = 3*b) (hH : ∀ T ∈ H, T.card = 3) (w : Finset E → ℝ) (γ : ℝ)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) (ht : t ≤ n) (hb : (t : ℝ) ≤ b) :
    let Y := frozenGreedyRun F H w γ (relativeScale b)
    (Y t ω).running = true →
    (∀ i : Fin t, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ γ) →
    ∃ d : Fin t → ℝ, (∀ i, |d i| ≤ γ) ∧ ∀ i : Fin t,
      (∑ C ∈ (Y i ω).live, w C) = ((b-i.val)*relativeScale b i)*(1+d i) := by
  classical
  intro Y hrun hguard
  let d (i : Fin t) := (∑ e ∈ (Y i ω).free, (Y i ω).relative e)/(3*(b-i.val))
  have hstep (i : Fin t) : |d i| ≤ γ ∧
      (∑ C ∈ (Y i ω).live, w C) = ((b-i.val)*relativeScale b i)*(1+d i) := by
    let y := Y i ω
    let a : ℝ := b-i.val
    have hi : (i.val : ℝ) < t := by exact_mod_cast i.isLt
    have ha : 0 < a := sub_pos.mpr (hi.trans_le hb)
    have hbp : 0 < b := (Nat.cast_nonneg (α := ℝ) i.val).trans_lt (hi.trans_le hb)
    have hscale : 0 < relativeScale b i := pow_pos (div_pos ha hbp) 2
    have hr := running_prefix_of_terminal F H w γ (relativeScale b) ω ht hrun i i.isLt.le
    obtain ⟨hc,hrel⟩ := frozenGreedyRun_running F H w hH γ (relativeScale b) ω i (i.isLt.le.trans ht) hr
    have hc' : (y.free.card : ℝ) = 3*a := by
      have hn : y.free.card+3*i.val = F.card := hc
      have hr' : (y.free.card : ℝ)+3*i.val = (F.card : ℝ) := by exact_mod_cast hn
      dsimp only [a]
      linarith only [hr',hF]
    have hLive (T : Finset E) (hT : T ∈ y.live) : T ⊆ y.free ∧ T.card = 3 := by
      have hl : y.live = H.filter (fun S => S ⊆ y.free) :=
        frozenGreedyRun_live F H w γ (relativeScale b) ω i
      have h' := mem_filter.mp (hl ▸ hT)
      exact ⟨h'.2,hH T h'.1⟩
    have hload (e : E) (he : e ∈ y.free) :
        availableLoad y.live w e = relativeScale b i*(1+y.relative e) := by
      have hq : y.relative e = availableLoad y.live w e/relativeScale b i-1 := hrel e he
      rw [hq]
      have heq : 1+(availableLoad y.live w e/relativeScale b i-1) =
          availableLoad y.live w e/relativeScale b i := by ring
      rw [heq]
      field_simp [hscale.ne']
    exact ⟨abs_mean_live_deviation_le y.free y.relative ha hc' (hguard i),
      live_mass_normalization y.free y.live w y.relative ha hc' hLive hload⟩
  exact ⟨d,fun i => (hstep i).1,fun i => (hstep i).2⟩

end DLP.Round8

#print axioms DLP.Round8.runningGreedy_quadratic_mass_deviations
