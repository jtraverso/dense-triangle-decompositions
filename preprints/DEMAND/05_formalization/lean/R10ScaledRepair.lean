module

public import R10UnorderedIncidence

@[expose] public section

namespace DLP.R10
open Finset ComplexIncidence OptimizedAnalytic

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem unordered_repair_scaled (C : Complex V) {d₁ d₂ σ δ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : d₁/alpha+d₂/beta ≤ 1-σ)
    (z : UnorderedEdge C → ℝ) (hδ : 0 ≤ δ) (hz : ∀ e, |z e| ≤ δ) :
    ∃ w : Face C → ℝ,
      (∀ t, |w t| ≤ δ*(120/(σ^2*(Fintype.card V : ℝ)))) ∧
      ∀ e, (∑ t, unorderedMatrix C e t*w t) = z e := by
  rcases hδ.eq_or_lt with hzero | hpos
  · subst δ
    have hZ (e : UnorderedEdge C) : z e = 0 := abs_eq_zero.mp
      (le_antisymm (hz e) (abs_nonneg _))
    exact ⟨fun _ => 0,fun _ => by simp,fun e => by simp [hZ e]⟩
  let b (e : UnorderedEdge C) := z e/δ
  have hb (e) : |b e| ≤ 1 := by
    dsimp only [b]
    rw [abs_div,abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hz e)
  obtain ⟨w,hw,hload⟩ :=
    unordered_signed_repair C hC h₁ h₂ hσ hσ1 hn hregion b hb
  refine ⟨fun t => δ*w t,fun t => ?_,fun e => ?_⟩
  · rw [abs_mul,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (hw t) hpos.le
  · calc
      _ = ∑ t, δ*(unorderedMatrix C e t*w t) :=
        sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = z e := by
        rw [← mul_sum,hload e]
        change δ*(z e/δ) = z e
        rw [mul_comm,div_mul_cancel₀ _ hpos.ne']

/-- Correct a restricted diffuse seed with a known uniform load defect.
The bound on the defect is an input supplied by the deletion geometry. -/
theorem repair_diffuse_load_defect (C : Complex V) {d₁ d₂ σ δ lo hi : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : d₁/alpha+d₂/beta ≤ 1-σ)
    (r : Face C → ℝ) (hδ : 0 ≤ δ)
    (hdefect : ∀ e, |1-∑ t, unorderedMatrix C e t*r t| ≤ δ)
    (hr : ∀ t, lo ≤ r t ∧ r t ≤ hi) :
    let error := δ*(120/(σ^2*(Fintype.card V : ℝ)))
    ∃ ψ : Face C → ℝ, (∀ e, ∑ t, unorderedMatrix C e t*ψ t = 1) ∧
      (∀ t, |ψ t-r t| ≤ error) ∧ (∀ t, lo-error ≤ ψ t ∧ ψ t ≤ hi+error) := by
  dsimp only
  let z (e : UnorderedEdge C) := 1-∑ t, unorderedMatrix C e t*r t
  obtain ⟨w,hw,hload⟩ := unordered_repair_scaled C hC h₁ h₂ hσ hσ1 hn hregion z hδ hdefect
  refine ⟨fun t => r t+w t,fun e => ?_,fun t => ?_,fun t => ?_⟩
  · simp only [mul_add,sum_add_distrib,hload,z]
    ring
  · simpa using hw t
  · obtain ⟨hl,hh⟩ := abs_le.mp (hw t)
    exact ⟨by linarith only [(hr t).1,hl],by linarith only [(hr t).2,hh]⟩

end
end DLP.R10

#print axioms DLP.R10.unordered_repair_scaled
#print axioms DLP.R10.repair_diffuse_load_defect
