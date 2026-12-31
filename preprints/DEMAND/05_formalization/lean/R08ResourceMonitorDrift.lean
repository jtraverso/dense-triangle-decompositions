module

public import R08ResourceMonitor
public import R08LiveNormalization

@[expose] public section

namespace DLP.Round8
open Finset

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- On the relative-load guard the degree monitor has mean decay
at rate 1/m up to error 2UD/(m(1-γ)), where D is its current
degree and U is a uniform relative load bound. -/
theorem active_resource_relative_drift (w : Finset E → ℝ) {γ k kNext m U : ℝ}
    (x : FrozenGreedyState E) (S : Finset E)
    (hx : frozenGreedyOpen w γ x) (hγ : γ < 1)
    (hk : 0 < k) (hm : 0 < m)
    (hF : (x.free.card : ℝ) = 3*m)
    (hH : ∀ T ∈ x.live, T ⊆ x.free ∧ T.card = 3)
    (hload : ∀ e ∈ x.free, availableLoad x.live w e = k*(1+x.relative e))
    (hU : ∀ e ∈ x.free, |x.relative e| ≤ U) :
    let D := resourceCount S x
    let Δ := ∑ a, frozenGreedyKernel w (frozenGreedyIndex w γ x) a*
      (resourceCount S (frozenGreedyStep w γ kNext x a)-D)
    |Δ+D/m| ≤ 2*U*D/(m*(1-γ)) ∧
      -Δ ≤ D*(1+γ)/(m*(1-γ)) := by
  intro D Δ
  let Z := ∑ T ∈ x.live, w T
  let d := (∑ e ∈ x.free, x.relative e)/(3*m)
  let Q := ∑ e ∈ x.free ∩ S, x.relative e
  have hD : D = ((x.free ∩ S).card : ℝ) := rfl
  have hD₀ : 0 ≤ D := by rw [hD]; positivity
  have hdU : |d| ≤ U := abs_mean_live_deviation_le x.free x.relative hm hF hU
  have hdγ : |d| ≤ γ := abs_mean_live_deviation_le x.free x.relative hm hF hx.2.2
  have hden : 1-γ ≤ 1+d := by linarith [(abs_le.mp hdγ).1]
  have hpos : 0 < 1+d := by linarith
  have hQ {u : ℝ} (hu : ∀ e ∈ x.free, |x.relative e| ≤ u) : |Q| ≤ D*u := calc
    _ ≤ ∑ e ∈ x.free ∩ S, |x.relative e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ x.free ∩ S, u := sum_le_sum (fun e he => hu e (mem_inter.mp he).1)
    _ = _ := by rw [hD]; simp [nsmul_eq_mul]
  have hnum : (∑ e ∈ x.free ∩ S, availableLoad x.live w e) = k*(D+Q) := by
    rw [hD]
    simp only [Q,mul_add,mul_sum]
    rw [show (∑ e ∈ x.free ∩ S, availableLoad x.live w e) =
        ∑ e ∈ x.free ∩ S, (k+k*x.relative e) by
      exact sum_congr rfl (fun e he => by rw [hload e (mem_inter.mp he).1]; ring)]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
  have hZ : Z = m*k*(1+d) := live_mass_normalization x.free x.live w x.relative hm hF hH hload
  have hΔ : Δ = -(D+Q)/(m*(1+d)) := by
    have hh := active_resource_drift w (kNext := kNext) x S hx (fun T hT => (hH T hT).1)
    change Δ = -(∑ e ∈ x.free ∩ S, availableLoad x.live w e)/Z at hh
    rw [hh,hnum,hZ]
    field_simp [hm.ne',hk.ne',hpos.ne']
  constructor
  · rw [hΔ,show -(D+Q)/(m*(1+d))+D/m = (D*d-Q)/(m*(1+d)) by
      field_simp [hm.ne',hpos.ne']; ring,abs_div,abs_of_pos (mul_pos hm hpos)]
    have hn : |D*d-Q| ≤ 2*U*D := calc
      _ ≤ |D*d|+|Q| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (D*d) (-Q)
      _ ≤ D*U+D*U := by
        rw [abs_mul,abs_of_nonneg hD₀]
        exact add_le_add (mul_le_mul_of_nonneg_left hdU hD₀) (hQ hU)
      _ = _ := by ring
    have hγ₁ : 0 < 1-γ := by linarith
    exact (div_le_div_of_nonneg_right hn (by positivity)).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hn) (by positivity)
        (mul_le_mul_of_nonneg_left hden hm.le))
  · rw [hΔ,neg_div,neg_neg]
    have hQγ := (le_abs_self Q).trans (hQ hx.2.2)
    have hnum' : D+Q ≤ D*(1+γ) := by linarith
    have hγ₀ : 0 ≤ γ := (abs_nonneg _).trans hdγ
    have hγ₁ : 0 < 1-γ := by linarith
    exact (div_le_div_of_nonneg_right hnum' (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hden hm.le))

end
end DLP.Round8

#print axioms DLP.Round8.active_resource_relative_drift
