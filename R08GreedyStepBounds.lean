module

public import R08GreedyRun
public import R08ActiveBounds
public import R08CenteredExposure

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- In an open state the kernel expectation is exactly the normalized
weighted sum over the live faces. -/
theorem frozenGreedyKernel_sum (w : Finset E → ℝ) {γ : ℝ}
    {x : FrozenGreedyState E} (hx : frozenGreedyOpen w γ x)
    (f : Option (Finset E) → ℝ) :
    (∑ a, frozenGreedyKernel w (frozenGreedyIndex w γ x) a*f a) =
      ∑ T ∈ x.live, (w T/(∑ U ∈ x.live, w U))*f (some T) := by
  rw [Fintype.sum_option]
  have hn : frozenGreedyKernel w (frozenGreedyIndex w γ x) none = 0 := by
    simp [frozenGreedyKernel,frozenGreedyIndex,hx,hx.2.1]
  simp only [hn,zero_mul,zero_add,frozenGreedyKernel_active w hx,ite_mul,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]

omit [Fintype E] in
theorem frozenGreedyStep_relative_increment (w : Finset E → ℝ)
    {γ k R : ℝ} {x : FrozenGreedyState E} (hx : frozenGreedyOpen w γ x)
    {e : E} (he : e ∈ x.free) {T : Finset E} (hT : T ∈ x.live)
    (hk : k ≠ 0) (hR : R ≠ 0)
    (hload : availableLoad x.live w e = k*(1+x.relative e)) :
    (frozenGreedyStep w γ (k/R) x (some T)).relative e-x.relative e =
      if e ∈ T then 0 else (R-1)*(1+x.relative e)-R/k*liveLoadLoss x.live w e T := by
  simp only [frozenGreedyStep,ite_eq_left hx,ite_eq_left hT,mem_sdiff,he,true_and,ite_not]
  exact frozen_relative_increment_after_choice x.live w e T hk hR hload

omit [Fintype E] in
theorem frozenGreedyStep_relative_of_frozen (w : Finset E → ℝ)
    {γ kNext : ℝ} {x : FrozenGreedyState E} {e : E}
    (hx : ¬frozenGreedyOpen w γ x ∨ e ∉ x.free) (a : Option (Finset E)) :
    (frozenGreedyStep w γ kNext x a).relative e = x.relative e := by
  rcases hx with hx | he
  · simp [frozenGreedyStep,hx]
  · cases a <;> simp [frozenGreedyStep] <;> split_ifs <;> simp [he]

set_option maxHeartbeats 900000 in
/-- Both uncentered hypotheses for the exposure-martingale bounds,
on the actual frozen greedy kernel. Inactive and dead rows have zero
increment even when their frozen relative value is outside the guard. -/
theorem frozenGreedyStep_bounds (w : Finset E → ℝ) {γ k R m B : ℝ}
    (x : FrozenGreedyState E) (e : E)
    (hγ₀ : 0 ≤ γ) (hγ : γ < 1) (hk : 0 < k) (hR : 1 ≤ R) (hm : 0 < m)
    (hscale : R*(1-1/m)^2 = 1) (hB : 0 ≤ B) (hw : ∀ T ∈ x.live, 0 ≤ w T ∧ w T ≤ B)
    (hF : frozenGreedyOpen w γ x → (x.free.card : ℝ) = 3*m)
    (hload : frozenGreedyOpen w γ x →
      ∀ f ∈ x.free, availableLoad x.live w f = k*(1+x.relative f))
    (hH : ∀ T ∈ x.live, T ⊆ x.free ∧ T.card = 3)
    (hlin : ∀ T ∈ x.live, ∀ U ∈ x.live, T ≠ U → (T ∩ U).card ≤ 1) :
    let p := frozenGreedyKernel w (frozenGreedyIndex w γ x)
    let Δ := fun a => (frozenGreedyStep w γ (k/R) x a).relative e-x.relative e
    (∀ a, p a ≠ 0 → |Δ a| ≤ 2*R*(1/m)*(1+γ)+R/k*(3*B)) ∧
    (∑ a, p a*|Δ a|) ≤ (R/m)*(2*(1+γ)+2*(1+γ)^2/(1-γ)) := by
  intro p Δ
  by_cases h : frozenGreedyOpen w γ x ∧ e ∈ x.free
  · obtain ⟨hx,he⟩ := h
    have hR' : R ≠ 0 := by linarith
    have hn : p none = 0 := by simp [p,frozenGreedyKernel,frozenGreedyIndex,hx,hx.2.1]
    refine ⟨?_,?_⟩
    · intro a ha
      cases a with
      | none => exact (ha hn).elim
      | some T =>
        have hT : T ∈ x.live := by
          by_contra hh
          exact ha (by simp [p,frozenGreedyKernel_active w hx,hh])
        change |(frozenGreedyStep w γ (k/R) x (some T)).relative e-x.relative e| ≤ _
        rw [frozenGreedyStep_relative_increment w hx he hT hk.ne' hR' (hload hx e he)]
        exact physical_relative_jump_le x.live w e T (hH T hT).2 hR hk (by positivity)
          (hx.2.2 e he) hγ hB hscale hw hlin
    · change (∑ a, p a*|(frozenGreedyStep w γ (k/R) x a).relative e-x.relative e|) ≤ _
      rw [frozenGreedyKernel_sum w hx]
      calc
        _ = ∑ T ∈ x.live, (w T/(∑ U ∈ x.live, w U))*
            |if e ∈ T then 0 else (R-1)*(1+x.relative e)-R/k*liveLoadLoss x.live w e T| := by
          apply sum_congr rfl
          intro T hT
          rw [frozenGreedyStep_relative_increment w hx he hT hk.ne' hR' (hload hx e he)]
        _ ≤ _ := physical_expected_absolute_jump_le x.free x.live w e x.relative
          he hk hm hR hγ hscale (hF hx) hH hlin (hload hx) hx.2.2 (fun T hT => (hw T hT).1)
  · have hf : ¬frozenGreedyOpen w γ x ∨ e ∉ x.free := not_and_or.mp h
    have hz (a : Option (Finset E)) : Δ a = 0 := by
      exact sub_eq_zero.mpr (frozenGreedyStep_relative_of_frozen w hf a)
    constructor
    · intro a _
      rw [hz,abs_zero]
      positivity
    · simp only [hz,abs_zero,mul_zero,sum_const_zero]
      have hR' : 0 ≤ R := by linarith
      have hγ' : 0 < 1-γ := by linarith
      positivity

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedyKernel_sum
#print axioms DLP.Round8.frozenGreedyStep_relative_increment
#print axioms DLP.Round8.frozenGreedyStep_bounds
