module

public import R08GreedyStepBounds

@[expose] public section

namespace DLP.Round8
open Finset

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Number of live resources in a fixed monitor set. -/
def resourceCount (S : Finset E) (x : FrozenGreedyState E) : ℝ :=
  (x.free ∩ S).card

omit [Fintype E] in
theorem active_resource_increment (w : Finset E → ℝ) {γ kNext : ℝ}
    (x : FrozenGreedyState E) (S : Finset E) (T : Finset E)
    (hx : frozenGreedyOpen w γ x) (hT : T ∈ x.live) (hsub : T ⊆ x.free) :
    resourceCount S (frozenGreedyStep w γ kNext x (some T))-resourceCount S x =
      -((T ∩ S).card : ℝ) := by
  have h : (x.free \ T) ∩ S = (x.free ∩ S) \ (T ∩ S) := by
    ext e
    simp only [mem_inter,mem_sdiff]
    tauto
  have hcard := card_sdiff_add_card_eq_card (inter_subset_inter hsub (Subset.rfl : S ⊆ S))
  have hcast : (((x.free ∩ S) \ (T ∩ S)).card : ℝ)+(T ∩ S).card = (x.free ∩ S).card := by
    exact_mod_cast hcard
  simp only [frozenGreedyStep,ite_eq_left hx,ite_eq_left hT,resourceCount,h]
  linarith

omit [Fintype E] in
theorem frozen_resource_increment (w : Finset E → ℝ) {γ kNext : ℝ}
    (x : FrozenGreedyState E) (S : Finset E) (a : Option (Finset E))
    (h : ¬frozenGreedyOpen w γ x) :
    resourceCount S (frozenGreedyStep w γ kNext x a) = resourceCount S x := by
  simp [frozenGreedyStep,h,resourceCount]

omit [Fintype E] in
/-- Counting removals in a set is equivalent to summing its available
resource loads, with multiplicity equal to the actual crossing size. -/
theorem sum_weighted_monitor_incidence (F S : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hH : ∀ T ∈ H, T ⊆ F) :
    (∑ T ∈ H, w T*((T ∩ S).card : ℝ)) = ∑ e ∈ F ∩ S, availableLoad H w e := by
  symm
  calc
    _ = ∑ e ∈ F ∩ S, ∑ T ∈ H, if e ∈ T then w T else 0 := by
      simp only [availableLoad,sum_filter]
    _ = ∑ T ∈ H, ∑ e ∈ F ∩ S, if e ∈ T then w T else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro T hT
      have heq : (F ∩ S).filter (fun e => e ∈ T) = T ∩ S := by
        ext e
        simp only [mem_filter,mem_inter]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hH T hT h.1,h.2⟩,h.1⟩⟩
      rw [← sum_filter,heq,sum_const,nsmul_eq_mul,mul_comm]

/-- Exact conditional drift of the degree monitor for an active step. -/
theorem active_resource_drift (w : Finset E → ℝ) {γ kNext : ℝ}
    (x : FrozenGreedyState E) (S : Finset E)
    (hx : frozenGreedyOpen w γ x) (hsub : ∀ T ∈ x.live, T ⊆ x.free) :
    let Z := ∑ T ∈ x.live, w T
    (∑ a, frozenGreedyKernel w (frozenGreedyIndex w γ x) a*
      (resourceCount S (frozenGreedyStep w γ kNext x a)-resourceCount S x)) =
      -(∑ e ∈ x.free ∩ S, availableLoad x.live w e)/Z := by
  intro Z
  rw [frozenGreedyKernel_sum w hx]
  calc
    _ = ∑ T ∈ x.live, (w T/Z)*(-((T ∩ S).card : ℝ)) := by
      apply sum_congr rfl
      intro T hT
      rw [active_resource_increment w x S T hx hT (hsub T hT)]
    _ = -(∑ T ∈ x.live, w T*((T ∩ S).card : ℝ))/Z := by
      simp only [div_eq_mul_inv,← sum_neg_distrib,sum_mul]
      exact sum_congr rfl (fun T _ => by ring)
    _ = _ := by rw [sum_weighted_monitor_incidence x.free S x.live w hsub]

/-- The uncentered jump of the active monitor is bounded by the maximum
number of monitor resources in one legal choice. Its absolute
conditional moment equals the negative of the drift. -/
theorem resource_monitor_step_bounds (w : Finset E → ℝ) {γ kNext : ℝ}
    (x : FrozenGreedyState E) (S : Finset E) (g : ℕ)
    (hsub : ∀ T ∈ x.live, T ⊆ x.free) (hg : ∀ T ∈ x.live, (T ∩ S).card ≤ g) :
    let p := frozenGreedyKernel w (frozenGreedyIndex w γ x)
    let Δ := fun a => resourceCount S (frozenGreedyStep w γ kNext x a)-resourceCount S x
    (∀ a, p a ≠ 0 → |Δ a| ≤ g) ∧
    (∑ a, p a*|Δ a|) = -(∑ a, p a*Δ a) := by
  intro p Δ
  have hΔ (a : Option (Finset E)) : Δ a ≤ 0 ∧ |Δ a| ≤ g := by
    by_cases hx : frozenGreedyOpen w γ x
    · cases a with
      | none => simp [Δ,frozenGreedyStep,hx,resourceCount]
      | some T =>
        by_cases hT : T ∈ x.live
        · dsimp only [Δ]
          rw [active_resource_increment w x S T hx hT (hsub T hT)]
          simp only [neg_nonpos, Nat.cast_nonneg,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
            true_and]
          exact_mod_cast hg T hT
        · simp [Δ,frozenGreedyStep,hx,hT,resourceCount]
    · dsimp only [Δ]
      rw [frozen_resource_increment w x S a hx,sub_self,abs_zero]
      exact ⟨le_rfl,Nat.cast_nonneg _⟩
  refine ⟨fun a _ => (hΔ a).2,?_⟩
  rw [← sum_neg_distrib]
  exact sum_congr rfl (fun a _ => by rw [abs_of_nonpos (hΔ a).1,mul_neg])

end
end DLP.Round8

#print axioms DLP.Round8.active_resource_increment
#print axioms DLP.Round8.sum_weighted_monitor_incidence
#print axioms DLP.Round8.active_resource_drift
#print axioms DLP.Round8.resource_monitor_step_bounds
