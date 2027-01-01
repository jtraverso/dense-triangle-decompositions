module

public import R08AdaptiveExposure
public import R08GreedyPrefixPacking

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom

variable {n : ℕ} {S A X : Type*} [Fintype S] [DecidableEq S] [Fintype A]

omit [Fintype S] [DecidableEq S] [Fintype A] in
/-- An ordered adaptive prefix is a cylinder at the state indices of
the reference run. Agreement on those entries forces all visited states. -/
theorem adaptive_prefix_cylinder (index : X → S) (step : Fin n → X → A → X) (initial : X)
    (ω ω₀ : Fin n → S → A) (t : ℕ) :
    let s (i : ℕ) := index (adaptiveState index step initial i ω)
    let s₀ (i : ℕ) := index (adaptiveState index step initial i ω₀)
    (∀ i : Fin n, i.val < t → ω i (s i) = ω₀ i (s₀ i)) ↔
      (∀ i : Fin n, i.val < t → ω i (s₀ i) = ω₀ i (s₀ i)) := by
  intro s s₀
  have hind {k : ℕ} (ih : adaptiveState index step initial k ω =
      adaptiveState index step initial k ω₀)
      (h : ∀ i : Fin n, i.val = k → ω i (s₀ i) = ω₀ i (s₀ i)) :
      adaptiveState index step initial (k+1) ω = adaptiveState index step initial (k+1) ω₀ := by
    by_cases hkn : k < n
    · simpa only [adaptiveState,dite_eq_left hkn,ih] using
        congrArg (step ⟨k,hkn⟩ (adaptiveState index step initial k ω₀)) (h ⟨k,hkn⟩ rfl)
    · simpa only [adaptiveState,dite_eq_right hkn] using ih
  constructor <;> intro h
  · have hx (k : ℕ) (hk : k ≤ t) : adaptiveState index step initial k ω =
        adaptiveState index step initial k ω₀ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hs := ih (by omega)
        apply hind hs
        intro i hi
        have he : s i = s₀ i := by dsimp only [s,s₀]; rw [hi,hs]
        simpa only [he] using h i (by omega)
    intro i hi
    have he : s i = s₀ i := congrArg index (hx i hi.le)
    simpa only [he] using h i hi
  · have hx (k : ℕ) (hk : k ≤ t) : adaptiveState index step initial k ω =
        adaptiveState index step initial k ω₀ := by
      induction k with
      | zero => rfl
      | succ k ih => exact hind (ih (by omega)) (fun i hi => h i (by omega))
    intro i hi
    have he : s i = s₀ i := congrArg index (hx i hi.le)
    simpa only [he] using h i hi

set_option maxHeartbeats 1300000 in
/-- Probability of one fixed ordered prefix in the original product
space. Rows at times outside the prefix contribute a factor one. -/
theorem adaptive_ordered_prefix_probability (p : Fin n → S → A → ℝ) (hp : ∀ i, IsPMF (p i))
    (index : X → S) (step : Fin n → X → A → X) (initial : X) (ω₀ : Fin n → S → A) (t : ℕ) :
    let s (ω : Fin n → S → A) (i : ℕ) := index (adaptiveState index step initial i ω)
    pProb (decisionTableLaw p) (fun ω => ∀ i : Fin n, i.val < t → ω i (s ω i) = ω₀ i (s ω₀ i)) =
      ∏ i : Fin n, if i.val < t then p i (s ω₀ i) (ω₀ i (s ω₀ i)) else 1 := by
  classical
  intro s
  let g (i : Fin n) (row : S → A) : ℝ :=
    if i.val < t then (if row (s ω₀ i) = ω₀ i (s ω₀ i) then 1 else 0) else 1
  have he (ω : Fin n → S → A) :
      @ite ℝ (∀ i : Fin n, i.val < t → ω i (s ω i) = ω₀ i (s ω₀ i)) (Classical.propDecidable _) 1 0 =
        ∏ i, g i (ω i) := by
    have hc := adaptive_prefix_cylinder index step initial ω ω₀ t
    split
    · rename_i h
      have h' := hc.mp h
      symm
      apply prod_eq_one
      intro i _
      by_cases hi : i.val < t
      · have heq : ω i (s ω₀ i) = ω₀ i (s ω₀ i) := h' i hi
        simp [g,hi,heq]
      · simp [g,hi]
    · rename_i hn
      have h : ¬ (∀ i : Fin n, i.val < t → ω i (s ω₀ i) = ω₀ i (s ω₀ i)) := fun h' => hn (hc.mpr h')
      push Not at h
      obtain ⟨i,hi,hn⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [g,hi,hn])).symm
  calc
    _ = pE (decisionTableLaw p) (fun ω => ∏ i, g i (ω i)) := by
      unfold pProb
      exact congrArg (pE (decisionTableLaw p)) (funext he)
    _ = _ := (pE_prod g).trans ?_
  apply prod_congr rfl
  intro i _
  by_cases hi : i.val < t
  · rw [ite_eq_left hi]
    simp only [g,ite_eq_left hi]
    let f (a : A) : ℝ := if a = ω₀ i (s ω₀ i) then 1 else 0
    calc
      _ = ∑ a, p i (s ω₀ i) a * f a := decisionTable_marginal p hp i (s ω₀ i) f
      _ = _ := by
        rw [sum_eq_single (ω₀ i (s ω₀ i))]
        · simp [f]
        · intro a _ ha
          simp [f,ha]
        · simp
  · simp only [g,ite_eq_right hi,mul_one,(decisionTable_isPMF p hp).2]

set_option maxHeartbeats 1400000 in
/-- On a running greedy prefix, the actual ordered choices have
probability equal to the product of their live-weight ratios. -/
theorem runningGreedy_ordered_prefix_probability {E : Type*} [Fintype E] [DecidableEq E]
    (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T)
    (γ : ℝ) (k : ℕ → ℝ) (ω₀ : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (t : ℕ) (ht : t ≤ n) (hrun : (frozenGreedyRun F H w γ k t ω₀).running = true)
    (T : Fin n → Finset E) (hT : ∀ i : Fin n, i.val < t → frozenGreedyChoice F H w γ k ω₀ i = some (T i)) :
    pProb (decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w))
      (fun ω => ∀ i : Fin n, i.val < t → frozenGreedyChoice F H w γ k ω i = some (T i)) =
      ∏ i : Fin n, if i.val < t then w (T i)/(∑ C ∈ (frozenGreedyRun F H w γ k i ω₀).live, w C) else 1 := by
  classical
  have he : (fun ω => ∀ i : Fin n, i.val < t → frozenGreedyChoice F H w γ k ω i = some (T i)) =
      (fun ω => ∀ i : Fin n, i.val < t → frozenGreedyChoice F H w γ k ω i =
        frozenGreedyChoice F H w γ k ω₀ i) := by
    funext ω
    apply propext
    exact ⟨fun h i hi => (h i hi).trans (hT i hi).symm,fun h i hi => (h i hi).trans (hT i hi)⟩
  rw [he]
  have h := adaptive_ordered_prefix_probability (fun _ : Fin n => frozenGreedyKernel w)
    (fun _ => frozenGreedyKernel_isPMF w hw) (frozenGreedyIndex w γ)
    (fun i => frozenGreedyStep w γ (k (i+1))) (initialGreedyState F H w (k 0)) ω₀ t
  refine h.trans (prod_congr rfl ?_)
  intro i _
  by_cases hi : i.val < t
  · simp only [ite_eq_left hi]
    let x := frozenGreedyRun F H w γ k i ω₀
    change frozenGreedyKernel w (frozenGreedyIndex w γ x) (frozenGreedyChoice F H w γ k ω₀ i) = _
    have hr := running_prefix_of_terminal F H w γ k ω₀ ht hrun (i+1) (by omega)
    have hx : frozenGreedyOpen w γ x := by
      by_contra hn
      simp only [frozenGreedyRun,adaptiveState,dite_eq_left i.isLt] at hr
      change (frozenGreedyStep w γ (k (i+1)) x (frozenGreedyChoice F H w γ k ω₀ i)).running = true at hr
      simp [frozenGreedyStep,hn] at hr
    obtain ⟨U,hUH,hchoice,hsub,_⟩ := runningGreedy_choice F H w γ k ω₀ i hr
    have heq : U = T i := Option.some.inj (hchoice.symm.trans (hT i hi))
    have hlive : T i ∈ x.live := by
      rw [show x.live = H.filter (fun U => U ⊆ x.free) from frozenGreedyRun_live F H w γ k ω₀ i,← heq]
      exact mem_filter.mpr ⟨hUH,hsub⟩
    rw [hT i hi,frozenGreedyKernel_active w hx,ite_eq_left hlive]
  · simp only [ite_eq_right hi]

end DLP.Round8

#print axioms DLP.Round8.adaptive_prefix_cylinder
#print axioms DLP.Round8.adaptive_ordered_prefix_probability
#print axioms DLP.Round8.runningGreedy_ordered_prefix_probability
