module

public import R10GibbsStationarity

@[expose] public section

namespace DLP.R10
open Finset

/-- A unit-load fibre with a positive seed has a unique positive entropy
maximizer and the maximizer has an edge-potential certificate. -/
theorem existsUnique_gibbs_entropy_maximizer {E T : Type*} [Fintype E] [Fintype T]
    (A : Matrix E T ℝ) (hA : ∀ e t, 0 ≤ A e t)
    (hunit : ∀ t, ∃ e, A e t = 1)
    (seed : T → ℝ) (hseed : ∀ t, 0 < seed t)
    (hsload : ∀ e, ∑ t, A e t * seed t = 1) :
    ∃! x : T → ℝ, (∀ t, 0 < x t) ∧ (∀ e, ∑ t, A e t * x t = 1) ∧
      (∀ y : T → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, A e t * y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      ∃ potential : E → ℝ, ∀ t, Real.log (x t) + 1 = ∑ e, A e t * potential e := by
  obtain ⟨x,hx,hload,hmax⟩ :=
    exists_entropy_maximizer A hA hunit seed (fun t => (hseed t).le) hsload
  have hpos := entropy_maximizer_pos A x seed hx hseed hload hsload hmax
  have hpot := entropy_maximizer_gibbs A x hpos hload hmax
  refine ⟨x,⟨hpos,hload,hmax,hpot⟩, ?_⟩
  rintro y ⟨hy,hyl,hymax,_⟩
  exact entropy_maximizer_unique A y x (fun t => (hy t).le) hx hyl hload
    (hmax y (fun t => (hy t).le) hyl) (hymax x hx hload) hymax

/-- With three incidences per face, a single constant shift of the
edge potentials absorbs both the entropy derivative's constant term
and the scaling of the face weights by the order. -/
theorem normalized_gibbs_potential {E T : Type*} [Fintype E]
    (A : Matrix E T ℝ) (x : T → ℝ) (potential : E → ℝ) {n : ℝ} (hn : 0 < n)
    (hx : ∀ t, 0 < x t) (hcolumn : ∀ t, ∑ e, A e t = 3)
    (hg : ∀ t, Real.log (x t)+1 = ∑ e, A e t*potential e) :
    ∃ q : E → ℝ, ∀ t, n*x t = Real.exp (∑ e, A e t*q e) := by
  let c := (Real.log n-1)/3
  refine ⟨fun e => potential e+c,fun t => ?_⟩
  have he : (∑ e, A e t*(potential e+c)) = Real.log (n*x t) := by
    simp only [mul_add,sum_add_distrib,← sum_mul,hcolumn,← hg]
    rw [Real.log_mul hn.ne' (hx t).ne']
    dsimp [c]
    ring
  rw [he, Real.exp_log (mul_pos hn (hx t))]

end DLP.R10

#print axioms DLP.R10.existsUnique_gibbs_entropy_maximizer
#print axioms DLP.R10.normalized_gibbs_potential
