module

public import R08FreedmanInterface

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman

variable {n : ℕ} {S A X : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- At each time there is one independent table entry for each possible
state index. Only the entry at the current state index is read. -/
def decisionTableLaw (p : Fin n → S → A → ℝ) : Fin n → (S → A) → ℝ :=
  fun i row => ∏ s, p i s (row s)

theorem decisionTable_isPMF (p : Fin n → S → A → ℝ) (hp : ∀ i, IsPMF (p i)) :
    IsPMF (decisionTableLaw p) := by
  refine ⟨?_,?_⟩
  · exact fun i row => pw_nonneg (hp i) row
  · exact fun i => sum_pw (hp i)

theorem decisionTable_marginal (p : Fin n → S → A → ℝ) (hp : ∀ i, IsPMF (p i))
    (i : Fin n) (s : S) (f : A → ℝ) :
    (∑ row, decisionTableLaw p i row*f (row s)) = ∑ a, p i s a*f a :=
  pE_coord (hp i) s f

/-- The state may contain additional data, such as frozen values.
Only its decision index needs to range over a finite type. -/
def adaptiveState (index : X → S) (step : Fin n → X → A → X) (initial : X) :
    ℕ → (Fin n → S → A) → X
  | 0 => fun _ => initial
  | k+1 => fun ω =>
    let x := adaptiveState index step initial k ω
    if h : k < n then step ⟨k,h⟩ x (ω ⟨k,h⟩ (index x)) else x

omit [Fintype S] [DecidableEq S] [Fintype A] in
theorem adaptiveState_adapted (index : X → S) (step : Fin n → X → A → X)
    (initial : X) (k : ℕ) : Adapted k (adaptiveState index step initial k) := by
  induction k with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro ω ω' h
    have hx := ih ω ω' (fun i hi => h i (by omega))
    simp only [adaptiveState,hx]
    split
    · have he := h ⟨k,by assumption⟩ (by simp)
      rw [he]
    · rfl

/-- Conditional law of the successor, obtained by updating just the
new table. Its selected entry has the intended state-dependent law. -/
theorem adaptiveState_conditional (p : Fin n → S → A → ℝ) (hp : ∀ i, IsPMF (p i))
    (index : X → S) (step : Fin n → X → A → X) (initial : X)
    (i : Fin n) (ω : Fin n → S → A) (f : X → ℝ) :
    let x := adaptiveState index step initial i ω
    (∑ row, decisionTableLaw p i row *
      f (adaptiveState index step initial (i+1) (Function.update ω i row))) =
      ∑ a, p i (index x) a*f (step i x a) := by
  let x := adaptiveState index step initial i ω
  have hx := adaptiveState_adapted index step initial i
  calc
    _ = ∑ row, decisionTableLaw p i row * f (step i x (row (index x))) := by
      apply sum_congr rfl
      intro row _
      have h := hx.update i le_rfl ω row
      simp only [adaptiveState,dite_eq_left i.isLt,h,Function.update_self,x]
    _ = _ := decisionTable_marginal p hp i (index x) (fun a => f (step i x a))

/-- Predictable drift of the score through a single state transition. -/
def adaptiveDrift (p : Fin n → S → A → ℝ) (index : X → S)
    (step : Fin n → X → A → X) (g : ℕ → X → ℝ) (i : Fin n) (x : X) : ℝ :=
  ∑ a, p i (index x) a * (g (i+1) (step i x a)-g i x)

/-- Subtract the predictable drift at each previous step. -/
def compensatedScore (p : Fin n → S → A → ℝ) (index : X → S)
    (step : Fin n → X → A → X) (initial : X) (g : ℕ → X → ℝ)
    (k : ℕ) (ω : Fin n → S → A) : ℝ :=
  g k (adaptiveState index step initial k ω) -
    ∑ j ∈ range k, if h : j < n then
      adaptiveDrift p index step g ⟨j,h⟩ (adaptiveState index step initial j ω) else 0

theorem compensatedScore_adapted (p : Fin n → S → A → ℝ) (index : X → S)
    (step : Fin n → X → A → X) (initial : X) (g : ℕ → X → ℝ) (k : ℕ) :
    Adapted k (compensatedScore p index step initial g k) := by
  intro ω ω' h
  unfold compensatedScore
  rw [adaptiveState_adapted index step initial k ω ω' h]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [adaptiveState_adapted index step initial j ω ω' (fun i hi =>
    h i (hi.trans (mem_range.mp hj)))]

/-- The compensated adaptive score satisfies the repository's finite
exposure-martingale interface. A frozen transition can be encoded in
the state itself. -/
theorem compensatedScore_martingale (p : Fin n → S → A → ℝ) (hp : ∀ i, IsPMF (p i))
    (index : X → S) (step : Fin n → X → A → X) (initial : X) (g : ℕ → X → ℝ) :
    IsExposureMartingale (decisionTableLaw p) (compensatedScore p index step initial g) := by
  classical
  let Xk := compensatedScore p index step initial g
  have hX := compensatedScore_adapted p index step initial g
  refine ⟨hX,?_⟩
  intro i ω
  let x := adaptiveState index step initial i ω
  have hnext (row : S → A) :
      Xk (i+1) (Function.update ω i row) =
        Xk i ω+(g (i+1) (step i x (row (index x)))-g i x)-adaptiveDrift p index step g i x := by
    have hstate := (adaptiveState_adapted index step initial i).update i le_rfl ω row
    have hc := (hX i).update i le_rfl ω row
    change Xk i (Function.update ω i row) = Xk i ω at hc
    rw [← hc]
    unfold Xk compensatedScore
    rw [sum_range_succ]
    simp only [adaptiveState,dite_eq_left i.isLt,hstate,Function.update_self,x]
    ring
  have hsum := decisionTable_isPMF p hp
  change Xk i ω = ∑ row, decisionTableLaw p i row * Xk (i+1) (Function.update ω i row)
  symm
  calc
    _ = ∑ row, (decisionTableLaw p i row * Xk i ω +
        decisionTableLaw p i row * (g (i+1) (step i x (row (index x)))-g i x) -
        decisionTableLaw p i row * adaptiveDrift p index step g i x) := by
      exact sum_congr rfl (fun row _ => by rw [hnext]; ring)
    _ = Xk i ω +
        (∑ row, decisionTableLaw p i row * (g (i+1) (step i x (row (index x)))-g i x)) -
        adaptiveDrift p index step g i x := by
      rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← sum_mul,hsum.2 i,one_mul,one_mul]
    _ = _ := by
      rw [decisionTable_marginal p hp i (index x) (fun a => g (i+1) (step i x a)-g i x)]
      unfold adaptiveDrift
      ring

end DLP.Round8

#print axioms DLP.Round8.adaptiveState_conditional
#print axioms DLP.Round8.compensatedScore_martingale
