module

public import R08Gronwall

@[expose] public section

namespace DLP.Round8

/-- Simultaneous exponent choices for the untyped R14–R16 counting
application. The cover needs twice the reserve exponent, and the
Gronwall slack leaves a stronger relative guard exponent. -/
theorem counting_exponent_window {s : ℝ} (hs : 0 < s) (hs' : s < 1/24) :
    ∃ a ζ δ β χ : ℝ,
      s < ζ ∧ 2*ζ < a ∧ a < 1/12 ∧ 0 < δ ∧ 0 < β ∧
      (6+δ)*a+β < 1/2 ∧ β < 1/2-a ∧ a < χ ∧
      χ < 1/2-(5+δ)*a-β := by
  let a := (2*s+1/12)/2
  have ha : 0 < a := by dsimp only [a]; linarith
  have has : 2*s < a := by dsimp only [a]; linarith
  have ha' : a < 1/12 := by dsimp only [a]; linarith
  let ζ := (s+a/2)/2
  let t := 1/2-6*a
  have ht : 0 < t := by dsimp only [t]; linarith
  let δ := t/(4*a)
  let β := t/4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hβ : 0 < β := by dsimp only [β]; positivity
  have heq : δ*a = t/4 := by
    dsimp only [δ]
    field_simp [ha.ne']
  have hslack : (6+δ)*a+β < 1/2 := by
    have hsum : (6+δ)*a+β = 6*a+t/2 := by rw [add_mul,heq]; dsimp only [β]; ring
    rw [hsum]
    dsimp only [t]
    linarith
  let χ := (a+(1/2-(5+δ)*a-β))/2
  refine ⟨a,ζ,δ,β,χ,?_,?_,ha',hδ,hβ,hslack,?_,?_,?_⟩
  · dsimp only [ζ]; linarith
  · dsimp only [ζ]; linarith
  · dsimp only [β,t]; linarith
  · dsimp only [χ]
    linarith only [hslack,show (6+δ)*a = (5+δ)*a+a by ring]
  · dsimp only [χ]
    linarith only [hslack,show (6+δ)*a = (5+δ)*a+a by ring]

end DLP.Round8

#print axioms DLP.Round8.counting_exponent_window
