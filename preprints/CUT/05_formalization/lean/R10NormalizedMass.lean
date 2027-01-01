module

public import R10PotentialAlgebra

@[expose] public section

namespace DLP.R10
open Finset

/-- In normalized coordinates, three incidences per face and row loads
equal to the order give the total mass. The extension cap in each row
then bounds the number of faces by this normalized mass. -/
theorem normalized_mass_and_card {E T : Type*} [Fintype E] [Fintype T]
    (A : E → T → ℝ) (w : T → ℝ) (n : ℝ)
    (hcolumn : ∀ t, ∑ e, A e t = 3)
    (hload : ∀ e, ∑ t, A e t*w t = n)
    (hcap : ∀ e, ∑ t, A e t ≤ n) :
    (∑ t, w t) = n*(Fintype.card E : ℝ)/3 ∧ (Fintype.card T : ℝ) ≤ ∑ t, w t := by
  have hmass : (Fintype.card E : ℝ)*n = (∑ t, w t)*3 := by
    have h := incidence_pairing A w (fun _ => 1)
    simpa only [mul_one, one_mul, hload, hcolumn, sum_const, card_univ, nsmul_eq_mul,
      ← sum_mul] using h
  have hsize : 3*(Fintype.card T : ℝ) ≤ (Fintype.card E : ℝ)*n := by
    calc
      _ = ∑ t : T, (3 : ℝ) := by simp [mul_comm]
      _ = ∑ t, ∑ e, A e t := by simp only [hcolumn]
      _ = ∑ e, ∑ t, A e t := sum_comm
      _ ≤ ∑ e : E, n := sum_le_sum (fun e _ => hcap e)
      _ = _ := by simp
  constructor
  · nlinarith only [hmass]
  · nlinarith only [hmass,hsize]

end DLP.R10

#print axioms DLP.R10.normalized_mass_and_card
