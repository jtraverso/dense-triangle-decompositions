module

public import R11LocalEventIndependence

@[expose] public section

namespace DLP.Round11
open Finset Pseudorandom

noncomputable section
open Classical

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

private theorem two_values_probability {p : ι → Ω → ℝ} (hp : IsPMF p)
    {i j : ι} (hij : i ≠ j) (a b : Ω) :
    pProb p (fun ω => ω i = a ∧ ω j = b) = p i a*p j b := by
  classical
  let s : Finset ι := {i,j}
  let f (k : ι) := if k = i then a else b
  calc
    _ = pProb p (fun ω => ∀ k ∈ s, ω k = f k) := by
      apply pProb_congr
      intro ω
      simp [s,f,hij.symm]
    _ = _ := by
      rw [pProb_cylinder hp]
      simp [s,f,hij,hij.symm]

set_option maxHeartbeats 1500000 in
/-- The probability of a relation on two different choices is its
weighted sum against their two marginal distributions. -/
theorem two_coordinate_probability {p : ι → Ω → ℝ} (hp : IsPMF p)
    {i j : ι} (hij : i ≠ j) (rel : Ω → Ω → Prop) :
    pProb p (fun ω => rel (ω i) (ω j)) = ∑ a, ∑ b, if rel a b then p i a*p j b else 0 := by
  classical
  let f (a b : Ω) (ω : ι → Ω) : ℝ := if rel a b ∧ ω i = a ∧ ω j = b then 1 else 0
  have hf (ω : ι → Ω) : (∑ a, ∑ b, f a b ω) = if rel (ω i) (ω j) then 1 else 0 := by
    rw [sum_eq_single (ω i)]
    · rw [sum_eq_single (ω j)]
      · simp [f]
      · intro b _ hb
        simp [f,Ne.symm hb]
      · simp
    · intro a _ ha
      simp [f,Ne.symm ha]
    · simp
  calc
    _ = pE p (fun ω => ∑ a, ∑ b, f a b ω) := by
      apply pProb_eq_pE
      · intro ω h; rw [hf,ite_eq_left h]
      · intro ω h; rw [hf,ite_eq_right h]
    _ = ∑ a, ∑ b, pE p (f a b) := by rw [pE_sum]; simp_rw [pE_sum]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      have he : pE p (f a b) = pProb p (fun ω => rel a b ∧ ω i = a ∧ ω j = b) := by
        symm
        apply pProb_eq_pE <;> intro ω h <;> simp [f,h]
      rw [he]
      by_cases h : rel a b
      · rw [ite_eq_left h]
        exact (pProb_congr (fun ω => by simp only [h,true_and])).trans (two_values_probability hp hij a b)
      · rw [ite_eq_right h]
        unfold pProb pE
        simp [h]

/-- A uniform conditional bound on the sum of the incident conflict
masses is also a bound on the sum of their unconditional probabilities. -/
theorem incident_probability_of_conditional {p : ι → Ω → ℝ} (hp : IsPMF p)
    (rel : ι → ι → Ω → Ω → Prop) (K : ℝ)
    (h : ∀ i a, 0 < p i a → (∑ j ∈ (univ : Finset ι).erase i,
      ∑ b, if rel i j a b then p j b else 0) ≤ K) :
    ∀ i, (∑ j ∈ (univ : Finset ι).erase i, pProb p (fun ω => rel i j (ω i) (ω j))) ≤ K := by
  classical
  intro i
  let J := (univ : Finset ι).erase i
  let q (j : ι) (a : Ω) := ∑ b, if rel i j a b then p j b else 0
  calc
    _ = ∑ j ∈ J, ∑ a, p i a*q j a := by
      apply sum_congr rfl
      intro j hj
      rw [two_coordinate_probability hp (Ne.symm (mem_erase.mp hj).1)]
      apply sum_congr rfl
      intro a _
      unfold q
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      by_cases hb : rel i j a b <;> simp [hb]
    _ = ∑ a, p i a*(∑ j ∈ J, q j a) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ a, p i a*K := by
      apply sum_le_sum
      intro a _
      rcases (hp.1 i a).lt_or_eq with ha | ha
      · exact mul_le_mul_of_nonneg_left (h i a ha) ha.le
      · simp [← ha]
    _ = _ := by rw [← sum_mul,hp.2 i,one_mul]

end
end DLP.Round11

#print axioms DLP.Round11.two_coordinate_probability
#print axioms DLP.Round11.incident_probability_of_conditional
