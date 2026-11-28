module

public import R08Gronwall
public import R08RelativeScale

@[expose] public section

namespace DLP.Round8
open Finset

private theorem inverse_square_step {m : ℝ} (hm : 1 < m) :
    1/m^2 ≤ 1/(m-1)-1/m := by
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m-1 := by linarith
  have h : 1/(m-1)-1/m = 1/((m-1)*m) := by
    field_simp [hm₀.ne',hm₁.ne']
    ring
  rw [h]
  exact one_div_le_one_div_of_le (by positivity)
    (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) hm₀.le)

private theorem inverse_cube_step {m : ℝ} (hm : 1 < m) :
    1/m^3 ≤ 1/(m-1)^2-1/m^2 := by
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m-1 := by linarith
  have h : 1/(m-1)^2-1/m^2 = (2*m-1)/((m-1)^2*m^2) := by
    field_simp [hm₀.ne',hm₁.ne']
    ring
  rw [h]
  have hmv : (m-1)^2 ≤ m*(2*m-1) := by
    nlinarith [sq_nonneg m]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (m-1)^2*m^2 := by rw [one_mul]
    _ ≤ (m*(2*m-1))*m^2 := mul_le_mul_of_nonneg_right hmv (sq_nonneg m)
    _ = _ := by ring

theorem sum_inverse_square_remaining (m₀ : ℝ) (j : ℕ) (h : 0 < m₀-j) :
    (∑ i ∈ range j, (1 : ℝ)/(m₀-i)^2) ≤ 1/(m₀-j)-1/m₀ := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast at h
    have hj : 1 < m₀-(j : ℝ) := by linarith
    have hh := inverse_square_step hj
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,← sub_sub]
    linarith only [ih (by linarith : 0 < m₀-(j : ℝ)),hh]

theorem sum_inverse_cube_remaining (m₀ : ℝ) (j : ℕ) (h : 0 < m₀-j) :
    (∑ i ∈ range j, (1 : ℝ)/(m₀-i)^3) ≤ 1/(m₀-j)^2-1/m₀^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast at h
    have hj : 1 < m₀-(j : ℝ) := by linarith
    have hh := inverse_cube_step hj
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one,← sub_sub]
    linarith only [ih (by linarith : 0 < m₀-(j : ℝ)),hh]

/-- The accumulated additive drift at the quadratic scale, uniform
for every prefix and expressed in terms of the terminal mass. -/
theorem relative_drift_budget {n : ℕ} {m₀ B γ Rmax : ℝ} (R : Fin n → ℝ)
    (horizon : 0 < m₀-n) (hB : 0 ≤ B) (hγ₀ : 0 ≤ γ) (hγ : γ < 1)
    (hRmax : 0 ≤ Rmax) (hR : ∀ i, R i ≤ Rmax) (j : ℕ) (hj : j ≤ n) :
    let p := 2*Rmax*(1+γ)*B*m₀^2/(1-γ)
    let q := Rmax*(1+γ)*(1+2*(1+γ)/(1-γ))
    (∑ i ∈ range j, if h : i < n then
      driftRemainder γ (R ⟨i,h⟩) (m₀-(i : ℝ)) (relativeScale m₀ i) B else 0) ≤
      p/(m₀-n)^2+q/(m₀-n) := by
  intro p q
  have hden : 0 < 1-γ := by linarith
  have hpos : 0 < m₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hm : 0 < m₀-(j : ℝ) := by linarith
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  calc
    _ ≤ ∑ i ∈ range j, (p*(1/(m₀-(i : ℝ))^3)+q*(1/(m₀-(i : ℝ))^2)) := by
      apply sum_le_sum
      intro i hi
      have hin : i < n := (mem_range.mp hi).trans_le hj
      have hi' : (i : ℝ) ≤ j := by exact_mod_cast (mem_range.mp hi).le
      let m := m₀-(i : ℝ)
      have hm' : 0 < m := by dsimp only [m]; linarith
      have hk : 0 < relativeScale m₀ i := by
        change 0 < (m/m₀)^2
        positivity
      rw [dite_eq_left hin]
      calc
        _ ≤ driftRemainder γ Rmax m (relativeScale m₀ i) B := by
          unfold driftRemainder
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hR ⟨i,hin⟩) (by positivity)) (by positivity)
        _ = _ := by
          unfold driftRemainder relativeScale
          dsimp only [p,q]
          change Rmax*(1+γ)*(2*(1/m)*B/((m/m₀)^2*(1-γ))+
            (1/m)^2*(1+2*(1+γ)/(1-γ))) = _
          change _ = (2*Rmax*(1+γ)*B*m₀^2/(1-γ))*(1/m^3)+
            (Rmax*(1+γ)*(1+2*(1+γ)/(1-γ)))*(1/m^2)
          field_simp [hm'.ne',hden.ne',hpos.ne'] <;> ring
    _ = p*(∑ i ∈ range j, 1/(m₀-(i : ℝ))^3)+q*(∑ i ∈ range j, 1/(m₀-(i : ℝ))^2) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ p*(1/(m₀-(j : ℝ))^2-1/m₀^2)+q*(1/(m₀-(j : ℝ))-1/m₀) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_inverse_cube_remaining m₀ j hm) hp)
        (mul_le_mul_of_nonneg_left (sum_inverse_square_remaining m₀ j hm) hq)
    _ ≤ p*(1/(m₀-n)^2)+q*(1/(m₀-n)) := by
      have hmle : m₀-n ≤ m₀-(j : ℝ) := by linarith
      have hs : (m₀-n)^2 ≤ (m₀-(j : ℝ))^2 := (sq_le_sq₀ horizon.le hm.le).mpr hmle
      exact add_le_add
        (mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
          (one_div_le_one_div_of_le (by positivity) hs)) hp)
        (mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
          (one_div_le_one_div_of_le horizon hmle)) hq)
    _ = _ := by ring

end DLP.Round8

#print axioms DLP.Round8.sum_inverse_square_remaining
#print axioms DLP.Round8.sum_inverse_cube_remaining
#print axioms DLP.Round8.relative_drift_budget
