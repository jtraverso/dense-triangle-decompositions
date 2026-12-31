module

public import R08LinearLoss

@[expose] public section

namespace DLP.Round8
open Finset

variable {E : Type*} [DecidableEq E]

/-- On a surviving row the next load is obtained by removing exactly the
triangles that meet the chosen triangle. -/
theorem surviving_load_after_choice (H : Finset (Finset E)) (w : Finset E → ℝ)
    (e : E) (C : Finset E) (he : e ∉ C) :
    availableLoad (H.filter (fun T => Disjoint T C)) w e =
      availableLoad H w e-liveLoadLoss H w e C := by
  classical
  let S := H.filter (fun T => e ∈ T)
  have hremain : ((H.filter (fun T => Disjoint T C)).filter fun T => e ∈ T) =
      S.filter (fun T => Disjoint T C) := by
    ext T
    simp only [S,mem_filter]
    tauto
  have hlost : (H.filter (fun T => e ∈ T ∧ e ∉ C ∧ ¬Disjoint T C)) =
      S.filter (fun T => ¬Disjoint T C) := by
    ext T
    simp only [S,mem_filter,he,not_false_eq_true,true_and,and_assoc]
  unfold availableLoad liveLoadLoss
  rw [hremain,hlost]
  exact eq_sub_of_add_eq (sum_filter_add_sum_filter_not S (fun T => Disjoint T C) w)

/-- The live part of the frozen relative process has the increment used
in the weighted drift calculation. -/
theorem frozen_relative_increment_after_choice (H : Finset (Finset E)) (w : Finset E → ℝ)
    (e : E) (C : Finset E) {k R y : ℝ} (hk : k ≠ 0) (hR : R ≠ 0)
    (hu : availableLoad H w e = k*(1+y)) :
    (if e ∈ C then y
      else availableLoad (H.filter (fun T => Disjoint T C)) w e/(k/R)-1)-y =
      if e ∈ C then 0 else (R-1)*(1+y)-R/k*liveLoadLoss H w e C := by
  classical
  by_cases he : e ∈ C
  · simp [he]
  · rw [ite_eq_right he,ite_eq_right he,surviving_load_after_choice H w e C he,hu]
    field_simp [hk,hR] <;> ring

/-- Rewrite the exact unnormalized loss in relative load coordinates.
The last term counts the exclusion of the chosen triangle on both
other resource rows. -/
theorem live_loss_in_relative_coordinates (H : Finset (Finset E)) (w : Finset E → ℝ)
    (e : E) (y : E → ℝ) (k : ℝ)
    (hlin : ∀ T ∈ H, ∀ C ∈ H, T ≠ C → (T ∩ C).card ≤ 1)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hload : ∀ T ∈ H, ∀ f ∈ T, availableLoad H w f = k*(1+y f)) :
    (∑ C ∈ H, w C*liveLoadLoss H w e C) =
      2*k*availableLoad H w e +
        k*(∑ T ∈ H.filter (fun T => e ∈ T), w T*(∑ f ∈ T.erase e, y f)) -
        2*(∑ T ∈ H.filter (fun T => e ∈ T), (w T)^2) := by
  classical
  rw [linear_live_load_loss H w e hlin]
  let S := H.filter (fun T => e ∈ T)
  have hrow (T : Finset E) (hT : T ∈ S) :
      (∑ f ∈ T.erase e, (availableLoad H w f-w T)) =
        2*k+k*(∑ f ∈ T.erase e, y f)-2*w T := by
    obtain ⟨hTH,heT⟩ := mem_filter.mp hT
    have hc : (T.erase e).card = 2 := by rw [card_erase_of_mem heT,hthree T hTH]
    calc
      _ = ∑ f ∈ T.erase e, (k+k*y f-w T) := by
        exact sum_congr rfl (fun f hf => by
          rw [hload T hTH f (mem_of_mem_erase hf)]
          ring)
      _ = _ := by
        simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,hc,nsmul_eq_mul,
          Nat.cast_ofNat]
  change (∑ T ∈ S, _) = 2*k*(∑ T ∈ S, w T)+_ - _
  calc
    _ = ∑ T ∈ S, (2*k*w T+k*(w T*(∑ f ∈ T.erase e, y f))-2*(w T)^2) := by
      apply sum_congr rfl
      intro T hT
      rw [hrow T hT]
      ring
    _ = _ := by simp only [S,sum_sub_distrib,sum_add_distrib,← mul_sum]

/-- Expected active increment under the weighted choice of a live
triangle, with zero increment on death. -/
theorem physical_weighted_relative_drift (H : Finset (Finset E)) (w : Finset E → ℝ)
    (e : E) (y : E → ℝ) {k R h d : ℝ}
    (hk : k ≠ 0) (hd : 1+d ≠ 0) (hR : R*(1-h)^2 = 1)
    (hlin : ∀ T ∈ H, ∀ C ∈ H, T ≠ C → (T ∩ C).card ≤ 1)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hload : ∀ T ∈ H, ∀ f ∈ T, availableLoad H w f = k*(1+y f)) :
    let Z := ∑ C ∈ H, w C
    let u := availableLoad H w e
    let t := (∑ T ∈ H.filter (fun T => e ∈ T), w T*(∑ f ∈ T.erase e, y f))/u
    let q := (∑ T ∈ H.filter (fun T => e ∈ T), (w T)^2)/u
    Z ≠ 0 → u ≠ 0 → u/Z = (1+y e)*h/(1+d) →
    (∑ C ∈ H, (w C/Z)*
      (if e ∈ C then 0 else (R-1)*(1+y e)-R/k*liveLoadLoss H w e C)) =
      R*(1+y e)*(h*(2*d-t)/(1+d)+2*h*q/(k*(1+d))-h^2-(2*h-h^2)*(u/Z)) := by
  classical
  intro Z u t q hZ hu hratio
  let β := (R-1)*(1+y e)
  have hfreeze (C : Finset E) (he : e ∈ C) : liveLoadLoss H w e C = 0 := by
    simp [liveLoadLoss,he]
  have hsum : (∑ C ∈ H, (w C/Z)*
      (if e ∈ C then 0 else β-R/k*liveLoadLoss H w e C)) =
      β*(1-u/Z)-R/k*((∑ C ∈ H, w C*liveLoadLoss H w e C)/Z) := calc
    _ = ∑ C ∈ H, (β*((w C-(if e ∈ C then w C else 0))/Z)-
         (R/k)*((w C*liveLoadLoss H w e C)/Z)) := by
      apply sum_congr rfl
      intro C _
      by_cases he : e ∈ C
      · simp [he,hfreeze C he]
      · simp only [ite_eq_right he,sub_zero]
        ring
    _ = _ := by
      have hmeanTerm : (∑ C ∈ H, (w C-(if e ∈ C then w C else 0))/Z) =
          (Z-u)/Z := by
        simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib]
        rw [← sum_filter] <;> rfl
      have hLoss : (∑ C ∈ H, (w C*liveLoadLoss H w e C)/Z) =
          (∑ C ∈ H, w C*liveLoadLoss H w e C)/Z := by
        simp only [div_eq_mul_inv,← sum_mul]
      rw [sum_sub_distrib,← mul_sum,← mul_sum,hmeanTerm,hLoss,sub_div,div_self hZ]
  rw [hsum,← relative_drift_cancellation R (y e) d t q h k (u/Z) hR hd hk]
  rw [live_loss_in_relative_coordinates H w e y k hlin hthree hload]
  have ht : (∑ T ∈ H.filter (fun T => e ∈ T), w T*(∑ f ∈ T.erase e, y f)) = t*u := by
    dsimp only [t]
    exact (div_mul_cancel₀ _ hu).symm
  have hq : (∑ T ∈ H.filter (fun T => e ∈ T), (w T)^2) = q*u := by
    dsimp only [q]
    exact (div_mul_cancel₀ _ hu).symm
  rw [ht,hq]
  change β*(1-u/Z)-R/k*((2*k*u+k*(t*u)-2*(q*u))/Z) =
      β*(1-u/Z)-R*(1+y e)*h/(1+d)*(2+t-2*q/k)
  rw [show R*(1+y e)*h/(1+d) = R*(u/Z) by rw [hratio]; ring]
  field_simp [hk,hZ] <;> ring

end DLP.Round8

#print axioms DLP.Round8.live_loss_in_relative_coordinates
#print axioms DLP.Round8.physical_weighted_relative_drift
#print axioms DLP.Round8.surviving_load_after_choice
#print axioms DLP.Round8.frozen_relative_increment_after_choice
