module

public import R08LiveNormalization

@[expose] public section

namespace DLP.Round8
open Finset

variable {E : Type*} [DecidableEq E]

/-- The two weighted averages in the exact one-step identity are
controlled by the current row error and the maximum face weight. -/
theorem live_row_weighted_averages (H : Finset (Finset E)) (w : Finset E → ℝ)
    (e : E) (y : E → ℝ) {U B : ℝ}
    (hu : 0 < availableLoad H w e)
    (hw : ∀ T ∈ H, 0 ≤ w T ∧ w T ≤ B)
    (hthree : ∀ T ∈ H, T.card = 3)
    (hy : ∀ T ∈ H, ∀ f ∈ T, |y f| ≤ U) :
    let S := H.filter (fun T => e ∈ T)
    |(∑ T ∈ S, w T*(∑ f ∈ T.erase e, y f))/availableLoad H w e| ≤ 2*U ∧
      0 ≤ (∑ T ∈ S, (w T)^2)/availableLoad H w e ∧
      (∑ T ∈ S, (w T)^2)/availableLoad H w e ≤ B := by
  classical
  intro S
  have hwt (T : Finset E) (hT : T ∈ S) : 0 ≤ w T ∧ w T ≤ B :=
    hw T (mem_filter.mp hT).1
  have hrow (T : Finset E) (hT : T ∈ S) : |∑ f ∈ T.erase e, y f| ≤ 2*U := by
    obtain ⟨hTH,heT⟩ := mem_filter.mp hT
    have hc : (T.erase e).card = 2 := by rw [card_erase_of_mem heT,hthree T hTH]
    calc
      _ ≤ ∑ f ∈ T.erase e, |y f| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _f ∈ T.erase e, U :=
        sum_le_sum (fun f hf => hy T hTH f (mem_of_mem_erase hf))
      _ = _ := by simp [hc,nsmul_eq_mul]
  refine ⟨?_,div_nonneg (sum_nonneg (fun T _ => sq_nonneg (w T))) hu.le,?_⟩
  · rw [abs_div,abs_of_pos hu]
    apply (div_le_iff₀ hu).mpr
    calc
      _ ≤ ∑ T ∈ S, |w T*(∑ f ∈ T.erase e, y f)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ T ∈ S, (2*U)*w T := by
        apply sum_le_sum
        intro T hT
        rw [abs_mul,abs_of_nonneg (hwt T hT).1,mul_comm (2*U)]
        exact mul_le_mul_of_nonneg_left (hrow T hT) (hwt T hT).1
      _ = _ := by rw [← mul_sum]; rfl
  · apply (div_le_iff₀ hu).mpr
    calc
      _ ≤ ∑ T ∈ S, B*w T := by
        apply sum_le_sum
        intro T hT
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hwt T hT).2 (hwt T hT).1
      _ = _ := by rw [← mul_sum]; rfl

/-- A live row has positive load and its probability of being covered
is bounded in terms of the remaining triple count. -/
theorem live_cover_probability (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (e : E) (y : E → ℝ) {k m γ : ℝ}
    (he : e ∈ F) (hk : 0 < k) (hm : 0 < m) (hγ : γ < 1)
    (hF : (F.card : ℝ) = 3*m)
    (hH : ∀ T ∈ H, T ⊆ F ∧ T.card = 3)
    (hload : ∀ f ∈ F, availableLoad H w f = k*(1+y f))
    (hy : ∀ f ∈ F, |y f| ≤ γ) :
    let Z := ∑ T ∈ H, w T
    let u := availableLoad H w e
    let d := (∑ f ∈ F, y f)/(3*m)
    0 < Z ∧ 0 < u ∧ 1-γ ≤ 1+d ∧
      u/Z = (1+y e)*(1/m)/(1+d) ∧
      u/Z ≤ (1/m)*(1+γ)/(1-γ) := by
  intro Z u d
  have hd : |d| ≤ γ := abs_mean_live_deviation_le F y hm hF hy
  have hd' : 1-γ ≤ 1+d := by linarith [(abs_le.mp hd).1]
  have hpos : 0 < 1+d := by linarith
  have huz : u = k*(1+y e) := hload e he
  have hze : Z = m*k*(1+d) := live_mass_normalization F H w y hm hF hH hload
  have huy : 0 < 1+y e := by linarith [(abs_le.mp (hy e he)).1]
  have hz : 0 < Z := hze ▸ (by positivity)
  have hu : 0 < u := huz ▸ (by positivity)
  have hr : u/Z = (1+y e)*(1/m)/(1+d) := by
    rw [huz,hze]
    field_simp [hm.ne',hk.ne',hpos.ne']
  refine ⟨hz,hu,hd',hr,?_⟩
  rw [hr,mul_comm (1+y e)]
  calc
    _ ≤ (1/m)*(1+γ)/(1+d) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hy e he)).2]) (by positivity))
        hpos.le
    _ ≤ _ := div_le_div_of_nonneg_left
      (mul_nonneg (by positivity) (by linarith [(abs_le.mp (hy e he)).2])) (by linarith) hd'

/-- Quantitative drift for the actual live rows and the physical
weighted transition. The guard parameter is retained explicitly. -/
theorem physical_weighted_drift_le (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (e : E) (y : E → ℝ) {k m R γ U B : ℝ}
    (he : e ∈ F) (hk : 0 < k) (hm : 1 ≤ m) (hR : 0 ≤ R)
    (hscale : R*(1-1/m)^2 = 1) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hF : (F.card : ℝ) = 3*m)
    (hH : ∀ T ∈ H, T ⊆ F ∧ T.card = 3)
    (hlin : ∀ T ∈ H, ∀ C ∈ H, T ≠ C → (T ∩ C).card ≤ 1)
    (hload : ∀ f ∈ F, availableLoad H w f = k*(1+y f))
    (hy : ∀ f ∈ F, |y f| ≤ γ) (hyU : ∀ f ∈ F, |y f| ≤ U)
    (hw : ∀ T ∈ H, 0 ≤ w T ∧ w T ≤ B) :
    let Z := ∑ T ∈ H, w T
    let h : ℝ := 1/m
    |∑ C ∈ H, (w C/Z)*
      (if e ∈ C then 0 else (R-1)*(1+y e)-R/k*liveLoadLoss H w e C)| ≤
      R*(1+γ)*(4*h*U/(1-γ)+2*h*B/(k*(1-γ))+
        h^2*(1+2*(1+γ)/(1-γ))) := by
  classical
  intro Z h
  let d := (∑ f ∈ F, y f)/(3*m)
  have hm' : 0 < m := by linarith
  obtain ⟨hZ,hu,hd,hr,hq⟩ := live_cover_probability F H w e y he hk hm' hγ₁ hF hH hload hy
  have hthree (T : Finset E) (hT : T ∈ H) : T.card = 3 := (hH T hT).2
  obtain ⟨ht,hq₀,hqB⟩ := live_row_weighted_averages H w e y hu hw hthree
    (fun T hT f hf => hyU f ((hH T hT).1 hf))
  have hQ : 0 ≤ availableLoad H w e/Z := div_nonneg hu.le hZ.le
  have hd' : 1+d ≠ 0 := by
    change 1-γ ≤ 1+d at hd
    linarith
  rw [physical_weighted_relative_drift H w e y hk.ne' hd' hscale hlin hthree
    (fun T hT f hf => hload f ((hH T hT).1 hf)) hZ.ne' hu.ne' hr]
  exact relative_drift_bound hR (by positivity) ((div_le_iff₀ hm').mpr (by simpa using hm))
    hk hγ hγ₁ (hy e he) (abs_mean_live_deviation_le F y hm' hF hy)
    (abs_mean_live_deviation_le F y hm' hF hyU) ht hq₀ hqB hQ hq

/-- Pointwise jump control on the same step, including the frozen
outcomes in which the selected face covers the row. -/
theorem physical_relative_jump_le (H : Finset (Finset E)) (w : Finset E → ℝ)
    (e : E) (C : Finset E) {R y k h γ B : ℝ}
    (hC : C.card = 3) (hR : 1 ≤ R) (hk : 0 < k) (hh : 0 ≤ h)
    (hy : |y| ≤ γ) (hγ : γ < 1) (hB : 0 ≤ B) (hs : R*(1-h)^2 = 1)
    (hw : ∀ T ∈ H, 0 ≤ w T ∧ w T ≤ B)
    (hlin : ∀ T ∈ H, ∀ C ∈ H, T ≠ C → (T ∩ C).card ≤ 1) :
    |if e ∈ C then 0 else (R-1)*(1+y)-R/k*liveLoadLoss H w e C| ≤
      2*R*h*(1+γ)+R/k*(3*B) := by
  have hR' : 0 ≤ R := by linarith
  have hγ' : 0 ≤ γ := (abs_nonneg _).trans hy
  by_cases he : e ∈ C
  · rw [ite_eq_left he,abs_zero]
    positivity
  · rw [ite_eq_right he]
    have hL : 0 ≤ liveLoadLoss H w e C := by
      unfold liveLoadLoss
      exact sum_nonneg (fun T hT => (hw T (mem_filter.mp hT).1).1)
    have hL' := live_load_loss_le H w e C hB (fun T hT => (hw T hT).2) hlin
    rw [hC,Nat.cast_ofNat] at hL'
    have hy₀ : 0 ≤ 1+y := by linarith [(abs_le.mp hy).1]
    have hnorm : R-1 ≤ 2*R*h := by
      have heq : R-1 = R*(2*h-h^2) := by nlinarith only [hs]
      rw [heq]
      nlinarith only [mul_nonneg hR' (sq_nonneg h)]
    calc
      _ ≤ |(R-1)*(1+y)|+|R/k*liveLoadLoss H w e C| := by
        simpa only [sub_eq_add_neg,abs_neg] using
          abs_add_le ((R-1)*(1+y)) (-(R/k*liveLoadLoss H w e C))
      _ = (R-1)*(1+y)+R/k*liveLoadLoss H w e C := by
        rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hR) hy₀),
          abs_of_nonneg (mul_nonneg (div_nonneg hR' hk.le) hL)]
      _ ≤ _ := add_le_add
        ((mul_le_mul_of_nonneg_right hnorm hy₀).trans
          (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hy).2]) (by positivity)))
        (mul_le_mul_of_nonneg_left hL' (by positivity))

/-- Before conditioning over prefixes, the live step already has
expected lost load proportional to the reciprocal remaining mass. -/
theorem physical_expected_load_loss_le (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (e : E) (y : E → ℝ) {k m γ : ℝ}
    (he : e ∈ F) (hk : 0 < k) (hm : 0 < m) (hγ : γ < 1)
    (hF : (F.card : ℝ) = 3*m)
    (hH : ∀ T ∈ H, T ⊆ F ∧ T.card = 3)
    (hlin : ∀ T ∈ H, ∀ C ∈ H, T ≠ C → (T ∩ C).card ≤ 1)
    (hload : ∀ f ∈ F, availableLoad H w f = k*(1+y f))
    (hy : ∀ f ∈ F, |y f| ≤ γ) (hw : ∀ T ∈ H, 0 ≤ w T) :
    let Z := ∑ T ∈ H, w T
    (∑ C ∈ H, (w C/Z)*liveLoadLoss H w e C) ≤
      2*k*(1+γ)^2/(m*(1-γ)) := by
  classical
  intro Z
  obtain ⟨hZ,_,_,_,hq⟩ := live_cover_probability F H w e y he hk hm hγ hF hH hload hy
  have hγ' : 0 ≤ γ := (abs_nonneg _).trans (hy e he)
  have hsum (T : Finset E) (hT : T ∈ H.filter (fun T => e ∈ T)) :
      (∑ f ∈ T.erase e, (availableLoad H w f-w T)) ≤ 2*k*(1+γ) := by
    obtain ⟨hTH,heT⟩ := mem_filter.mp hT
    have hc : (T.erase e).card = 2 := by rw [card_erase_of_mem heT,(hH T hTH).2]
    calc
      _ ≤ ∑ _f ∈ T.erase e, k*(1+γ) := by
        apply sum_le_sum
        intro f hf
        have hfF := (hH T hTH).1 (mem_of_mem_erase hf)
        rw [hload f hfF]
        exact (sub_le_self _ (hw T hTH)).trans
          (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hy f hfF)).2]) hk.le)
      _ = _ := by
        simp [hc,nsmul_eq_mul]
        ring
  calc
    _ = (∑ C ∈ H, w C*liveLoadLoss H w e C)/Z := by
      simp only [div_eq_mul_inv,sum_mul]
      exact sum_congr rfl (fun C _ => by ring)
    _ ≤ (2*k*(1+γ)*availableLoad H w e)/Z := by
      apply div_le_div_of_nonneg_right _ hZ.le
      rw [linear_live_load_loss H w e hlin,availableLoad,mul_sum]
      apply sum_le_sum
      intro T hT
      rw [mul_comm (2*k*(1+γ))]
      exact mul_le_mul_of_nonneg_left (hsum T hT) (hw T (mem_filter.mp hT).1)
    _ = 2*k*(1+γ)*(availableLoad H w e/Z) := by ring
    _ ≤ 2*k*(1+γ)*((1/m)*(1+γ)/(1-γ)) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by field_simp [hm.ne',show 1-γ ≠ 0 by linarith]

/-- Conditional absolute moment of the live jump, before martingale
centering. In particular, the coefficient of (1/m) is uniform in
the maximum face weight and the load scale. -/
theorem physical_expected_absolute_jump_le (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (e : E) (y : E → ℝ) {k m R γ : ℝ}
    (he : e ∈ F) (hk : 0 < k) (hm : 0 < m) (hR : 1 ≤ R) (hγ : γ < 1)
    (hs : R*(1-1/m)^2 = 1) (hF : (F.card : ℝ) = 3*m)
    (hH : ∀ T ∈ H, T ⊆ F ∧ T.card = 3)
    (hlin : ∀ T ∈ H, ∀ C ∈ H, T ≠ C → (T ∩ C).card ≤ 1)
    (hload : ∀ f ∈ F, availableLoad H w f = k*(1+y f))
    (hy : ∀ f ∈ F, |y f| ≤ γ) (hw : ∀ T ∈ H, 0 ≤ w T) :
    let Z := ∑ T ∈ H, w T
    (∑ C ∈ H, (w C/Z)*
      |if e ∈ C then 0 else (R-1)*(1+y e)-R/k*liveLoadLoss H w e C|) ≤
      (R/m)*(2*(1+γ)+2*(1+γ)^2/(1-γ)) := by
  classical
  intro Z
  let A := (R-1)*(1+y e)
  let p (T : Finset E) := w T/Z
  let L (T : Finset E) := liveLoadLoss H w e T
  obtain ⟨hZ,_,_,_,_⟩ := live_cover_probability F H w e y he hk hm hγ hF hH hload hy
  have hp (T : Finset E) (hT : T ∈ H) : 0 ≤ p T := div_nonneg (hw T hT) hZ.le
  have hpsum : ∑ T ∈ H, p T = 1 := by
    simp only [p,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hZ.ne'
  have hmean : (∑ T ∈ H, p T*L T) ≤ 2*k*(1+γ)^2/(m*(1-γ)) :=
    physical_expected_load_loss_le F H w e y he hk hm hγ hF hH hlin hload hy hw
  have hy₀ : 0 ≤ 1+y e := by linarith [(abs_le.mp (hy e he)).1]
  have hR' : 0 ≤ R := by linarith
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hR) hy₀
  have hnorm : R-1 ≤ 2*R*(1/m) := by
    have heq : R-1 = R*(2*(1/m)-(1/m)^2) := by nlinarith only [hs]
    rw [heq]
    nlinarith only [mul_nonneg hR' (sq_nonneg (1/m))]
  have hA' : A ≤ 2*R*(1/m)*(1+γ) :=
    (mul_le_mul_of_nonneg_right hnorm hy₀).trans
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hy e he)).2]) (by positivity))
  have hjump (T : Finset E) : |if e ∈ T then 0 else A-R/k*L T| ≤ A+R/k*L T := by
    have hL : 0 ≤ L T := by
      unfold L liveLoadLoss
      exact sum_nonneg (fun U hU => hw U (mem_filter.mp hU).1)
    have hRL := mul_nonneg (div_nonneg hR' hk.le) hL
    by_cases hT : e ∈ T
    · rw [ite_eq_left hT,abs_zero]
      exact add_nonneg hA hRL
    · rw [ite_eq_right hT]
      have hh := abs_add_le A (-(R/k*L T))
      rw [abs_of_nonneg hA,abs_neg,abs_of_nonneg hRL] at hh
      simpa only [sub_eq_add_neg] using hh
  calc
    _ ≤ ∑ T ∈ H, p T*(A+R/k*L T) :=
      sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (hjump T) (hp T hT))
    _ = A+R/k*(∑ T ∈ H, p T*L T) := by
      calc
        _ = ∑ T ∈ H, (p T*A+(R/k)*(p T*L T)) :=
          sum_congr rfl (fun T _ => by ring)
        _ = _ := by rw [sum_add_distrib,← sum_mul,← mul_sum,hpsum,one_mul]
    _ ≤ 2*R*(1/m)*(1+γ)+R/k*(2*k*(1+γ)^2/(m*(1-γ))) :=
      add_le_add hA' (mul_le_mul_of_nonneg_left hmean (by positivity))
    _ = _ := by field_simp [hk.ne',hm.ne',show 1-γ ≠ 0 by linarith]

end DLP.Round8

#print axioms DLP.Round8.live_row_weighted_averages
#print axioms DLP.Round8.live_cover_probability
#print axioms DLP.Round8.physical_weighted_drift_le
#print axioms DLP.Round8.physical_relative_jump_le
#print axioms DLP.Round8.physical_expected_load_loss_le
#print axioms DLP.Round8.physical_expected_absolute_jump_le
