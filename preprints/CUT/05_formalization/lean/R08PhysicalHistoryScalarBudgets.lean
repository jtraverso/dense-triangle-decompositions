module

public import R08GoodPhysicalHistories
public import R08PowerGronwallGuard
public import R08PowerFreedmanBudget

@[expose] public section

namespace DLP.Round8

/-- Uniform elementary bounds on the two monitored processes of R8.
The smallness of the guard and the inverse terminal mass controls the
Gronwall coefficient; the other bounds need only a fixed guard margin. -/
theorem physical_history_scalar_budgets {m b₀ B γ κ ℓ ν θ N : ℝ}
    (hm : 1 ≤ m) (hb₀ : 0 ≤ b₀) (hB : 0 ≤ B)
    (hγ₀ : 0 ≤ γ) (hγκ : γ ≤ κ) (hκ : κ ≤ 1/4)
    (hi : 1/m ≤ κ) (hℓ : 0 ≤ ℓ) (hθ : 0 ≤ θ) (hN : 0 ≤ N) :
    let r := (1+1/m)^2
    let v := (1+γ)/(1-γ)
    let d := 2*(1+γ)+2*(1+γ)^2/(1-γ)
    (4*r*v ≤ 4+40*κ) ∧
    2*r*v*B*(b₀/m)^2+(r*v*(1+2*v))/m ≤ 16*B*(b₀/m)^2+40/m ∧
    1+2*r*d*ℓ ≤ 1+64*ℓ ∧
    (r/m)*(2*(1+γ)+d)+(r*(b₀/m)^2)*(3*B) ≤ 44/m+12*B*(b₀/m)^2 ∧
    1+(2*N*(1+γ)/(1-γ))*ℓ ≤ 1+4*N*ℓ ∧
    N*(m/b₀)+2*ν+(2*θ*N/(1-γ))*ℓ ≤ N*(m/b₀)+2*ν+4*θ*N*ℓ := by
  intro r v d
  have hm₀ : 0 < m := by linarith
  have hκ₀ : 0 ≤ κ := hγ₀.trans hγκ
  have hγ : γ ≤ 1/4 := hγκ.trans hκ
  have hden : 0 < 1-γ := by linarith
  have hi₀ : 0 ≤ 1/m := by positivity
  have hi₁ : 1/m ≤ 1 := hi.trans (by linarith)
  have hr₀ : 0 ≤ r := sq_nonneg _
  have hr : r ≤ 4 := by
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1+1/m) (show 1+1/m ≤ 2 by linarith) 2).trans_eq (by norm_num)
  have hrκ : r ≤ 1+3*κ := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1+1/m by positivity) (show 1+1/m ≤ 1+κ by linarith) 2
    have hsq := mul_le_mul_of_nonneg_left (show κ ≤ (1 : ℝ) by linarith) hκ₀
    dsimp only [r]
    nlinarith only [hh,hsq]
  have hv₀ : 0 ≤ v := by dsimp [v]; positivity
  have hvκ : v ≤ 1+4*κ := by
    apply (div_le_iff₀ hden).mpr
    have hmul := mul_le_mul_of_nonneg_left hγ (show 0 ≤ 4*κ by positivity)
    nlinarith only [hγκ,hmul]
  have hv : v ≤ 2 := by linarith only [hvκ,hκ]
  have hrv : r*v ≤ 8 := (mul_le_mul hr hv hv₀ (by norm_num : 0 ≤ (4 : ℝ))).trans_eq (by norm_num)
  have hd' : d = 2*(1+γ)*(1+v) := by dsimp [d,v]; ring
  have hd₀ : 0 ≤ d := by rw [hd']; positivity
  have hd : d ≤ 8 := by
    rw [hd']
    have h := mul_le_mul (show 1+γ ≤ (5/4 : ℝ) by linarith) (show 1+v ≤ 3 by linarith)
      (show 0 ≤ 1+v by positivity) (by norm_num : 0 ≤ (5/4 : ℝ))
    linarith
  have hcoef : 4*r*v ≤ 4+40*κ := by
    have h := mul_le_mul hrκ hvκ hv₀ (by positivity : 0 ≤ 1+3*κ)
    have hsq := mul_le_mul_of_nonneg_left hκ hκ₀
    nlinarith only [h,hsq]
  have hI : 2*r*v*B*(b₀/m)^2 ≤ 16*B*(b₀/m)^2 := by
    have h := mul_le_mul_of_nonneg_right hrv (show 0 ≤ 2*B*(b₀/m)^2 by positivity)
    nlinarith only [h]
  have hII : (r*v*(1+2*v))/m ≤ 40/m := by
    apply div_le_div_of_nonneg_right _ hm₀.le
    have h := mul_le_mul hrv (show 1+2*v ≤ 5 by linarith) (by positivity : 0 ≤ 1+2*v)
      (by norm_num : 0 ≤ (8 : ℝ))
    linarith
  have hIII : 1+2*r*d*ℓ ≤ 1+64*ℓ := by
    have h := mul_le_mul hr hd hd₀ (by norm_num : 0 ≤ (4 : ℝ))
    have h' := mul_le_mul_of_nonneg_right h hℓ
    nlinarith only [h']
  have hIV : (r/m)*(2*(1+γ)+d) ≤ 44/m := by
    have h := mul_le_mul hr (show 2*(1+γ)+d ≤ 11 by linarith)
      (show 0 ≤ 2*(1+γ)+d by positivity) (by norm_num : 0 ≤ (4 : ℝ))
    have h' := div_le_div_of_nonneg_right h hm₀.le
    calc
      _ = (r*(2*(1+γ)+d))/m := by ring
      _ ≤ _ := by simpa only [show (4 : ℝ)*11 = 44 by norm_num] using h'
  have hV : (r*(b₀/m)^2)*(3*B) ≤ 12*B*(b₀/m)^2 := by
    have h := mul_le_mul_of_nonneg_right hr (show 0 ≤ (b₀/m)^2*(3*B) by positivity)
    nlinarith only [h]
  have hVI : (2*N*(1+γ)/(1-γ))*ℓ ≤ 4*N*ℓ := by
    have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*N*ℓ by positivity)
    convert h using 1 <;> (try dsimp [v]) <;> ring
  have hVII : 2*θ*N/(1-γ)*ℓ ≤ 4*θ*N*ℓ := by
    have ha := mul_le_mul_of_nonneg_right (show (2 : ℝ)*θ*N ≤ (4*θ*N)*(1-γ) by
      have h := mul_le_mul_of_nonneg_left (show (1/2 : ℝ) ≤ 1-γ by linarith)
        (show 0 ≤ 4*θ*N by positivity)
      nlinarith only [h]) hℓ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [ha]
  exact ⟨hcoef,add_le_add hI hII,hIII,add_le_add hIV hV,by linarith only [hVI],by linarith only [hVII]⟩

end DLP.Round8

#print axioms DLP.Round8.physical_history_scalar_budgets
