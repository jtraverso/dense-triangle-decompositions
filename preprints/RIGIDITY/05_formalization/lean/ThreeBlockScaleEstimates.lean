import ThreeBlockReserveTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DLP.PaperC

open Finset

/-- Normalize the cell and count bounds at a scale of total size `n`.
The smallest cell has size `m`, and `K * Λ` bounds `n / m`. -/
theorem reserve_scale_normalization {K Λ m n x p θ : ℝ}
    (hK : 0 < K) (hΛ : 0 < Λ) (hn : 0 < n)
    (hmx : m ≤ x) (hxn : x ≤ n) (hOrder : n ≤ (K * Λ) * m)
    (hθ : 0 ≤ θ) (hp : θ * m^2 ≤ p) :
    (1 / (K * Λ)) * n ≤ x ∧ x ≤ n ∧
      (θ / (K * Λ)^2) * n^2 ≤ p := by
  have hKΛ : 0 < K * Λ := mul_pos hK hΛ
  have hmn : n / (K * Λ) ≤ m := (div_le_iff₀ hKΛ).2 (by simpa [mul_comm] using hOrder)
  refine ⟨?_, hxn, ?_⟩
  · calc
      (1 / (K * Λ)) * n = n / (K * Λ) := by ring
      _ ≤ x := hmn.trans hmx
  · calc
      (θ / (K * Λ)^2) * n^2 = θ * (n / (K * Λ))^2 := by rw [div_pow]; ring
      _ ≤ θ * m^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hn.le hKΛ.le) hmn _) hθ
      _ ≤ p := hp

/-- A bulk type through a pair supplies its reserve density lower
bound on a group whose two cell sizes are at most `Λ m`. -/
theorem reserve_scale_pair_density {Λ m x y θ p b : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (hx : 0 < x) (hy : 0 < y)
    (hxm : x ≤ Λ * m) (hym : y ≤ Λ * m)
    (hθ : 0 ≤ θ) (hp : θ * m^2 ≤ p) (hb : p ≤ b) :
    θ / Λ^2 ≤ b / (x * y) := by
  have hd : x * y ≤ (Λ * m)^2 := by
    rw [pow_two]
    exact mul_le_mul hxm hym hy.le (mul_pos hΛ hm).le
  apply (le_div_iff₀ (mul_pos hx hy)).2
  calc
    (θ / Λ^2) * (x * y) ≤ (θ / Λ^2) * (Λ * m)^2 :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = θ * m^2 := by rw [mul_pow]; field_simp
    _ ≤ b := hp.trans hb

/-- Bounds on type counts, cell sizes and pair densities give the
pointwise bounds for the written starting weight. -/
theorem reserve_starting_weight_bounds
    {n η γ θ p mx my mz dxy dxz dyz : ℝ}
    (hn : 0 < n) (hη : 0 < η) (hγ : 0 < γ) (hθ : 0 < θ)
    (hx : η * n ≤ mx ∧ mx ≤ n) (hy : η * n ≤ my ∧ my ≤ n) (hz : η * n ≤ mz ∧ mz ≤ n)
    (hxy : γ ≤ dxy ∧ dxy ≤ 1) (hxz : γ ≤ dxz ∧ dxz ≤ 1) (hyz : γ ≤ dyz ∧ dyz ≤ 1)
    (hp : θ * n^2 ≤ p ∧ p ≤ n^2) :
    θ / n ≤ p / (mx * my * mz * dxy * dxz * dyz) ∧
      p / (mx * my * mz * dxy * dxz * dyz) ≤ (1 / (η^3 * γ^3)) / n := by
  have hx₀ := (mul_pos hη hn).trans_le hx.1
  have hy₀ := (mul_pos hη hn).trans_le hy.1
  have hz₀ := (mul_pos hη hn).trans_le hz.1
  have hxy₀ := hγ.trans_le hxy.1
  have hxz₀ := hγ.trans_le hxz.1
  have hyz₀ := hγ.trans_le hyz.1
  let d := mx * my * mz * dxy * dxz * dyz
  have hd : 0 < d := by dsimp [d]; positivity
  have hhi : d ≤ n^3 := by
    have h := mul_le_mul hx.2 hy.2 hy₀.le hn.le
    have h := mul_le_mul h hz.2 hz₀.le (by positivity : 0 ≤ n * n)
    have h := mul_le_mul h hxy.2 hxy₀.le (by positivity : 0 ≤ n * n * n)
    have h := mul_le_mul h hxz.2 hxz₀.le (by positivity : 0 ≤ n * n * n * 1)
    have h := mul_le_mul h hyz.2 hyz₀.le (by positivity : 0 ≤ n * n * n * 1 * 1)
    simpa [d, pow_succ, mul_assoc] using h
  have hlo : η^3 * γ^3 * n^3 ≤ d := by
    have h := mul_le_mul hx.1 hy.1 (by positivity : 0 ≤ η * n) hx₀.le
    have h := mul_le_mul h hz.1 (by positivity : 0 ≤ η * n) (by positivity : 0 ≤ mx * my)
    have h := mul_le_mul h hxy.1 hγ.le (by positivity : 0 ≤ mx * my * mz)
    have h := mul_le_mul h hxz.1 hγ.le (by positivity : 0 ≤ mx * my * mz * dxy)
    have h := mul_le_mul h hyz.1 hγ.le (by positivity : 0 ≤ mx * my * mz * dxy * dxz)
    convert h using 1 <;> ring
  change θ / n ≤ p / d ∧ p / d ≤ (1 / (η^3 * γ^3)) / n
  constructor
  · apply (le_div_iff₀ hd).2
    calc
      θ / n * d ≤ θ / n * n^3 :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = θ * n^2 := by field_simp
      _ ≤ p := hp.1
  · calc
      p / d ≤ n^2 / d := div_le_div_of_nonneg_right hp.2 hd.le
      _ ≤ n^2 / (η^3 * γ^3 * n^3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlo
      _ = (1 / (η^3 * γ^3)) / n := by field_simp

/-- The group parameters from the scale induction give the physical
starting-weight bounds with the group order in the denominator. -/
theorem reserve_group_starting_weight_bounds
    {n K Λ m θ p mx my mz dxy dxz dyz : ℝ}
    (hn : 0 < n) (hK : 0 < K) (hΛ : 0 < Λ) (hθ : 0 < θ)
    (hOrder : n ≤ (K * Λ) * m)
    (hx : m ≤ mx ∧ mx ≤ n) (hy : m ≤ my ∧ my ≤ n) (hz : m ≤ mz ∧ mz ≤ n)
    (hxy : θ / Λ^2 ≤ dxy ∧ dxy ≤ 1) (hxz : θ / Λ^2 ≤ dxz ∧ dxz ≤ 1)
    (hyz : θ / Λ^2 ≤ dyz ∧ dyz ≤ 1) (hp : θ * m^2 ≤ p ∧ p ≤ n^2) :
    (θ / (K * Λ)^2) / n ≤ p / (mx * my * mz * dxy * dxz * dyz) ∧
      p / (mx * my * mz * dxy * dxz * dyz) ≤
        (1 / ((1 / (K * Λ))^3 * (θ / Λ^2)^3)) / n := by
  have nx := reserve_scale_normalization hK hΛ hn hx.1 hx.2 hOrder hθ.le hp.1
  have ny := reserve_scale_normalization hK hΛ hn hy.1 hy.2 hOrder hθ.le hp.1
  have nz := reserve_scale_normalization hK hΛ hn hz.1 hz.2 hOrder hθ.le hp.1
  exact reserve_starting_weight_bounds hn (by positivity) (by positivity) (by positivity)
    ⟨nx.1,nx.2.1⟩ ⟨ny.1,ny.2.1⟩ ⟨nz.1,nz.2.1⟩ hxy hxz hyz ⟨nx.2.2,hp.2⟩

/-- Divide the common-neighbor error by the predicted count. -/
theorem reserve_relative_count_bound {γ ζ m d₁ d₂ actual : ℝ}
    (hγ : 0 < γ) (hζ : 0 ≤ ζ) (hm : 0 < m) (h₁ : γ ≤ d₁) (h₂ : γ ≤ d₂)
    (hCount : |actual - m * d₁ * d₂| ≤ ζ * m) :
    |actual / (m * d₁ * d₂) - 1| ≤ ζ / γ^2 := by
  have hd₁ := hγ.trans_le h₁
  have hd₂ := hγ.trans_le h₂
  have hd : 0 < m * d₁ * d₂ := by positivity
  have hmin : m * γ^2 ≤ m * d₁ * d₂ := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hm.le) h₂ hγ.le (by positivity)
  calc
    |actual / (m * d₁ * d₂) - 1| = |(actual - m * d₁ * d₂) / (m * d₁ * d₂)| := by
      congr 1
      rw [sub_div, div_self hd.ne']
    _ = |actual - m * d₁ * d₂| / (m * d₁ * d₂) := by rw [abs_div, abs_of_pos hd]
    _ ≤ (ζ * m) / (m * d₁ * d₂) := div_le_div_of_nonneg_right hCount hd.le
    _ ≤ (ζ * m) / (m * γ^2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hmin
    _ = ζ / γ^2 := by field_simp

/-- Convert all the typewise count estimates into an edge load error. -/
theorem reserve_scale_load_error {T : Type*} (types : Finset T)
    (share m d₁ d₂ actual : T → ℝ) {γ ζ : ℝ} (hγ : 0 < γ) (hζ : 0 ≤ ζ)
    (hTotal : ∑ t ∈ types, share t = 1) (hNonneg : ∀ t ∈ types, 0 ≤ share t)
    (hm : ∀ t ∈ types, 0 < m t)
    (hDensity : ∀ t ∈ types, γ ≤ d₁ t ∧ γ ≤ d₂ t)
    (hCount : ∀ t ∈ types, |actual t - m t * d₁ t * d₂ t| ≤ ζ * m t) :
    |(∑ t ∈ types, share t * (actual t / (m t * d₁ t * d₂ t))) - 1| ≤ ζ / γ^2 :=
  reserve_weighted_load_error types share (fun t => actual t / (m t * d₁ t * d₂ t))
    hTotal hNonneg (fun t ht => reserve_relative_count_bound hγ hζ (hm t ht)
      (hDensity t ht).1 (hDensity t ht).2 (hCount t ht))

/-- Group the actual completing faces at an edge by their third type.
The type counts determine the shares, and the observed fiber sizes
give the relative count errors. -/
theorem reserve_face_scale_load_error {S T : Type*} [DecidableEq T]
    (faces : Finset S) (types : Finset T) (typeOf : S → T)
    (w : S → ℝ) (p m d₁ d₂ : T → ℝ) {base γ ζ : ℝ}
    (hBase : 0 < base) (hγ : 0 < γ) (hζ : 0 ≤ ζ)
    (hTypes : ∀ s ∈ faces, typeOf s ∈ types)
    (hTotal : ∑ t ∈ types, p t = base) (hNonneg : ∀ t ∈ types, 0 ≤ p t)
    (hm : ∀ t ∈ types, 0 < m t) (hDensity : ∀ t ∈ types, γ ≤ d₁ t ∧ γ ≤ d₂ t)
    (hWeight : ∀ s ∈ faces, w s = (p (typeOf s) / base) /
      (m (typeOf s) * d₁ (typeOf s) * d₂ (typeOf s)))
    (hCount : ∀ t ∈ types,
      |((faces.filter (fun s => typeOf s = t)).card : ℝ) - m t * d₁ t * d₂ t| ≤ ζ * m t) :
    |(∑ s ∈ faces, w s) - 1| ≤ ζ / γ^2 := by
  have hShare : (∑ t ∈ types, p t / base) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, hTotal, mul_inv_cancel₀ hBase.ne']
  have hRewrite : (∑ s ∈ faces, w s) = ∑ t ∈ types, (p t / base) *
      (((faces.filter (fun s => typeOf s = t)).card : ℝ) / (m t * d₁ t * d₂ t)) := by
    rw [← sum_fiberwise_of_maps_to hTypes w]
    apply sum_congr rfl
    intro t _
    calc
      _ = ∑ _ ∈ faces.filter (fun s => typeOf s = t), (p t / base) / (m t * d₁ t * d₂ t) := by
        apply sum_congr rfl
        intro s hs
        obtain ⟨hFace,hType⟩ := mem_filter.mp hs
        rw [hWeight s hFace, hType]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  rw [hRewrite]
  exact reserve_scale_load_error types (fun t => p t / base) m d₁ d₂
    (fun t => (faces.filter (fun s => typeOf s = t)).card) hγ hζ hShare
    (fun t ht => div_nonneg (hNonneg t ht) hBase.le) hm hDensity hCount

/-- The scale error tolerance ensures that the lifted correction fits
inside half of the lower starting weight. -/
theorem reserve_scale_correction_slack {A B γ θ ζ n : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hγ : 0 < γ) (hθ : 0 < θ) (hn : 0 < n)
    (hζ : ζ ≤ θ * γ^2 / (2 * (A + 1) * B)) :
    (A * (ζ / γ^2) / n) * B ≤ (θ / 2) / n := by
  have hA₁ : 0 < A + 1 := by linarith
  let tol := θ * γ^2 / (2 * (A + 1) * B)
  have ht : 0 < tol := by dsimp [tol]; positivity
  calc
    (A * (ζ / γ^2) / n) * B ≤ (A * (tol / γ^2) / n) * B := by gcongr
    _ ≤ ((A + 1) * (tol / γ^2) / n) * B := by gcongr; linarith
    _ = (θ / 2) / n := by
      dsimp [tol]
      field_simp

#print axioms reserve_scale_normalization
#print axioms reserve_scale_pair_density
#print axioms reserve_starting_weight_bounds
#print axioms reserve_group_starting_weight_bounds
#print axioms reserve_scale_load_error
#print axioms reserve_face_scale_load_error
#print axioms reserve_scale_correction_slack

end DLP.PaperC
