module
public import RefinedAbsorption.MathlibImports

/-!
# Asymptotic estimates for the proofs of Theorems 4.5 and 2.22

* `eventually_budget_le`: `n^{1-1/r} log n ≤ n / log^{ga} n` for large `n`;
* `eventually_loss_le`: if `log n ≤ Δ ≤ n / log^{ga} n` (with `g ≥ 2`, `a ≥ 1`), then
  `2^r Δ log^a Δ · n^{q-r-1} ≤ α binom(n, q-r)` for large `n`;
* `eventually_choose_sub_ge`: `binom(n - r, k) ≥ (1 - β) binom(n, k)` for large `n`.
-/

@[expose] public section

namespace RefinedAbsorption.HighGirth

open Filter

theorem eventually_budget_le (r g a : ℕ) (hr : 1 ≤ r) : ∃ N : ℕ, ∀ n ≥ N,
    (n:ℝ)^(1 - 1/(r:ℝ)) * Real.log n ≤ n / Real.log n ^ (g*a) := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : (0:ℝ) < 1 / (r:ℝ) := div_pos one_pos (by linarith)
  have h1 := (isLittleO_log_rpow_rpow_atTop ((g * a + 1 : ℕ) : ℝ) hs).bound one_pos
  have h2 : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h := (h1.and (h2.and (eventually_gt_atTop (0:ℝ)))).natCast_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hN n hn
  set L := Real.log n
  have hL0 : 0 < L := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    Real.rpow_natCast] at e1
  rw [le_div_iff₀ (by positivity)]
  calc (n:ℝ)^(1 - 1/(r:ℝ)) * L * L ^ (g*a) = (n:ℝ)^(1 - 1/(r:ℝ)) * L ^ (g * a + 1) := by ring
    _ ≤ (n:ℝ)^(1 - 1/(r:ℝ)) * (n:ℝ)^(1/(r:ℝ)) := by gcongr
    _ = n := by rw [← Real.rpow_add e3]; simp

theorem eventually_loss_le (q r g a : ℕ) (hrq : r < q) (hg : 2 ≤ g) (ha : 1 ≤ a) {α : ℝ}
    (hα : 0 < α) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Δ : ℝ, Real.log n ≤ Δ → Δ ≤ n / Real.log n ^ (g * a) →
      2 ^ r * (Δ * Real.log Δ ^ a) * (n : ℝ) ^ (q - r - 1) ≤ α * (n.choose (q - r) : ℝ) := by
  set k := q - r with hk
  have hk1 : 1 ≤ k := by omega
  set c : ℝ := 2 ^ r * 2 ^ k * (k.factorial : ℝ) / α with hc
  have h2 : ∀ᶠ x : ℝ in atTop, max 1 c ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h := (h2.and (eventually_ge_atTop ((2 * k : ℕ) : ℝ))).natCast_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨N, fun n hn Δ hΔ1 hΔ2 => ?_⟩
  obtain ⟨e1, e2⟩ := hN n hn
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) e1
  have hLc : c ≤ L := le_trans (le_max_right _ _) e1
  have hn2k : (2 * k : ℝ) ≤ n := by exact_mod_cast e2
  have hn0 : (0:ℝ) < n := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have hΔ0 : 1 ≤ Δ := hL1.trans hΔ1
  have hLga : 1 ≤ L ^ (g * a) := one_le_pow₀ hL1
  have hΔn : Δ ≤ n := hΔ2.trans (div_le_self hn0.le hLga)
  have hlogΔ0 : 0 ≤ Real.log Δ := Real.log_nonneg hΔ0
  have hlogΔ : Real.log Δ ≤ L := Real.log_le_log (by linarith) hΔn
  have hpow : L ^ a * L ≤ L ^ (g * a) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hL1 (by nlinarith)
  have hkey : Δ * Real.log Δ ^ a ≤ n / L := by
    calc Δ * Real.log Δ ^ a ≤ (n / L ^ (g * a)) * L ^ a := by
          gcongr
      _ ≤ n / L := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos (by linarith : (0:ℝ) < L) a]
  have hch : ((n + 1 - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (n.choose k : ℝ) :=
    Nat.pow_le_choose k n
  have hsub : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
    have hkn : k ≤ n + 1 := by
      have : (2 * k : ℝ) ≤ n := hn2k
      have : 2 * k ≤ n := by exact_mod_cast this
      omega
    rw [Nat.cast_sub hkn]; push_cast; linarith
  have hch' : ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ (n.choose k : ℝ) :=
    le_trans (by gcongr) hch
  have hfac : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hnk : (n : ℝ) ^ (k - 1) * n = (n : ℝ) ^ k := by
    rw [← pow_succ]; congr 1; omega
  calc 2 ^ r * (Δ * Real.log Δ ^ a) * (n : ℝ) ^ (k - 1)
      ≤ 2 ^ r * (n / L) * (n : ℝ) ^ (k - 1) := by gcongr
    _ = 2 ^ r * (n : ℝ) ^ k / L := by rw [← hnk]; ring
    _ ≤ α * (((n : ℝ) / 2) ^ k / (k.factorial : ℝ)) := by
        rw [div_pow, div_le_iff₀ (by linarith)]
        have hcL : 2 ^ r * 2 ^ k * (k.factorial : ℝ) ≤ α * L := by
          rw [hc, div_le_iff₀ hα] at hLc; linarith
        have : (0:ℝ) < (n:ℝ) ^ k := by positivity
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hcL this.le]
    _ ≤ α * (n.choose k : ℝ) := by gcongr

/-- `binom(n - r, k) ≥ (1 - β) binom(n, k)` for large `n`. -/
theorem eventually_choose_sub_ge (r k : ℕ) {β : ℝ} (hβ : 0 < β) : ∃ N : ℕ, ∀ n ≥ N,
    (1 - β) * (n.choose k : ℝ) ≤ ((n - r).choose k : ℝ) := by
  refine ⟨r + k + 1 + ⌈(k * (r + k) : ℝ) / β⌉₊, fun n hn => ?_⟩
  rcases le_or_gt (1 - β) 0 with hb | hb
  · nlinarith [show (0:ℝ) ≤ (n.choose k : ℝ) by positivity,
      show (0:ℝ) ≤ ((n - r).choose k : ℝ) by positivity]
  have hfac : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (((n - r) + 1 - k : ℕ) : ℝ) ^ k / k.factorial ≤ ((n - r).choose k : ℝ) :=
    Nat.pow_le_choose k (n - r)
  have hnrk : r + k ≤ n := by omega
  have hcast : (n : ℝ) - r - k ≤ (((n - r) + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hceil : (k * (r + k) : ℝ) / β ≤ n := by
    have := Nat.le_ceil ((k * (r + k) : ℝ) / β)
    have h' : (⌈(k * (r + k) : ℝ) / β⌉₊ : ℝ) ≤ n := by
      exact_mod_cast (by omega : ⌈(k * (r + k) : ℝ) / β⌉₊ ≤ n)
    linarith
  set x : ℝ := (r + k) / n with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hn0]; exact_mod_cast hnrk
  have hkx : k * x ≤ β := by
    rw [hx, mul_div_assoc', div_le_iff₀ hn0]
    rw [div_le_iff₀ hβ] at hceil; linarith
  have hbern : 1 - k * x ≤ (1 - x) ^ k := by
    have := one_add_mul_le_pow (a := -x) (by linarith) k
    simpa [sub_eq_add_neg, mul_neg] using this
  have hnx : (n : ℝ) - r - k = n * (1 - x) := by
    rw [hx]; field_simp; ring
  have hpos : 0 ≤ (n : ℝ) - r - k := by rw [hnx]; exact mul_nonneg hn0.le (by linarith)
  calc (1 - β) * (n.choose k : ℝ) ≤ (1 - β) * ((n : ℝ) ^ k / k.factorial) := by gcongr
    _ ≤ (1 - k * x) * ((n : ℝ) ^ k / k.factorial) := by gcongr
    _ ≤ (1 - x) ^ k * ((n : ℝ) ^ k / k.factorial) := by gcongr
    _ = ((n : ℝ) - r - k) ^ k / k.factorial := by rw [hnx, mul_pow]; ring
    _ ≤ (((n - r) + 1 - k : ℕ) : ℝ) ^ k / k.factorial := by gcongr
    _ ≤ ((n - r).choose k : ℝ) := h2

end RefinedAbsorption.HighGirth
