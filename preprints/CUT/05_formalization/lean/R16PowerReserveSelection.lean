module

public import R16ReserveSelection
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace DLP.Round16
open Finset Filter SimpleGraph Round11
open scoped Topology

noncomputable section
open Classical

/-- A stretched exponential with positive exponent beats every
fixed polynomial prefactor on the actual order parameter. -/
theorem eventually_polynomial_exp_rpow_lt {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (k : ℕ) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, B*x^k*Real.exp (-(c*x^a)) < ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ)/a) c hc).comp
    (tendsto_rpow_atTop ha)
  have hb := (tendsto_const_nhds (x := B)).mul h
  rw [mul_zero] at hb
  filter_upwards [hb.eventually_lt_const hε,eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  have hcancel : a*((k : ℝ)/a) = (k : ℝ) := by
    rw [mul_comm,div_mul_cancel₀ _ ha.ne']
  have hp : (x^a)^((k : ℝ)/a) = x^k := by
    rw [← Real.rpow_mul hx₀,hcancel,Real.rpow_natCast]
  change B*((x^a)^((k : ℝ)/a) * Real.exp (-c*x^a)) < ε at hx
  simpa only [hp,mul_assoc,neg_mul] using hx

/-- Select the power-scale reserve of R14 before exposing any greedy
history. The fixed switch only deletes a bounded number of candidates. -/
theorem eventually_power_host_reserve (ζ : ℝ) (hζ : 0 < ζ) (hζ₁ : ζ < 1/4) (d : ℕ) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
      N ≤ Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₂ → 637*d₁+500*d₂ ≤ 137 →
      ∀ (P : SimpleGraph V) [DecidableRel P.Adj], (∀ v, (P.neighborFinset v).card ≤ d) →
      ∃ X ⊆ C.graph.edgeFinset \ P.edgeFinset,
        (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ 2*C.order^(1-ζ)) ∧
        ∀ u v, C.graph.Adj u v → C.order^(1-2*ζ)/4 ≤
          ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card := by
  have htail := eventually_polynomial_exp_rpow_lt (a := 1-4*ζ) (c := 1/2048) (ε := 1)
    (by linarith) (by norm_num) (by norm_num) 2 4
  have htail' := htail.natCast_atTop
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp htail'
  refine ⟨max N₀ (max 1 (40*d)),?_⟩
  intro V _ C d₁ d₂ hN hd h₂ hreg P _ hP
  have hn : (1 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_left 1 (40*d)).trans ((le_max_right _ _).trans hN)
  have hnd : (40 : ℝ)*d ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_right 1 (40*d)).trans ((le_max_right _ _).trans hN)
  have hn₀ : 0 < C.order := by linarith
  let p := C.order^(-ζ)
  let θ := p^2/16
  have hp : 0 < p := Real.rpow_pos_of_pos hn₀ _
  have hp₁ : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθp : θ ≤ p := by
    dsimp [θ]
    nlinarith [mul_le_mul_of_nonneg_left hp₁ hp.le]
  have hprod : p*C.order = C.order^(1-ζ) := by
    rw [show 1-ζ = -ζ+1 by ring,Real.rpow_add hn₀,Real.rpow_one]
  have hprodK (k : ℕ) : p^k*C.order = C.order^((-ζ)*(k : ℝ)+1) := calc
    _ = C.order^((-ζ)*(k : ℝ))*C.order := by
      dsimp [p]
      rw [Real.rpow_mul hn₀.le,Real.rpow_natCast]
    _ = C.order^((-ζ)*(k : ℝ))*C.order^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_add hn₀ _ _).symm
  have hprod₂ : p^2*C.order = C.order^(1-2*ζ) := by
    rw [hprodK]
    congr 1
    norm_num <;> ring
  have hpow : θ^2*C.order/8 = (1/2048)*C.order^(1-4*ζ) := calc
    _ = (1/2048)*(p^4*C.order) := by dsimp [θ]; ring
    _ = _ := by
      rw [hprodK]
      congr 1
      norm_num <;> ring
  have hbudget : 2*(C.order+C.order^2)*Real.exp (-(θ^2*C.order/8)) < 1 := by
    rw [hpow]
    have hb : 4*C.order^2*Real.exp (-((1/2048)*C.order^(1-4*ζ))) < 1 :=
      hN₀ _ ((le_max_left _ _).trans hN)
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans_lt hb
    nlinarith [mul_le_mul_of_nonneg_left hn hn₀.le]
  obtain ⟨X,hX,hDeg,hCand⟩ := select_host_reserve C hd h₂ hreg P d hP p θ hp.le hp₁ hθ (hθp.trans hp₁) hbudget
  refine ⟨X,hX,?_,?_⟩
  · intro v
    calc
      _ ≤ (p+θ)*C.order := hDeg v
      _ ≤ (p+p)*C.order := mul_le_mul_of_nonneg_right (add_le_add_right hθp _) hn₀.le
      _ = _ := by rw [← hprod]; ring
  · intro u v huv
    have hy := hCand u v huv
    have hbase := mul_le_mul_of_nonneg_left
      (show C.order/2 ≤ (11/20 : ℝ)*C.order-2*d by linarith) (sq_nonneg p)
    rw [← hprod₂]
    dsimp [θ] at hy
    linarith only [hy,hbase,show 0 ≤ p^2*C.order by positivity]

end
end DLP.Round16

#print axioms DLP.Round16.eventually_polynomial_exp_rpow_lt
#print axioms DLP.Round16.eventually_power_host_reserve
