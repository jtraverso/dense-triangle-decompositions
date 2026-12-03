module

public import R16ReserveSelection
public import PublishedLeeLinearBudgets

@[expose] public section

namespace DLP.Round16
open Finset SimpleGraph Round11 DLP.Published.Lee

noncomputable section
open Classical

/-- A fixed-density reserve and the integer budgets for deterministic
cover-down, uniform over the DLP host and over a protected graph of
bounded degree. -/
theorem eventually_fixed_reserve (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (w₀ : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
      ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
        N ≤ Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₂ → 637*d₁+500*d₂ ≤ 137 →
        ∀ (P : SimpleGraph V) [DecidableRel P.Adj], (∀ v, (P.neighborFinset v).card ≤ w₀) →
          ∃ (X : Finset (Sym2 V)) (D K : ℕ),
            X ⊆ C.graph.edgeFinset \ P.edgeFinset ∧
            (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ 2*p*C.order) ∧
            16 ≤ K ∧ K ≤ Fintype.card V ∧ η*C.order ≤ D ∧ 64*Fintype.card V*D ≤ K^2 ∧
            ∀ u v, C.graph.Adj u v → K ≤ ((C.link u v).filter (fun a => reserveSides u v a ⊆ X)).card := by
  let η := p^4/2^18
  let θ := p^2/16
  have hη : 0 < η := by dsimp [η]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hsq : p^2 ≤ p := by nlinarith only [mul_le_mul_of_nonneg_left hp1 hp.le]
  have hθp : θ ≤ p := by dsimp [θ]; linarith
  obtain ⟨N₀,hN₀⟩ := eventually_linear_exp_budget (c := θ^2/8) (A := 8) (by positivity) (by norm_num)
  obtain ⟨N₁,hN₁⟩ := exists_nat_ge (max (128/p^2) (max (1/η) (40*w₀)))
  refine ⟨η,hη,max N₀ N₁,?_⟩
  intro V _ C d₁ d₂ hN hd h₂ hreg P _ hP
  let n := Fintype.card V
  have hbig : max (128/p^2) (max (1/η) (40*w₀)) ≤ C.order := by
    exact hN₁.trans (by unfold Complex.order; exact_mod_cast (le_max_right N₀ N₁).trans hN)
  have h₁ : 128 ≤ p^2*C.order := by
    have h := (div_le_iff₀ (sq_pos_of_pos hp)).mp ((le_max_left _ _).trans hbig)
    linarith
  have h₂' : 1 ≤ η*C.order := by
    have h := (div_le_iff₀ hη).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hbig))
    linarith
  have hP' : 40*(w₀ : ℝ) ≤ C.order := (le_max_right _ _).trans ((le_max_right _ _).trans hbig)
  have hb : 2*(C.order+C.order^2)*Real.exp (-(θ^2*C.order/8)) < 1 := by
    have hh := hN₀ n ((le_max_left N₀ N₁).trans hN)
    change 8*(C.order+1)^2*Real.exp (-(θ^2/8*C.order)) < 1 at hh
    have hcoef : 2*(C.order+C.order^2) ≤ 8*(C.order+1)^2 := by
      nlinarith [C.order_nonneg,sq_nonneg C.order]
    rw [show θ^2/8*C.order = θ^2*C.order/8 by ring] at hh
    exact (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le).trans_lt hh
  obtain ⟨X,hX,hdeg,hcand⟩ := select_host_reserve C hd h₂ hreg P w₀ hP p θ hp.le hp1 hθ (hθp.trans hp1) hb
  let K := ⌊p^2*C.order/4⌋₊
  let D := ⌈η*C.order⌉₊
  have hKlo : p^2*C.order/8 ≤ (K : ℝ) := by
    have h := Nat.lt_floor_add_one (p^2*C.order/4)
    change p^2*C.order/4 < (K : ℝ)+1 at h
    linarith
  have hKhi : (K : ℝ) ≤ p^2*C.order/4 := Nat.floor_le (by positivity)
  have hDlo : η*C.order ≤ (D : ℝ) := Nat.le_ceil _
  have hDhi : (D : ℝ) ≤ 2*η*C.order := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ η*C.order by positivity)
    change (D : ℝ) < η*C.order+1 at h
    linarith
  have hKn : (K : ℝ) ≤ C.order := by
    have h := mul_le_mul_of_nonneg_right (hsq.trans hp1) C.order_nonneg
    linarith
  have hK16 : (16 : ℝ) ≤ K := by linarith
  have hKD : 64*C.order*(D : ℝ) ≤ (K : ℝ)^2 := by
    have hA := mul_le_mul_of_nonneg_left hDhi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) C.order_nonneg)
    have hB := pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg p) C.order_nonneg) (by norm_num)) hKlo 2
    calc
      _ ≤ p^4*C.order^2/64 := by dsimp [η] at hA; linarith only [hA,show 0 ≤ p^4*C.order^2 by positivity]
      _ = (p^2*C.order/8)^2 := by ring
      _ ≤ _ := hB
  refine ⟨X,D,K,hX,?_,by exact_mod_cast hK16,by unfold Complex.order at hKn; exact_mod_cast hKn,
    hDlo,by unfold Complex.order at hKD; exact_mod_cast hKD,?_⟩
  · intro v
    exact (hdeg v).trans (mul_le_mul_of_nonneg_right (by linarith) C.order_nonneg)
  · intro u v huv
    have h := hcand u v huv
    have hh := mul_le_mul_of_nonneg_left (show C.order/2 ≤ (11/20 : ℝ)*C.order-2*w₀ by linarith)
      (sq_nonneg p)
    have hn : (K : ℝ) ≤ ((C.link u v).filter (fun a => reserveSides u v a ⊆ X)).card := by
      dsimp [θ] at h
      linarith only [hKhi,h,hh,mul_nonneg (sq_nonneg p) C.order_nonneg]
    exact_mod_cast hn

end
end DLP.Round16

#print axioms DLP.Round16.eventually_fixed_reserve
