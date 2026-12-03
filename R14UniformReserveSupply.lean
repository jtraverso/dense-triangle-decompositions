module

public import R14ProfileReserveSupply
public import R14OrdinaryPlacementBudgets
public import R16UniformSupplyEndpoint

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round11 Round16

noncomputable section
open Classical

/-- The fixed-density instance of the R14 reserve used by Paper A. -/
theorem uniform_physical_reserve_supply (τ : ℝ) (hτ : 0 < τ) : UniformPhysicalReserveSupply τ := by
  obtain ⟨M,hM,ε,hε,L,Nl,hL,hBridge⟩ := physical_reserve_at_routing_scale
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  let w₀ : ℕ := 103854^2
  let q := min (1/(L : ℝ)) (τ/(L : ℝ))
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  obtain ⟨p,hp,hp₁,Nr,hBudgets⟩ := eventually_ordinary_placement_budgets M w₀ ε q hM hε hq
  refine ⟨p,hp,hp₁,w₀,max (max Nl Nr) (54*10^9),?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hreg
  have hnL : Nl ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnR : Nr ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnO : 54*10^9 ≤ n := (le_max_right _ _).trans hn
  have hOrdEq : C.order = (n : ℝ) := by simp [Complex.order]
  obtain ⟨P,hP,hInstall⟩ := hBridge n C hnL hnO hd h₁ h₂ hreg
  refine ⟨P,hP,?_⟩
  intro X hX hXdeg
  let D := ⌈2*p*(n : ℝ)⌉₊
  let R := M*D
  let d := D+w₀
  let a := d+30000*(M+1)*(d+R+1)
  obtain ⟨ha₀,hεn,hFit,hB,hSmall,ha⟩ := hBudgets n hnR
  have hlq : (L : ℝ)*q ≤ 1 := by
    have hh := (le_div_iff₀ hL').mp (min_le_left _ _ : q ≤ 1/(L : ℝ))
    simpa only [mul_comm] using hh
  have hlτ : (L : ℝ)*q ≤ τ := by
    have hh := (le_div_iff₀ hL').mp (min_le_right _ _ : q ≤ τ/(L : ℝ))
    simpa only [mul_comm] using hh
  have hBound (b : ℝ) (hb : (L : ℝ)*q ≤ b) : (L : ℝ)*a ≤ b*n := by
    calc
      _ ≤ (L : ℝ)*(q*n) := mul_le_mul_of_nonneg_left ha hL'.le
      _ = ((L : ℝ)*q)*n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  have hLa : L*a ≤ n := by
    have h := hBound 1 hlq
    rw [one_mul] at h
    exact_mod_cast h
  obtain ⟨A,hAX,hA,hDegree,hModes⟩ := hInstall X hX (2*p*n)
    (fun v => by simpa only [hOrdEq] using hXdeg v) ha₀ hεn hFit hB hSmall hLa
  refine ⟨A,hAX,hA,?_,hModes⟩
  intro v
  rw [hOrdEq]
  exact (show (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ (L : ℝ)*a by exact_mod_cast hDegree v).trans (hBound τ hlτ)

end
end DLP.Round14

#print axioms DLP.Round14.uniform_physical_reserve_supply
