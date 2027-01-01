module

public import R14ProfileReserveSupply
public import R14PowerOrdinaryPlacementBudgets
public import R16PowerReserveSelection

@[expose] public section

namespace DLP.Round14
open Finset Filter SimpleGraph TypedTriangle Round11 Round16

noncomputable section
open Classical

/-- R14 §7 at the power-scale density used by Paper B. The switch is
fixed before sampling the reserve, and the reserve plus its absorber
have sublinear degree. -/
theorem power_physical_reserve_supply (ζ : ℝ) (hζ : 0 < ζ) (hζ₁ : ζ < 1/4) :
    ∃ U : ℝ, 0 < U ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n))
      {d₁ d₂ : ℝ}, N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → 637*d₁+500*d₂ ≤ 137 →
      ∃ (X A : Finset (Sym2 (Fin n))),
        X ⊆ edges (TypedEncoding.host C) ∧ A ⊆ edges (TypedEncoding.host C) ∧ Disjoint X A ∧
        (∀ v, (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ U*C.order^(1-ζ)) ∧
        (∀ u v, C.graph.Adj u v → C.order^(1-2*ζ)/4 ≤
          ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card) ∧
        ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
          ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F := by
  obtain ⟨M,hM,ε,hε,L,Nl,hL,hBridge⟩ := physical_reserve_at_routing_scale
  obtain ⟨U₀,hU₀,Nb,hBudgets⟩ :=
    eventually_power_ordinary_placement_budgets M (103854^2) ε ζ hM hε hζ (by linarith)
  obtain ⟨Nr,hSample⟩ := eventually_power_host_reserve ζ hζ hζ₁ (103854^2)
  let U := (L : ℝ)*U₀
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hU : 0 < U := mul_pos hL' hU₀
  have hFit := RefinedAbsorption.eventually_rpow_le_mul_rpow (show 1-ζ < (1 : ℝ) by linarith)
    (show 0 < 1/U by positivity)
  obtain ⟨Nf,hFit⟩ := eventually_atTop.mp hFit.natCast_atTop
  refine ⟨U,hU,max (max Nl (54*10^9)) (max (max Nb Nr) Nf),?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hreg
  have hnL : Nl ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnO : 54*10^9 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnB : Nb ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hnR : Nr ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hnF : Nf ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hOrd : C.order = (n : ℝ) := by simp [Complex.order]
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hinst ▸ hd
  obtain ⟨P,hP,hInstall⟩ := hBridge n C hnL hnO hd h₁ h₂ hreg
  obtain ⟨X,hX,hXD,hCand⟩ := hSample C hnR hd' h₂ hreg P hP
  rw [← hinst] at hX hXD hCand
  have hXC : X ⊆ edges (TypedEncoding.host C) := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,mem_edgeFinset.mp (mem_sdiff.mp (hX he)).1⟩
  obtain ⟨ha₀,hεn,hfit,hbud,hsmall,ha⟩ := hBudgets n hnB
  let a := ⌈2*(n : ℝ)^(1-ζ)⌉₊+103854^2+
    30000*(M+1)*(⌈2*(n : ℝ)^(1-ζ)⌉₊+103854^2+M*⌈2*(n : ℝ)^(1-ζ)⌉₊+1)
  have hLa : L*a ≤ n := by
    have h := hFit n hnF
    rw [Real.rpow_one] at h
    have hh : U*(n : ℝ)^(1-ζ) ≤ n := by
      have hg := mul_le_mul_of_nonneg_left h hU.le
      convert hg using 1
      field_simp [hU.ne']
    have hb : (L : ℝ)*a ≤ U*(n : ℝ)^(1-ζ) := by
      change (a : ℝ) ≤ U₀*(n : ℝ)^(1-ζ) at ha
      exact (mul_le_mul_of_nonneg_left ha hL'.le).trans_eq (by dsimp [U]; ring)
    exact_mod_cast hb.trans hh
  obtain ⟨A,hAX,hA,hDegree,hModes⟩ := hInstall X hX (2*(n : ℝ)^(1-ζ))
    (fun v => by simpa only [hOrd] using hXD v) ha₀ hεn hfit hbud hsmall hLa
  refine ⟨X,A,hXC,hA,hAX.symm,?_,hCand,hModes⟩
  intro v
  rw [hOrd]
  have hh : (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ (L : ℝ)*a := by exact_mod_cast hDegree v
  exact hh.trans ((mul_le_mul_of_nonneg_left ha hL'.le).trans_eq (by dsimp [U]; ring))

end
end DLP.Round14

#print axioms DLP.Round14.power_physical_reserve_supply
