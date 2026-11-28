module

public import R16EventualReserve
public import R16FixedToleranceEndpoint
public import R14LatticeIndex

@[expose] public section

namespace DLP.Round16
open Finset SimpleGraph Round11 Round14 TypedTriangle

noncomputable section
open Classical

/-- The quantitative R14 input used in R16. Choose the protected
switch graph first, then complete every compatible residue of every
sufficiently sparse reserve that avoids the switch. -/
def UniformPhysicalReserveSupply (τ : ℝ) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∃ w₀ N : ℕ,
    ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ}, N ≤ n →
      C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → 637*d₁+500*d₂ ≤ 137 →
      ∃ P : SimpleGraph (Fin n),
        (∀ v, (P.neighborFinset v).card ≤ w₀) ∧
        ∀ X ⊆ C.graph.edgeFinset \ P.edgeFinset,
          (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ 2*p*C.order) →
          ∃ A : Finset (Sym2 (Fin n)), Disjoint A X ∧ A ⊆ edges (TypedEncoding.host C) ∧
            (∀ v, (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ τ*C.order) ∧
            ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
              ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F

/-- Feed the uniform physical reserve into the fixed-tolerance R16
completion, together with the already audited lattice classification. -/
theorem integral_endpoint_of_uniform_supply (σ : ℝ) (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hsupply : UniformPhysicalReserveSupply (σ * OptimizedAnalytic.alpha / 2)) :
    ∃ N : ℕ, 54*10^9 ≤ N ∧ ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ}, N ≤ n →
      C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      (Finite (LatticeQuotient C) ∧ Nat.card (LatticeQuotient C) ≤ 2) ∧
      ((∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) F) ↔
        IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C))) := by
  obtain ⟨p,hp,hp₁,w₀,Ns,hSupply⟩ := hsupply
  obtain ⟨η,hη,Nr,hReserve⟩ := eventually_fixed_reserve p hp hp₁ w₀
  obtain ⟨Ne,hEnd⟩ := fixed_tolerance_integral_endpoint σ η hσ hσ₁ hη
  refine ⟨max (max Ns Nr) (max Ne (54*10^9)),(le_max_right _ _).trans (le_max_right _ _),?_⟩
  intro n C d₁ d₂ hn hd hd₁ hd₂ hreg
  have hnS : Ns ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnR : Nr ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnE : Ne ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnL : 54*10^9 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hOrd : (54*10^9 : ℝ) ≤ C.order := by
    unfold Complex.order
    simpa only [Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (show ((54*10^9 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast hnL)
  have hc : 637*d₁+500*d₂ ≤ 137 := by
    norm_num [OptimizedAnalytic.alpha,OptimizedAnalytic.beta] at hreg
    linarith
  have hNr : Nr ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hnR
  have hNe : Ne ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hnE
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hinst ▸ hd
  obtain ⟨P,hP,hModes⟩ := hSupply n C hnS hd hd₁ hd₂ hc
  obtain ⟨X,D,K,hX,hDeg,hK,hKn,hηD,hKD,hCand⟩ := hReserve C hNr hd' hd₂ hc P hP
  have hXc := hX
  rw [← hinst] at hXc
  rw [hinst] at hModes
  obtain ⟨A,hAX,hA,hDegree,hModes⟩ := hModes X hX hDeg
  have hX' : X ⊆ edges (TypedEncoding.host C) := by
    intro e he
    have hGraph : e ∈ C.graph.edgeSet := mem_edgeFinset.mp (mem_sdiff.mp (hXc he)).1
    exact mem_filter.mpr ⟨mem_univ _,hGraph⟩
  exact ⟨lattice_index_le_two C hd' hd₁ hd₂ hc hOrd,
    hEnd C hNe hd' hd₁ hd₂ hreg X A D K hX' hA hAX.symm hDegree hK hKn hηD hKD hCand hModes⟩

end
end DLP.Round16

#print axioms DLP.Round16.integral_endpoint_of_uniform_supply
