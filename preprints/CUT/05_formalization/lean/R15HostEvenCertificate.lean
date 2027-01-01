module

public import R15EvenCertificate
public import R15EvenPhysical

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- Every even supported vector of mass divisible by three has an
ordinary signed certificate with cost at most fifteen times its edge norm. -/
theorem fixed_supported_even_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 0 < (1-4*d₁)*C.order) (e₀ : ↥C.graph.edgeFinset) :
    ∃ Q : (Sym2 V → ℤ) → (Finset V → ℤ),
      (∀ f, (∀ j, j ∉ C.graph.edgeFinset → f j = 0) → (∀ j, (2 : ℤ) ∣ f j) →
        (3 : ℤ) ∣ (∑ j, f j) → Q f ∈ ordinaryCoefficientSubmodule C.graph ∧
        coefficientL1 (Q f) ≤ 15*coefficientL1 f ∧ signedTriangleIncidence (Q f) = f) ∧
      (∀ f g, (∀ j, j ∉ C.graph.edgeFinset → f j = 0) → (∀ j, (2 : ℤ) ∣ f j) →
        (3 : ℤ) ∣ (∑ j, f j) → (∀ j, j ∉ C.graph.edgeFinset → g j = 0) →
        (∀ j, (2 : ℤ) ∣ g j) → (3 : ℤ) ∣ (∑ j, g j) → Q (f+g) = Q f+Q g) := by
  obtain ⟨ends,hadj,hexp⟩ := fixed_supported_even_expansion C
  obtain ⟨Q,hQ,hadd⟩ := fixed_even_lattice_certificate C hdegree hspace ends hadj e₀
  let half (f : Sym2 V → ℤ) (e : ↥C.graph.edgeFinset) := f e.val / 2
  refine ⟨Q ∘ half,?_,?_⟩
  · intro f hsupp heven hmass
    obtain ⟨hmass',hvec,hnorm⟩ := hexp f hsupp heven hmass
    obtain ⟨hq,hcost,hinc⟩ := hQ (half f) hmass'
    refine ⟨hq,?_,hinc.trans hvec⟩
    change coefficientL1 f = 2*coefficientL1 (half f) at hnorm
    change coefficientL1 (Q (half f)) ≤ 15*coefficientL1 f
    linarith only [hcost,hnorm]
  · intro f g hfs hfe hfm hgs hge hgm
    have hhalf : half (f+g) = half f+half g := by
      funext e
      change (f e.val+g e.val)/2 = f e.val/2+g e.val/2
      have hf := hfe e.val
      have hg := hge e.val
      omega
    change Q (half (f+g)) = Q (half f)+Q (half g)
    rw [hhalf]
    exact hadd _ _ (hexp f hfs hfe hfm).1 (hexp g hgs hge hgm).1

theorem supported_even_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 0 < (1-4*d₁)*C.order)
    (e₀ : ↥C.graph.edgeFinset) (f : Sym2 V → ℤ)
    (hsupp : ∀ j, j ∉ C.graph.edgeFinset → f j = 0)
    (heven : ∀ j, (2 : ℤ) ∣ f j) (hmass : (3 : ℤ) ∣ ∑ j, f j) :
    ∃ q ∈ ordinaryCoefficientSubmodule C.graph,
      coefficientL1 q ≤ 15*coefficientL1 f ∧ signedTriangleIncidence q = f := by
  obtain ⟨Q,hQ,_⟩ := fixed_supported_even_certificate C hdegree hspace e₀
  exact ⟨Q f,hQ f hsupp heven hmass⟩

end
end DLP.Round15

#print axioms DLP.Round15.supported_even_certificate
#print axioms DLP.Round15.fixed_supported_even_certificate
