module

public import R10GreedyPhysicalCompletion

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle Round8 Round11 Pseudorandom ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact permitted decompositions of a complex, in the vertex-face representation. -/
def exactDesigns (C : Complex V) : Finset (Finset (Finset V)) :=
  univ.filter (IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)))

/-- Encoding every face by its three edges preserves the number of
designs. This is the representation used in the prefix count. -/
theorem exactDesigns_card_edge_images (C : Complex V) :
    ((exactDesigns C).image (fun P => P.image triEdges)).card = (exactDesigns C).card := by
  apply card_image_of_injOn
  intro P hP Q hQ hEq
  have hPD := (mem_filter.mp hP).2
  have hQD := (mem_filter.mp hQ).2
  have hsub {S T : Finset (Finset V)}
      (hS : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) S)
      (hT : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) T)
      (he : S.image triEdges = T.image triEdges) : S ⊆ T := by
    intro U hU
    have hmem : triEdges U ∈ T.image triEdges := he ▸ mem_image_of_mem _ hU
    obtain ⟨W,hW,hw⟩ := mem_image.mp hmem
    have heq : W = U := by
      ext v
      rw [mem_of_mem_triEdges_card (hT.1 W hW).1,
        mem_of_mem_triEdges_card (hS.1 U hU).1,hw]
    exact heq ▸ hW
  exact subset_antisymm (hsub hPD hQD hEq) (hsub hQD hPD hEq.symm)

set_option maxHeartbeats 1800000 in
/-- Finite lower bound for the original host from the exact Gibbs
optimizer of the surviving host. Compatibility with the original
lattice supplies the completions and their literal readback. -/
theorem physical_gibbs_design_log_lower [Nonempty V] {n t m : ℕ} (C J : Complex V)
    (X A : Finset (Sym2 V)) (hfaces : J.faces ⊆ C.faces)
    (hJ : J.graph.edgeFinset = edges (TypedEncoding.host C) \ (X ∪ A))
    (hX : X ⊆ edges (TypedEncoding.host C)) (hA : A ⊆ edges (TypedEncoding.host C)) (hXA : Disjoint X A)
    (hfull : IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)))
    (D K : ℕ) (hK : 0 < K) (hKD : 32*D ≤ K)
    (hcand : ∀ u v, C.graph.Adj u v → K ≤ ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card)
    (habsorb : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) tail)
    (x : Face J → ℝ) (q : UnorderedEdge J → ℝ)
    {B γ : ℝ} (hN : 0 < J.order) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hx : ∀ u, 0 < x u) (hxLoad : ∀ e, ∑ u, unorderedMatrix J e u*x u = 1)
    (hg : ∀ u, Real.log (J.order*x u) = ∑ e, unorderedMatrix J e u*q e) (hB : ∀ e, |q e| ≤ B)
    (w : Finset (Sym2 V) → ℝ) (hw : ∀ T, 0 ≤ w T) (hwx : ∀ u : Face J, w (triEdges u.val) = x u)
    (ht : t ≤ n) (hm : t ≤ m) (hmpos : 0 < m) (hbm : (m : ℝ) ≤ (J.graph.edgeFinset.card : ℝ)/3)
    (hbm' : (J.graph.edgeFinset.card : ℝ)/3 ≤ (m : ℝ)+1) :
    let E := J.graph.edgeFinset
    let H := J.faces.image triEdges
    let b := (E.card : ℝ)/3
    let k := relativeScale b
    let Y := frozenGreedyRun (n := n) E H w γ k
    let p := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    let good := fun ω => (Y t ω).running = true ∧
      (∀ i < t, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ γ) ∧
      ∀ v : V, resourceCount (physicalVertexStar v) (Y t ω) ≤ (D : ℝ)
    (1/2 : ℝ) ≤ pProb p good →
    let err := (t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t)+((E.card-3*t : ℕ) : ℝ)*B
    (∑ u, Real.negMulLog (x u))-2*b -
      ((b-t)*Real.log J.order+((m-t : ℕ) : ℝ)*Real.log m+err+Real.log 2) ≤
      Real.log (exactDesigns C).card := by
  intro E H b k Y p good hp err
  let images := (exactDesigns C).image (fun P => P.image triEdges)
  have hComplete (ω) (hω : good ω) :
      ∃ P ∈ images, P.filter (· ⊆ E) = frozenGreedyPrefix E H w γ k ω t := by
    obtain ⟨all,hAll,hRead⟩ := complete_running_greedy_with_readback C J X A hfaces hJ hX hA hXA hfull
      D K hK hKD hcand habsorb w γ k ω t ht hω.1 hω.2.2
    refine ⟨all.image triEdges,mem_image_of_mem _ ?_,hRead⟩
    exact mem_filter.mpr ⟨mem_univ _,hAll⟩
  have hLower := gibbs_completion_log_lower J x q hN hγ hγ₁ hx hxLoad hg hB w hw hwx
    ht hm hmpos hbm hbm' images good (fun ω hω => hω.1)
    (fun ω hω i e he => hω.2.1 i i.isLt e he) hComplete hp
  change _ ≤ Real.log images.card at hLower
  rwa [exactDesigns_card_edge_images C] at hLower

end
end DLP.R10

#print axioms DLP.R10.exactDesigns_card_edge_images
#print axioms DLP.R10.physical_gibbs_design_log_lower
