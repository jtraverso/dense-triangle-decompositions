module

public import R11CompatiblePrefixCompletion
public import R08GreedyPrefixPacking
public import R08PhysicalDegreeMonitor
public import R10CompletionStirling

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle Round8 Round11 Pseudorandom ComplexIncidence

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [decV : DecidableEq V] {n : ℕ}

/-- Interpret the recorded greedy prefix as a physical decomposition
of exactly the used edges of the surviving host. -/
theorem physical_prefix_of_running_greedy (C J : Complex V) (hfaces : J.faces ⊆ C.faces)
    (w : Finset (Sym2 V) → ℝ) (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset (Sym2 V)) × Bool) → Option (Finset (Sym2 V)))
    (t : ℕ) (ht : t ≤ n) :
    let E := J.graph.edgeFinset
    let H := J.faces.image triEdges
    let Y := frozenGreedyRun E H w γ k t ω
    let P := frozenGreedyPrefix E H w γ k ω t
    Y.running = true →
      ∃ pre : Finset (Finset V), pre.image triEdges = P ∧
        IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (E \ Y.free) pre := by
  intro E H Y P hrun
  have hsize : ∀ T ∈ H, T.card = 3 :=
    (physical_live_triangle_system J.faces (fun T hT => (J.face_valid T hT).card_eq)).1
  obtain ⟨_,hPH,hdis,hcover⟩ := runningGreedy_prefix_packing E H w hsize γ k ω t ht hrun
  let pre := J.faces.filter (fun T => triEdges T ∈ P)
  have hImage : pre.image triEdges = P := by
    ext U
    constructor
    · intro h
      obtain ⟨T,hT,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hT).2
    · intro h
      obtain ⟨T,hT,rfl⟩ := mem_image.mp (hPH h)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hT,h⟩)
  refine ⟨pre,hImage,?_,?_,?_⟩
  · intro T hT
    exact (TypedEncoding.isAllowed_iff C T).mpr (hfaces (mem_filter.mp hT).1)
  · intro T hT U hU hne
    obtain ⟨hT,heT⟩ := mem_filter.mp hT
    obtain ⟨hU,heU⟩ := mem_filter.mp hU
    have hinj : triEdges T ≠ triEdges U := by
      intro he
      apply hne
      ext v
      rw [mem_of_mem_triEdges_card (J.face_valid T hT).card_eq,
        mem_of_mem_triEdges_card (J.face_valid U hU).card_eq,he]
    exact hdis heT heU hinj
  · have hEq : pre.biUnion triEdges = E \ Y.free := by
      change P.biUnion id = E \ Y.free at hcover
      rw [← hcover,← hImage,image_biUnion]
      simp only [id_eq]
    have hBiUnion :
        @Finset.biUnion (Finset V) (Sym2 V)
          (@Sym2.instDecidableEq V (fun a b => Classical.propDecidable (a = b))) pre triEdges =
        @Finset.biUnion (Finset V) (Sym2 V) (@Sym2.instDecidableEq V decV) pre triEdges :=
      congrArg (fun i => @Finset.biUnion (Finset V) (Sym2 V) i pre triEdges) (Subsingleton.elim _ _)
    exact hBiUnion.trans hEq

/-- Complete every active prefix whose monitored residual degrees are small
enough for R11. The final edge-triple design recovers the sampled prefix. -/
theorem complete_running_greedy_with_readback [Nonempty V] (C J : Complex V)
    (X A : Finset (Sym2 V)) (hfaces : J.faces ⊆ C.faces)
    (hJ : J.graph.edgeFinset = edges (TypedEncoding.host C) \ (X ∪ A))
    (hX : X ⊆ edges (TypedEncoding.host C)) (hA : A ⊆ edges (TypedEncoding.host C)) (hXA : Disjoint X A)
    (hfull : IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)))
    (D K : ℕ) (hK : 0 < K) (hKD : 32*D ≤ K)
    (hcand : ∀ u v, C.graph.Adj u v → K ≤ ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card)
    (habsorb : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) tail)
    (w : Finset (Sym2 V) → ℝ) (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset (Sym2 V)) × Bool) → Option (Finset (Sym2 V)))
    (t : ℕ) (ht : t ≤ n) :
    let E := J.graph.edgeFinset
    let H := J.faces.image triEdges
    let Y := frozenGreedyRun E H w γ k t ω
    Y.running = true →
    (∀ v : V, resourceCount (physicalVertexStar v) Y ≤ (D : ℝ)) →
    ∃ all, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) all ∧
      (all.image triEdges).filter (· ⊆ E) = frozenGreedyPrefix E H w γ k ω t := by
  intro E H Y hrun hDeg
  have hFree : Y.free ⊆ E := frozenGreedyRun_free_subset E H w γ k ω t
  have hPhysicalDeg (v : V) : ((Y.free).filter (fun e => v ∈ e)).card ≤ D := by
    have heq : (Y.free).filter (fun e => v ∈ e) = Y.free ∩ physicalVertexStar v := by
      ext e
      simp only [mem_filter,mem_inter,mem_physicalVertexStar]
    rw [heq]
    have h := hDeg v
    change ((Y.free ∩ physicalVertexStar v).card : ℝ) ≤ D at h
    exact_mod_cast h
  obtain ⟨pre,hPre,hPack⟩ := physical_prefix_of_running_greedy C J hfaces w γ k ω t ht hrun
  have hF : E = edges (TypedEncoding.host C) \ (X ∪ A) := hJ
  change IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (E \ Y.free) pre at hPack
  have hDec : (‹DecidableEq V›) = (fun a b : V => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hFc := hF
  rw [hDec] at hFc hPack hPhysicalDeg hcand habsorb
  rw [hFc] at hFree hPack
  obtain ⟨all,hAll,hRead⟩ := complete_compatible_prefix C X A Y.free pre D K hX hA hXA hfull
    hK hKD hPhysicalDeg hcand habsorb hFree hPack
  rw [← hFc,← hDec] at hRead
  exact ⟨all,hAll,hRead.trans hPre⟩

end
end DLP.R10

#print axioms DLP.R10.physical_prefix_of_running_greedy
#print axioms DLP.R10.complete_running_greedy_with_readback
