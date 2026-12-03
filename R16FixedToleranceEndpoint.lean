module

public import R16PackingCompletion
public import R16ReserveDeletion
public import DLP.IntegralAudit.PackingBridge

@[expose] public section

namespace DLP.Round16
open Finset SimpleGraph TypedTriangle Round11 DLP.Published.Lee

noncomputable section
open Classical

/-- Assemble the fixed-tolerance existence route from an installed
reserve and omniabsorber. Compatibility is evaluated in the original
complex, while the packing is performed in the edge-deleted complex. -/
theorem fixed_tolerance_integral_endpoint (σ η : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hη : 0 < η) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (C : Complex V) {d₁ d₂ : ℝ},
      N ≤ Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      ∀ (X A : Finset (Sym2 V)) (D K : ℕ),
        X ⊆ edges (TypedEncoding.host C) → A ⊆ edges (TypedEncoding.host C) → Disjoint X A →
        (∀ v, (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ (σ * OptimizedAnalytic.alpha / 2)*C.order) →
        16 ≤ K → K ≤ Fintype.card V → η*C.order ≤ D → 64 * Fintype.card V * D ≤ K^2 →
        (∀ u v, C.graph.Adj u v → K ≤ ((C.link u v).filter (fun w => reserveSides u v w ⊆ X)).card) →
        (∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
          ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F) →
        ((∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) F) ↔
          IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C))) := by
  obtain ⟨N, hN⟩ := IntegralAudit.near_packing_optimized (σ/2) η (by positivity) (by linarith) hη
  refine ⟨N,?_⟩
  intro V _ _ C d₁ d₂ hn hd h₁ h₂ hreg X A D K hX hA hXA hdeg hK hKn hηD hKD hcand habsorb
  let J := restrictGraph C (C.graph.deleteEdges ((X ∪ A : Finset (Sym2 V)) : Set (Sym2 V)))
  let δ := σ * OptimizedAnalytic.alpha / 2
  have hδ : 0 ≤ δ := by unfold δ OptimizedAnalytic.alpha; positivity
  have hreg' : (d₁+δ) / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ/2 := by
    have halpha : OptimizedAnalytic.alpha ≠ 0 := by norm_num [OptimizedAnalytic.alpha]
    have heq : δ / OptimizedAnalytic.alpha = σ/2 := by dsimp [δ]; field_simp
    rw [add_div,heq]
    linarith
  obtain ⟨P,hP,hdis,hleave⟩ := hN J hn (dense_after_reserve_deletion C (X ∪ A) hd hdeg)
    (add_nonneg h₁ hδ) h₂ hreg'
  have hE : edges (TypedEncoding.host J) = edges (TypedEncoding.host C) \ (X ∪ A) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [TypedTriangle.edges,mem_filter,mem_univ,true_and,mem_sdiff,SimpleGraph.mem_edgeSet]
      exact deleteEdges_adj
  have hpack : IsPacking (TypedEncoding.host C) (TypedEncoding.types C) P := by
    refine ⟨fun T hT => (TypedEncoding.isAllowed_iff C T).mpr ((mem_restrictGraph_faces C _ T).mp (hP hT)).1,hdis⟩
  have hsub : P.biUnion triEdges ⊆ edges (TypedEncoding.host C) \ (X ∪ A) := by
    rw [← hE]
    intro e he
    obtain ⟨T,hT,heT⟩ := mem_biUnion.mp he
    exact triEdges_subset_edges ((TypedEncoding.isAllowed_iff J T).mpr (hP hT)) heT
  have hleft (v : V) : (((edges (TypedEncoding.host C) \ (X ∪ A)) \ P.biUnion triEdges).filter (fun e => v ∈ e)).card ≤ D := by
    rw [← hE]
    change ((Packing.residualEdges J P).filter (fun e => v ∈ e)).card ≤ D
    exact_mod_cast (hleave v).trans hηD
  refine complete_integral_packing (TypedEncoding.host C) (TypedEncoding.types C) X A hX hA hXA P hpack hsub
    D K hK hKn hKD hleft ?_ habsorb
  intro u v huv
  refine (hcand u v huv).trans (card_le_card ?_)
  intro w hw
  obtain ⟨hw,hXw⟩ := mem_filter.mp hw
  have ht := C.mem_link.mp hw
  have hn := C.tri_ne ht
  exact mem_filter.mpr ⟨mem_univ _,hn.2.1.symm,hn.2.2.symm,hXw,(TypedEncoding.isAllowed_iff C _).mpr ht⟩

end
end DLP.Round16

#print axioms DLP.Round16.dense_after_reserve_deletion
#print axioms DLP.Round16.fixed_tolerance_integral_endpoint
