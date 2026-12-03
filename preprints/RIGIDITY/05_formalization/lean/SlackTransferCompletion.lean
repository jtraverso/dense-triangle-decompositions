import SlackTransferResidual
import SlackTransferArithmetic
import ParityAfterPrescription

namespace DLP.PaperC.SlackTransfer

open DLP Finset SimpleGraph TypedTriangle DLP.Round15
open Classical

noncomputable section

variable {V : Type} [Fintype V]

private theorem encoded_decomposition_mono (C H : Complex V) (hfaces : C.faces ⊆ H.faces)
    {E : Finset (Sym2 V)} {Q : Finset (Finset V)}
    (hQ : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) E Q) :
    IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H) E Q :=
  ⟨fun T hT => (TypedEncoding.isAllowed_iff H T).mpr
    (hfaces ((TypedEncoding.isAllowed_iff C T).mp (hQ.1 T hT))), hQ.2⟩

/-- The complement of the repair in the target is exactly the surviving
common skeleton. -/
theorem residual_edges_complement (C H : Complex V) (U : Finset (Sym2 V)) :
    edges (TypedEncoding.host (residualTarget C H U)) =
      H.graph.edgeFinset \ (exceptionalEdges C H ∪ U) := by
  rw [encoded_edges]
  change (retainedReference C H U).graph.edgeFinset = _
  rw [retained_edges, ← common_union_exceptional C H]
  ext e
  have hd : e ∈ commonEdges C H → e ∉ exceptionalEdges C H :=
    fun he => Finset.disjoint_left.mp (common_disjoint_exceptional C H) he
  simp only [mem_sdiff, mem_union]
  tauto

/-- Extending a fixed repair is equivalent to decomposing the target faces
supported on the residual. -/
theorem repair_extends_iff_residual (C H : Complex V) (U : Finset (Sym2 V))
    (hU : U ⊆ commonEdges C H) {Q : Finset (Finset V)}
    (hQ : IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
      (exceptionalEdges C H ∪ U) Q) :
    (∃ D, Q ⊆ D ∧ IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
      (edges (TypedEncoding.host H)) D) ↔
      ∃ tail, IsDecomposition (TypedEncoding.host (residualTarget C H U))
        (TypedEncoding.types (residualTarget C H U))
        (edges (TypedEncoding.host (residualTarget C H U))) tail := by
  let W := residualTarget C H U
  let K := exceptionalEdges C H ∪ U
  have hKW : K ⊆ H.graph.edgeFinset := union_subset sdiff_subset (hU.trans inter_subset_right)
  have het : edges (TypedEncoding.host W) = H.graph.edgeFinset \ K :=
    residual_edges_complement C H U
  constructor
  · rintro ⟨D, hsub, hD⟩
    have ht := hD.sdiff_sub hsub
    rw [hQ.2.2, encoded_edges, ← het] at ht
    refine ⟨D \ Q, ?_, ht.2⟩
    intro T hT
    have hHT := (TypedEncoding.isAllowed_iff H T).mp (ht.1 T hT)
    refine (TypedEncoding.isAllowed_iff W T).mpr (mem_filter.mpr ⟨hHT, ?_⟩)
    refine ⟨?_, (H.face_valid T hHT).card_eq⟩
    intro u hu v hv hne
    have he := ht.subset hT (mem_triEdges.mpr ⟨hu, hv, hne⟩)
    rw [encoded_edges W] at he
    change W.graph.Adj u v
    exact mem_edgeFinset.mp he
  · rintro ⟨tail, ht⟩
    have hWH : W.faces ⊆ H.faces := filter_subset _ _
    have htail := encoded_decomposition_mono W H hWH ht
    rw [het] at htail
    have hsep : Disjoint K (H.graph.edgeFinset \ K) := sdiff_disjoint.symm
    have hun : K ∪ (H.graph.edgeFinset \ K) = edges (TypedEncoding.host H) := by
      rw [encoded_edges, union_comm, sdiff_union_of_subset hKW]
    exact ⟨Q ∪ tail, subset_union_left, hun ▸ hQ.union htail hsep⟩

/-- Once the edge and face budgets leave half the original DLP slack,
Paper A tests completion of the fixed repair by one residual character. -/
theorem fixed_repair_completion (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C H : Complex (Fin n)) (U : Finset (Sym2 (Fin n)))
      (Q : Finset (Finset (Fin n))) {d₁ d₂ : ℝ}, N ≤ n →
      C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      (∀ x, ((incident (deletedReferenceEdges C H U) x).card : ℝ) ≤
        (OptimizedAnalytic.alpha * σ / 4) * C.order) →
      (∀ u v, s(u, v) ∈ commonEdges C H →
        ((commonFaceLoss C H u v).card : ℝ) ≤ (OptimizedAnalytic.beta * σ / 4) * C.order) →
      U ⊆ commonEdges C H →
      IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
        (exceptionalEdges C H ∪ U) Q →
      OrdinaryArithmetic H.graph (ind H.graph.edgeFinset) →
      ∀ p : (Sym2 (Fin n) → ℤ) →ₗ[ℤ] ZMod 4,
        (∀ T ∈ C.faces, p (ind (triEdges T)) = 0) →
        (∀ T, C.graph.IsNClique 3 T → p (ind (triEdges T)) = 0 ∨ p (ind (triEdges T)) = 2) →
        (∃ u v, C.graph.Adj u v ∧ (6 : ℤ) • p (Trades.edgeVector u v) ≠ 0) →
        ((∃ D, Q ⊆ D ∧ IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
          (edges (TypedEncoding.host H)) D) ↔
          p (ind (commonEdges C H \ U)) = 0 ∨
            ∃ T ∈ (residualTarget C H U).faces, p (ind (triEdges T)) ≠ 0) := by
  obtain ⟨N, hN⟩ := DenseTriangleExtensions.paperA_residual_parity (σ / 2) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro n C H U Q d₁ d₂ hn hd hd₁ hd₂ hreg hE hF hU hQ hfull p hzero heven hodd
  have hn₁ : 1 ≤ n := (Nat.le_max_right N 1).trans hn
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let R := retainedReference C H U
  let W := residualTarget C H U
  let δG := OptimizedAnalytic.alpha * σ / 4
  let δF := OptimizedAnalytic.beta * σ / 4
  have hdG : 0 ≤ δG := by dsimp [δG, OptimizedAnalytic.alpha]; positivity
  have hdF : 0 ≤ δF := by dsimp [δF, OptimizedAnalytic.beta]; positivity
  have hbudget : (d₁ + δG) / OptimizedAnalytic.alpha +
      (d₂ + δF) / OptimizedAnalytic.beta ≤ 1 - σ / 2 := by
    norm_num [δG, δF, OptimizedAnalytic.alpha, OptimizedAnalytic.beta] at hreg ⊢
    linarith
  have hinst : instDecidableEqFin n = (fun a b => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hinst ▸ hd
  obtain ⟨hR', hW'⟩ := residual_density C H U hd' hE hF
  have hR : R.Dense (d₁ + δG) (d₂ + δF) := hinst.symm ▸ hR'
  have hW : W.Dense (d₁ + δG) (d₂ + δF) := hinst.symm ▸ hW'
  rw [hinst] at hQ ⊢
  letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hKW : exceptionalEdges C H ∪ U ⊆ H.graph.edgeFinset := by
    exact union_subset sdiff_subset (hU.trans inter_subset_right)
  have heq : edges (TypedEncoding.host W) = R.graph.edgeFinset := encoded_edges W
  have harith : OrdinaryArithmetic R.graph (ind (edges (TypedEncoding.host W))) := by
    rw [residual_edges_complement]
    apply ordinaryArithmetic_after_repair (TypedEncoding.host H) (TypedEncoding.types H)
      R.graph hQ hKW _ hfull
    rw [← residual_edges_complement C H U, heq] <;> exact Subset.rfl
  have hfinish := hN n C R W ((Nat.le_max_left N 1).trans hn) hR hW
    (add_nonneg hd₁ hdG) (add_nonneg hd₂ hdF) hbudget (retained_graph_le C H U)
    (retained_faces_subset_ref C H U) rfl (retained_faces_subset_residual C H U)
    p hzero heven hodd harith
  have hchar : p (ind (edges (TypedEncoding.host W))) = p (ind (commonEdges C H \ U)) := by
    rw [heq, retained_edges]
  rw [hchar] at hfinish
  exact (repair_extends_iff_residual C H U hU hQ).trans hfinish

#print axioms repair_extends_iff_residual
#print axioms fixed_repair_completion

end
end DLP.PaperC.SlackTransfer
