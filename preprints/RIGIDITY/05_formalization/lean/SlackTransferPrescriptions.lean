import SlackTransferCompletion

namespace DLP.PaperC.SlackTransfer

open DLP Finset SimpleGraph TypedTriangle DLP.Round15
open Classical

noncomputable section

variable {V : Type} [Fintype V]

/-- Delete designated faces while keeping the same skeleton. -/
def withoutFaces (H : Complex V) (F : Finset (Finset V)) : Complex V :=
  ⟨H.graph,H.faces \ F,fun T hT => H.face_valid T (mem_sdiff.mp hT).1⟩

/-- Forbidden completions counted by a family of faces at one pair. -/
def prescribedFaceLoss (F : Finset (Finset V)) (u v : V) : Finset V :=
  univ.filter fun w => ({u,v,w} : Finset V) ∈ F

private theorem commonFaceLoss_withoutFaces (C H : Complex V) (F : Finset (Finset V)) (u v : V) :
    (commonFaceLoss C (withoutFaces H F) u v).card ≤
      (commonFaceLoss C H u v).card + (prescribedFaceLoss F u v).card := by
  refine (card_le_card ?_).trans (card_union_le (commonFaceLoss C H u v) _)
  intro w hw
  obtain ⟨hwC,hwH⟩ := mem_sdiff.mp (mem_filter.mp hw).1
  have hwCommon := (mem_filter.mp hw).2
  by_cases h : w ∈ H.link u v
  · apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hF
    exact hwH ((withoutFaces H F).mem_link.mpr (mem_sdiff.mpr ⟨H.mem_link.mp h,hF⟩))
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwC,h⟩,hwCommon⟩)

private theorem incident_deleted_add (C H : Complex V) (U J : Finset (Sym2 V)) (v : V) :
    (incident (deletedReferenceEdges C H (U ∪ J)) v).card ≤
      (incident (deletedReferenceEdges C H U) v).card + (incident J v).card := by
  have he : incident (deletedReferenceEdges C H (U ∪ J)) v =
      incident (deletedReferenceEdges C H U) v ∪ incident J v := by
    simp only [deletedReferenceEdges,incident,union_assoc,filter_union]
  rw [he]
  exact card_union_le _ _

private theorem restrict_decomposition_avoiding (H : Complex V) (F : Finset (Finset V))
    {J : Finset (Sym2 V)} {P : Finset (Finset V)}
    (hP : IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H) J P)
    (hF : Disjoint P F) :
    IsDecomposition (TypedEncoding.host (withoutFaces H F))
      (TypedEncoding.types (withoutFaces H F)) J P := by
  refine ⟨?_,hP.2⟩
  intro T hT
  exact (TypedEncoding.isAllowed_iff (withoutFaces H F) T).mpr
    (mem_sdiff.mpr ⟨(TypedEncoding.isAllowed_iff H T).mp (hP.1 T hT),
      fun h => disjoint_left.mp hF hT h⟩)

private theorem restore_decomposition_avoiding (H : Complex V) (F : Finset (Finset V))
    {J : Finset (Sym2 V)} {P : Finset (Finset V)}
    (hP : IsDecomposition (TypedEncoding.host (withoutFaces H F))
      (TypedEncoding.types (withoutFaces H F)) J P) :
    IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H) J P ∧ Disjoint P F := by
  have hf (T) (hT : T ∈ P) : T ∈ H.faces ∧ T ∉ F :=
    mem_sdiff.mp ((TypedEncoding.isAllowed_iff (withoutFaces H F) T).mp (hP.1 T hT))
  exact ⟨⟨fun T hT => (TypedEncoding.isAllowed_iff H T).mpr (hf T hT).1,hP.2⟩,
    disjoint_left.mpr (fun T hT => (hf T hT).2)⟩

set_option maxHeartbeats 1600000 in
/-- Forced residual faces spend the vertex budget on their edges.
Avoided faces spend the face budget at each pair. The same character
criterion decides completion with both prescriptions in force. -/
theorem fixed_repair_completion_with_prescriptions (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C H : Complex (Fin n)) (U : Finset (Sym2 (Fin n)))
      (Q P F : Finset (Finset (Fin n))) {d₁ d₂ : ℝ}, N ≤ n →
      C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      let J := P.biUnion triEdges
      (∀ x, ((incident (deletedReferenceEdges C H U) x).card : ℝ) +
        (incident J x).card ≤ (OptimizedAnalytic.alpha * σ / 4) * C.order) →
      (∀ u v, s(u,v) ∈ commonEdges C H →
        ((commonFaceLoss C H u v).card : ℝ) + (prescribedFaceLoss F u v).card ≤
          (OptimizedAnalytic.beta * σ / 4) * C.order) →
      U ⊆ commonEdges C H → J ⊆ commonEdges C H \ U →
      IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
        (exceptionalEdges C H ∪ U) Q →
      IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H) J P →
      Disjoint (Q ∪ P) F →
      OrdinaryArithmetic H.graph (ind H.graph.edgeFinset) →
      ∀ p : (Sym2 (Fin n) → ℤ) →ₗ[ℤ] ZMod 4,
        (∀ T ∈ C.faces, p (ind (triEdges T)) = 0) →
        (∀ T, C.graph.IsNClique 3 T → p (ind (triEdges T)) = 0 ∨ p (ind (triEdges T)) = 2) →
        (∃ u v, C.graph.Adj u v ∧ (6 : ℤ) • p (Trades.edgeVector u v) ≠ 0) →
        ((∃ D, Q ∪ P ⊆ D ∧ Disjoint D F ∧
          IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
            (edges (TypedEncoding.host H)) D) ↔
          p (ind (commonEdges C H \ (U ∪ J))) = 0 ∨
            ∃ T ∈ (residualTarget C (withoutFaces H F) (U ∪ J)).faces,
              p (ind (triEdges T)) ≠ 0) := by
  obtain ⟨N,hN⟩ := fixed_repair_completion σ hσ
  refine ⟨N,?_⟩
  intro n C H U Q P F d₁ d₂ hn hd hd₁ hd₂ hreg J hE hF hU hJ hQ hP havoid harith p hzero heven hodd
  let H' := withoutFaces H F
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a=b)) :=
    Subsingleton.elim _ _
  have hinc x : ((incident (deletedReferenceEdges C H' (U ∪ J)) x).card : ℝ) ≤
      (OptimizedAnalytic.alpha * σ / 4) * C.order := by
    apply le_trans _ (hE x)
    have h := incident_deleted_add C H U J x
    rw [← hinst] at h
    exact_mod_cast h
  have hface u v (he : s(u,v) ∈ commonEdges C H') : ((commonFaceLoss C H' u v).card : ℝ) ≤
      (OptimizedAnalytic.beta * σ / 4) * C.order := by
    apply le_trans _ (hF u v he)
    exact_mod_cast commonFaceLoss_withoutFaces C H F u v
  have hUJ : U ∪ J ⊆ commonEdges C H' := union_subset hU (hJ.trans sdiff_subset)
  have hsep : Disjoint (exceptionalEdges C H ∪ U) J := by
    apply Finset.disjoint_left.mpr
    intro e he hJ'
    obtain ⟨hc,hu⟩ := mem_sdiff.mp (hJ hJ')
    rcases mem_union.mp he with hex | hu'
    · exact (Finset.disjoint_left.mp (common_disjoint_exceptional C H) hc) hex
    · exact hu hu'
  have hQP : IsDecomposition (TypedEncoding.host H') (TypedEncoding.types H')
      (exceptionalEdges C H' ∪ (U ∪ J)) (Q ∪ P) := by
    have h := hQ.union hP hsep
    rw [← hinst] at h
    change IsDecomposition (TypedEncoding.host (withoutFaces H F))
      (TypedEncoding.types (withoutFaces H F)) (exceptionalEdges C H ∪ (U ∪ J)) (Q ∪ P)
    simpa only [union_assoc] using restrict_decomposition_avoiding H F h havoid
  have hmain := hN n C H' (U ∪ J) (Q ∪ P) hn hd hd₁ hd₂ hreg hinc hface hUJ hQP
    harith p hzero heven hodd
  refine Iff.trans ?_ hmain
  constructor
  · rintro ⟨D,hsub,hDF,hD⟩
    exact ⟨D,hsub,restrict_decomposition_avoiding H F hD hDF⟩
  · rintro ⟨D,hsub,hD⟩
    obtain ⟨hD',hDF⟩ := restore_decomposition_avoiding H F hD
    exact ⟨D,hsub,hDF,hD'⟩

#print axioms fixed_repair_completion_with_prescriptions

end
end DLP.PaperC.SlackTransfer
