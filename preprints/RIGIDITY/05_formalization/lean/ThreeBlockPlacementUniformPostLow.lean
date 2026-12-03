import ThreeBlockPlacementPostLowGroup
import ThreeBlockPlacementTemplateThresholds

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {C : Type} [Fintype C] [LinearOrder C]

/-- A finite list containing every internal template on these cells. -/
def placementScaleTemplates (current : Finset C) : Finset (Finset (Multiset (PlacementScaleCell current))) :=
  (placementTemplateTriples (PlacementScaleCell current)).powerset

theorem placement_compact_template_mem {V J : Type} [Fintype V] {cell : V → C}
    (current : Finset C) (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (inside : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current) :
    ∃ T ∈ placementScaleTemplates current, (T : Set (Multiset (PlacementScaleCell current))) =
      placementBulkFaces (placementScaleBulkDemand demand bulk current inside) (fun _ => True) :=
  placement_bulk_faces_finite (placementScaleBulkDemand demand bulk current inside) (fun _ => True)

theorem placement_post_low_at_mono {J : Type} [Fintype J]
    {q W F₀ B : ℕ} {current : Finset C} {Fₛ : Set (Multiset (PlacementScaleCell current))}
    {η γ θ ε₀ τ₀ m₀ ε₁ τ₁ m₁ : ℝ} {N₀ N₁ : ℕ}
    (hε : ε₁ ≤ ε₀) (hτ : τ₁ ≤ τ₀) (hm : m₀ ≤ m₁) (hN : N₀ ≤ N₁)
    (h : PlacementPostLowGroupAt (J := J) q W F₀ B current Fₛ η γ θ ε₀ τ₀ m₀ N₀) :
    PlacementPostLowGroupAt (J := J) q W F₀ B current Fₛ η γ θ ε₁ τ₁ m₁ N₁ := by
  unfold PlacementPostLowGroupAt at h ⊢
  intro V I _ cell hJ H F used active demand E ε τ m n size R available bulk later hn hN' hεPos hε'
    hτPos hτ' hm' hEarly hCurrent hSize hOrder hFirst hFraction hSep hActive hAllow hClass hFixedOrder
    hHigh hWidth hLoad hUsedInternal hUsedCross hUsedLater hFaces hLower hDense
  exact h hJ H F used active demand E ε τ m hn (hN.trans hN') hεPos (hε'.trans hε) hτPos
    (hτ'.trans hτ) (hm.trans hm') hEarly hCurrent hSize hOrder hFirst hFraction hSep hActive hAllow hClass
    hFixedOrder hHigh hWidth hLoad hUsedInternal hUsedCross hUsedLater hFaces hLower hDense

/-- The post-low thresholds can be chosen before seeing the actual
internal template or the number of surviving records. -/
theorem placement_uniform_post_low_family (q W F₀ : ℕ) (hq : 0 < q)
    {η : ℝ} (hη : 0 < η ∧ η ≤ 1) :
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
      ∀ (current : Finset C) {γ θ : ℝ}, (0 < γ ∧ γ ≤ 1) → 0 < θ →
        ∃ ε₀ > 0, ∃ τ₀ > 0, ∃ m₀ > 0, ∃ N₀ : ℕ,
          ∀ k ≤ q, ∀ T ∈ placementScaleTemplates current,
            PlacementPostLowGroupAt (J := Fin k) q W F₀ B current (T : Set _) η γ θ ε₀ τ₀ m₀ N₀ := by
  obtain ⟨B₀,hB₀,hPost⟩ := placement_complete_post_low_group q W F₀ hq hη
  refine ⟨B₀,hB₀,?_⟩
  intro B hB current γ θ hγ hθ
  let S := range (q+1) ×ˢ placementScaleTemplates current
  have hZ : (0,∅) ∈ S := mem_product.mpr
    ⟨mem_range.mpr (Nat.zero_lt_succ _),mem_powerset.mpr (empty_subset _)⟩
  have hS : S.Nonempty := ⟨_,hZ⟩
  have hEach (i : ℕ × Finset (Multiset (PlacementScaleCell current))) :=
    hPost B hB (J := Fin i.1) current (i.2 : Set _) hγ hθ
  choose ε hε τ hτ m hm N hComplete using hEach
  let ε₀ := S.inf' hS ε
  let τ₀ := S.inf' hS τ
  let m₀ := S.sup' hS m
  let N₀ := S.sup N
  have hε₀ : 0 < ε₀ := by simpa only [ε₀,lt_inf'_iff] using (fun i (_ : i ∈ S) => hε i)
  have hτ₀ : 0 < τ₀ := by simpa only [τ₀,lt_inf'_iff] using (fun i (_ : i ∈ S) => hτ i)
  refine ⟨ε₀,hε₀,τ₀,hτ₀,m₀,(hm (0,∅)).trans_le (le_sup' m hZ),N₀,?_⟩
  intro k hk T hT
  have hi : (k,T) ∈ S := mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),hT⟩
  have old : PlacementPostLowGroupAt (J := Fin k) q W F₀ B current (T : Set _) η γ θ
      (ε (k,T)) (τ (k,T)) (m (k,T)) (N (k,T)) := @hComplete (k,T)
  exact @placement_post_low_at_mono C _ _ (Fin k) _ q W F₀ B current (T : Set _) η γ θ
    (ε (k,T)) (τ (k,T)) (m (k,T)) ε₀ τ₀ m₀ (N (k,T)) N₀
    (inf'_le ε hi) (inf'_le τ hi) (le_sup' m hi) (le_sup (f := N) hi) old

#print axioms placement_compact_template_mem
#print axioms placement_uniform_post_low_family

end

end DLP.PaperC
