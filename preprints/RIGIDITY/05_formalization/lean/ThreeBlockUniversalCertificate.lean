import ThreeBlockGroupedNecessity
import ThreeBlockOrderedRefinement
import ThreeBlockPlacementRecordThreshold
import ThreeBlockTemplateAdmissibility
import LeeTemplateSignature
import LeeModelGeometry

namespace DLP.PaperC

open Finset TypedTriangle SlackTransfer.LeeFamily
open scoped Classical

noncomputable section

def placementTypeBudget (K H : ℕ) : ℕ := Fintype.card (Finset (Fin (K+H)))

set_option maxHeartbeats 1800000 in
/-- The grouped certificate decides existence for every sufficiently
large blow-up of a bounded loop-free template. The order threshold, width
functions, and count gaps are fixed before the host and alignment. -/
theorem placement_universal_grouped_certificate (K : ℕ) (hK : 0 < K) (I : Type) :
    ∃ N : ℕ, ∃ width gap : ℕ → ℕ → ℕ,
      ∀ {C V : Type} [Fintype C] [Fintype V], Fintype.card C ≤ K → N ≤ Fintype.card V →
      ∀ (G : Host V I) (F : Set (Multiset I)) (cell : V → C)
        (adj : C → C → Bool) (colour : C → I),
        (∀ c, adj c c = false) →
        (∀ u v, G.G.Adj u v ↔ adj (cell u) (cell v) = true) →
        (∀ v, G.lab v = colour (cell v)) →
        ∃ H ≤ N, ∃ refined : V → Fin (K+H), ∃ collapse : Fin (K+H) → C,
          ∃ named : Finset (Fin (K+H)), named.card ≤ H ∧
          (∀ v, collapse (refined v) = cell v) ∧
          (∀ x ∈ named, ∃ u, refined u = x ∧ ∀ v, refined v = x → v = u) ∧
          ((∃ D : Finset (Finset V), IsDecomposition G F (edges G) D) ↔
            ∃ i ≤ placementTypeBudget K H, Nonempty (PlacementGroupedCertificate G F refined
              (fun x y => adj (collapse x) (collapse y)) named
              (width H (gap H i)) (gap H i) (gap H (i+1)))) := by
  have hBalance (H : ℕ) := placement_grouped_from_decomposition (C := Fin (K+H)) (I := I)
  choose B hCert using hBalance
  let width (H b : ℕ) := (3*b*placementTypeBudget K H+1)*B H
  have hQ (H : ℕ) : 0 < placementTypeBudget K H :=
    Fintype.card_pos_iff.mpr ⟨∅⟩
  have hWindows (H : ℕ) :=
    placement_choose_record_threshold (C := Fin (K+H)) K (placementTypeBudget K H) H
      (width H) hK (hQ H)
  choose gap needed hNeeded hZero hMono hGap hRealize using hWindows
  obtain ⟨N,hRefine⟩ := placement_choose_ordered_refinement K needed
  refine ⟨N,width,gap,?_⟩
  intro C V _ _ hC hN G F cell adj colour hNoLoop hAdj hColour
  obtain ⟨H,hH,refined,collapse,kept,named,hCollapse,hKept,hKeptCard,hNamedCard,hDisj,hSize,hOrder,
      hNamed,hCover⟩ := hRefine hC hN cell
  let newAdj (x y : Fin (K+H)) := adj (collapse x) (collapse y)
  have newLoop (x : Fin (K+H)) : newAdj x x = false := hNoLoop (collapse x)
  have newGraph (u v : V) : G.G.Adj u v ↔ newAdj (refined u) (refined v) = true := by
    simpa only [newAdj,hCollapse] using hAdj u v
  have newColour (v : V) : G.lab v = (colour ∘ collapse) (refined v) := by
    simpa only [Function.comp_apply,hCollapse] using hColour v
  refine ⟨H,hH,refined,collapse,named,hNamedCard,hCollapse,hNamed,?_⟩
  constructor
  · rintro ⟨D,hD⟩
    let p (j : Finset (Fin (K+H))) := (recordTypeFaces refined D j).card
    let values := (univ : Finset (Finset (Fin (K+H)))).image p
    have hValues : values.card ≤ placementTypeBudget K H := by
      simpa only [values,placementTypeBudget,card_univ] using
        (card_image_le (s := (univ : Finset (Finset (Fin (K+H))))) (f := p))
    obtain ⟨i,hi,hCuts⟩ := hGap H values hValues
    refine ⟨i,hi,?_⟩
    exact hCert H G F refined newAdj named newLoop newGraph
      (placement_isAllowed_of_same_type G F refined newAdj (colour ∘ collapse) newLoop newGraph newColour)
      D hD (gap H i) (gap H (i+1)) (fun j => hCuts _ (mem_image_of_mem p (mem_univ j)))
  · rintro ⟨i,hi,⟨A⟩⟩
    exact placement_grouped_suffices (hRealize H i hi) G F newAdj kept named newGraph
      hKept hKeptCard hNamedCard hDisj hSize hOrder hNamed hCover le_rfl A

/-- The uniform Lee criterion for a specified bound on the original alphabet. -/
def LeeGroupedCriterion (t K : ℕ) : Prop :=
    ∃ N : ℕ, ∃ width gap : ℕ → ℕ → ℕ, ∀ {V : Type} [Fintype V],
      N ≤ Fintype.card V → ∀ L : LeeBlockLabels V t,
      ∃ H ≤ N, ∃ refined : V → Fin (K+H), ∃ collapse : Fin (K+H) → LeeTemplateSignature t,
        ∃ named : Finset (Fin (K+H)), named.card ≤ H ∧
        (∀ v, collapse (refined v) = L.templateSignature v) ∧
        (∀ x ∈ named, ∃ u, refined u = x ∧ ∀ v, refined v = x → v = u) ∧
        ((∃ D : Finset (Finset V), IsDecomposition L.typedHost leeModelTypes (edges L.typedHost) D) ↔
          ∃ i ≤ placementTypeBudget K H, Nonempty (PlacementGroupedCertificate L.typedHost leeModelTypes refined
            (fun x y => decide (LeeTemplateSignature.graph.Adj (collapse x) (collapse y))) named
            (width H (gap H i)) (gap H i) (gap H (i+1))))

/-- Specialize the uniform certificate to a Lee model. The original
alphabet has exactly \(t^4+3t^2\) signatures. -/
theorem lee_universal_grouped_certificate (t : ℕ) (ht : 0 < t) :
    LeeGroupedCriterion t (t^4+3*t^2) := by
  unfold LeeGroupedCriterion
  obtain ⟨N,width,gap,h⟩ := placement_universal_grouped_certificate
    (t^4+3*t^2) (by positivity) (Fin 4)
  refine ⟨N,width,gap,?_⟩
  intro V _ hn L
  exact h (C := LeeTemplateSignature t) (card_leeTemplateSignature t).le hn
    L.typedHost leeModelTypes L.templateSignature
    (fun x y => decide (LeeTemplateSignature.graph.Adj x y)) LeeTemplateSignature.colour
    (fun _ => decide_eq_false (fun h => h rfl))
    (fun u v => by
      change L.graph.Adj u v ↔ _
      simpa only [decide_eq_true_eq] using L.adj_iff_templateSignature u v)
    (fun v => (L.templateSignature_colour v).symm)

theorem three_block_universal_grouped_certificate : LeeGroupedCriterion 3 108 :=
  lee_universal_grouped_certificate 3 (by decide)

theorem four_block_universal_grouped_certificate : LeeGroupedCriterion 4 304 :=
  lee_universal_grouped_certificate 4 (by decide)

#print axioms placement_universal_grouped_certificate
#print axioms lee_universal_grouped_certificate
#print axioms three_block_universal_grouped_certificate
#print axioms four_block_universal_grouped_certificate

end

end DLP.PaperC
