import ThreeBlockPlacementScaleBulk
import ThreeBlockPlacementLiftDecomposition
import ThreeBlockReserveGroupPairWindows

namespace DLP.PaperC

open Finset TypedTriangle.Pasch.AmbientBank
open scoped Classical

noncomputable section

variable {V C J : Type} [Fintype V] [Fintype C] [LinearOrder C] [Fintype J]
    {cell : V → C}

open scoped DLP.PaperC

/-- Lifting preserves the entire neighbor set of a vertex toward a
current cell. Vertices and cells outside the chart receive no edges. -/
theorem placement_lift_scale_directed_degree (current : Finset C)
    (E : Finset (Sym2 (PlacementScaleVertex cell current))) (u : V) (y : C) :
    placementDirectedDegree cell (liftEdges (placementScaleEmbed cell current) E) u y =
      if hu : cell u ∈ current then
        if hy : y ∈ current then
          placementDirectedDegree Sigma.fst E ⟨⟨cell u,hu⟩,⟨u,rfl⟩⟩ ⟨y,hy⟩
        else 0
      else 0 := by
  let W := PlacementScaleVertex cell current
  let e := placementScaleEmbed cell current
  have hEnds {a b : V} (h : s(a,b) ∈ liftEdges e E) : cell a ∈ current ∧ cell b ∈ current := by
    obtain ⟨r,_,hr⟩ := mem_map.mp h
    induction r using Sym2.ind with
    | _ x z =>
      change s(e x,e z) = s(a,b) at hr
      have inside (v : W) : cell (e v) ∈ current :=
        (placement_scale_embed_cell current v).symm ▸ v.1.2
      rcases Sym2.eq_iff.mp hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨inside x,inside z⟩
      · exact ⟨inside z,inside x⟩
  by_cases hu : cell u ∈ current
  · rw [dite_eq_left hu]
    by_cases hy : y ∈ current
    · rw [dite_eq_left hy]
      let r : W := ⟨⟨cell u,hu⟩,⟨u,rfl⟩⟩
      let z : PlacementScaleCell current := ⟨y,hy⟩
      have hEdges (v : W) : s(u,e v) ∈ liftEdges e E ↔ s(r,v) ∈ E := by
        change (edgeEmbedding e) s(r,v) ∈ liftEdges e E ↔ s(r,v) ∈ E
        exact mem_map' _
      let P (v : V) := cell v = y ∧ s(u,v) ∈ liftEdges e E
      let Q (v : W) := v.1 = z ∧ s(r,v) ∈ E
      have hSets : @filter V P (fun v => Classical.propDecidable (P v)) univ =
          (@filter W Q (fun v => Classical.propDecidable (Q v)) univ).map e := by
        ext v
        simp only [mem_filter,mem_univ,true_and,mem_map,P,Q]
        constructor
        · intro ⟨hv,he⟩
          let w : W := ⟨⟨cell v,(hEnds he).2⟩,⟨v,rfl⟩⟩
          exact ⟨w,⟨Subtype.ext hv,(hEdges w).mp he⟩,rfl⟩
        · rintro ⟨w,⟨hw,he⟩,rfl⟩
          exact ⟨(placement_scale_embed_cell current w).trans (congrArg Subtype.val hw),
            (hEdges w).mpr he⟩
      have h := congrArg Finset.card hSets
      rw [card_map] at h
      unfold placementDirectedDegree
      rw [reserve_filter_classical (univ : Finset V) _ _,reserve_filter_classical (univ : Finset W) _ _]
      exact h
    · rw [dite_eq_right hy,placementDirectedDegree]
      apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
      intro v hv
      simp only [mem_filter,mem_univ,true_and] at hv
      exact hy (hv.1 ▸ (hEnds hv.2).2)
  · rw [dite_eq_right hu,placementDirectedDegree]
    apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro v hv
    simp only [mem_filter,mem_univ,true_and] at hv
    exact hu (hEnds hv.2).1

/-- Exact bulk degrees on the scale become the exact original bulk
degrees after lifting the same physical edges. -/
theorem placement_lift_scale_bulk_degrees (current : Finset C)
    (E : Finset (Sym2 (PlacementScaleVertex cell current)))
    (demand : J → PlacementDemand cell) (bulk : J → Prop)
    (hInside : ∀ i, bulk i → ∀ x, (demand i).Contains x → x ∈ current)
    (hLocal : ∀ u (y : PlacementScaleCell current), placementDirectedDegree Sigma.fst E u y =
      ∑ i : {i // bulk i}, (placementScaleBulkDemand demand bulk current hInside i).directedLoad u y) :
    ∀ u y, placementDirectedDegree cell (liftEdges (placementScaleEmbed cell current) E) u y =
      ∑ i ∈ univ.filter bulk, (demand i).directedLoad u y := by
  intro u y
  rw [placement_lift_scale_directed_degree]
  by_cases hu : cell u ∈ current
  · rw [dite_eq_left hu]
    by_cases hy : y ∈ current
    · rw [dite_eq_left hy,hLocal]
      calc
        _ = ∑ i : {i // bulk i}, (demand i.1).directedLoad u y := by
          apply sum_congr rfl
          intro i _
          exact placement_on_scale_directed_load (demand i.1) current _ _ _ _ _
        _ = _ := (sum_subtype _ (fun i => by simp) (fun i => (demand i).directedLoad u y)).symm
    · rw [dite_eq_right hy]
      symm
      apply sum_eq_zero
      intro i hi
      exact ite_eq_right (fun h => hy (hInside i (mem_filter.mp hi).2 y h.1))
  · rw [dite_eq_right hu]
    symm
    apply sum_eq_zero
    intro i hi
    have hOutside : ¬ (demand i).Contains (cell u) :=
      fun h => hu (hInside i (mem_filter.mp hi).2 _ h)
    simp [(demand i).degree_eq_zero_outside u hOutside,PlacementDemand.directedLoad]

#print axioms placement_lift_scale_directed_degree
#print axioms placement_lift_scale_bulk_degrees

end

end DLP.PaperC
