import ThreeBlockPlacementBulkRecords
import RequestProject.TypedTriangle.PaschAmbientCellModes

namespace DLP.PaperC

open Finset TypedTriangle TypedTriangle.Pasch.AmbientBank
open scoped Classical

noncomputable section

variable {V W I I' C : Type} [Fintype V] [Fintype W]

/-- A face with the required signature admits the original ordering
used in the placement record. -/
theorem PlacementDemand.allows_of_signature {cell : V → C}
    (d : PlacementDemand cell) (H : Host V I) (F : Set (Multiset I))
    (hAllows : d.Allows H F) (T : Finset V) (hc : T.card = 3)
    (hSignature : T.val.map cell = d.signature) : IsAllowed H F T := by
  have exists_in_cell (x : C) (hx : d.Contains x) : ∃ u ∈ T, cell u = x := by
    have hm : x ∈ T.val.map cell := hSignature.symm ▸ (d.mem_signature x).mpr hx
    exact Multiset.mem_map.mp hm
  obtain ⟨a,ha,hA⟩ := exists_in_cell d.x (Or.inl rfl)
  obtain ⟨b,hb,hB⟩ := exists_in_cell d.y (Or.inr (Or.inl rfl))
  obtain ⟨c,hc',hC⟩ := exists_in_cell d.z (Or.inr (Or.inr rfl))
  have hab : a ≠ b := fun h => d.xy (hA.symm.trans ((congrArg cell h).trans hB))
  have hac : a ≠ c := fun h => d.xz (hA.symm.trans ((congrArg cell h).trans hC))
  have hbc : b ≠ c := fun h => d.yz (hB.symm.trans ((congrArg cell h).trans hC))
  have he : ({a,b,c} : Finset V) = T := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc'
    · rw [hc]
      simp [hab,hac,hbc]
  exact he ▸ hAllows a b c hA hB hC

/-- Lift a decomposition along an embedding whose mapped triangles
are permitted in the target. The label types may differ. -/
theorem placement_lift_decomposition
    (H : Host V I) (H' : Host W I') (F : Set (Multiset I)) (F' : Set (Multiset I'))
    (e : V ↪ W) {E : Finset (Sym2 V)} {D : Finset (Finset V)}
    (hD : IsDecomposition H F E D)
    (hFace : ∀ T ∈ D, IsAllowed H' F' (T.map e)) :
    IsDecomposition H' F' (liftEdges e E) (D.image (fun T => T.map e)) := by
  refine ⟨?_,?_,?_⟩
  · intro T hT
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    exact hFace U hU
  · intro T hT U hU hne
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hT
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hU
    change Disjoint (triEdges (Q.map e)) (triEdges (R.map e))
    rw [triEdges_lift,triEdges_lift]
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨a,ha,hea⟩ := mem_map.mp hs
    obtain ⟨b,hb,heb⟩ := mem_map.mp ht
    have he := (edgeEmbedding e).injective (hea.trans heb.symm)
    exact disjoint_left.mp (hD.2.1 hQ hR (fun h => hne (congrArg (fun T => T.map e) h))) ha (he ▸ hb)
  · ext s
    simp only [liftEdges,mem_map,mem_biUnion,mem_image]
    constructor
    · rintro ⟨T,⟨U,hU,rfl⟩,he⟩
      rw [triEdges_lift] at he
      obtain ⟨a,ha,rfl⟩ := mem_map.mp he
      exact ⟨a,hD.subset hU ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      rw [← hD.2.2] at ha
      obtain ⟨T,hT,he⟩ := mem_biUnion.mp ha
      exact ⟨T.map e,⟨T,hT,rfl⟩,by rw [triEdges_lift]; exact mem_map.mpr ⟨a,he,rfl⟩⟩

#print axioms PlacementDemand.allows_of_signature
#print axioms placement_lift_decomposition

end

end DLP.PaperC
