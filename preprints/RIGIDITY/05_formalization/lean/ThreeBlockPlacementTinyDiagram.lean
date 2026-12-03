import ThreeBlockPlacementDemand

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type} [Fintype V] {cell : V → C}

/-- A tiny diagram can be restricted to any one of its types. Its
count and vertex incidences are the physical records of that type. -/
theorem placement_realizes_tiny_type (H : Host V I) (F : Set (Multiset I)) (P : PlacementDemand cell)
    (D : Finset (Finset V)) (hD : IsDecomposition H F (D.biUnion triEdges) D)
    (part : Finset (Finset V)) (hPart : part ⊆ D)
    (hType : ∀ T ∈ part, T.image cell = {P.x,P.y,P.z}) (hCount : part.card = P.count)
    (hDegree : ∀ u, (part.filter (fun T => u ∈ T)).card = P.degree u) :
    P.Realizes H F part := by
  refine ⟨⟨fun T hT => hD.1 T (hPart hT),?_,rfl⟩,hCount,?_,?_,?_,?_⟩
  · intro T hT U hU hne
    exact hD.2.1 (hPart hT) (hPart hU) hne
  · intro u hu
    have hy : P.second u = 0 := Nat.eq_zero_of_not_pos (fun h => P.xy (hu.symm.trans (P.secondSupport u h)))
    have hz : P.third u = 0 := Nat.eq_zero_of_not_pos (fun h => P.xz (hu.symm.trans (P.thirdSupport u h)))
    simpa [PlacementDemand.degree,hy,hz] using hDegree u
  · intro u hu
    have hx : P.first u = 0 := Nat.eq_zero_of_not_pos (fun h => P.xy ((P.firstSupport u h).symm.trans hu))
    have hz : P.third u = 0 := Nat.eq_zero_of_not_pos (fun h => P.yz (hu.symm.trans (P.thirdSupport u h)))
    simpa [PlacementDemand.degree,hx,hz] using hDegree u
  · intro u hu
    have hx : P.first u = 0 := Nat.eq_zero_of_not_pos (fun h => P.xz ((P.firstSupport u h).symm.trans hu))
    have hy : P.second u = 0 := Nat.eq_zero_of_not_pos (fun h => P.yz ((P.secondSupport u h).symm.trans hu))
    simpa [PlacementDemand.degree,hx,hy] using hDegree u
  · intro T hT
    have pick (c : C) (hc : c ∈ ({P.x,P.y,P.z} : Finset C)) := mem_image.mp ((hType T hT).symm ▸ hc)
    obtain ⟨u,hu,hxu⟩ := pick P.x (by simp)
    obtain ⟨v,hv,hyv⟩ := pick P.y (by simp)
    obtain ⟨w,hw,hzw⟩ := pick P.z (by simp)
    have huv : u ≠ v := fun h => P.xy (hxu.symm.trans ((congrArg cell h).trans hyv))
    have huw : u ≠ w := fun h => P.xz (hxu.symm.trans ((congrArg cell h).trans hzw))
    have hvw : v ≠ w := fun h => P.yz (hyv.symm.trans ((congrArg cell h).trans hzw))
    have hSub : ({u,v,w} : Finset V) ⊆ T := by
      intro a ha
      rcases (show a = u ∨ a = v ∨ a = w by simpa using ha) with rfl | rfl | rfl
      · exact hu
      · exact hv
      · exact hw
    have hCard : ({u,v,w} : Finset V).card = 3 :=
      card_eq_three.mpr ⟨u,v,w,huv,huw,hvw,rfl⟩
    have hLe : T.card ≤ ({u,v,w} : Finset V).card := by
      rw [hCard]
      exact (hD.1 T (hPart hT)).1.le
    have hEq := eq_of_subset_of_card_le hSub hLe
    exact ⟨u,v,w,hEq.symm,hxu,hyv,hzw⟩

#print axioms placement_realizes_tiny_type

end

end DLP.PaperC
