module

public import R08LinearLoss
public import RequestProject.TypedTriangle.RobustHinge
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.Round8
open Finset TypedTriangle

variable {V : Type*} [DecidableEq V]

private theorem triEdges_inter (T U : Finset V) :
    triEdges (T ∩ U) = triEdges T ∩ triEdges U := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_inter,mem_triEdges]
    tauto

private theorem physical_triangle_inter_le_one {T U : Finset V}
    (hT : T.card = 3) (hU : U.card = 3) (hTU : T ≠ U) :
    (triEdges T ∩ triEdges U).card ≤ 1 := by
  have hc : (T ∩ U).card ≤ 2 := by
    have hle := card_le_card (inter_subset_left : T ∩ U ⊆ T)
    by_contra! hc
    have hh : (T ∩ U).card = 3 := by omega
    have ht : T ∩ U = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hu : T ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hTU (ht.symm.trans hu)
  rw [← triEdges_inter,TypedTriangle.card_triEdges]
  exact (Nat.choose_le_choose 2 hc).trans (by decide)

/-- Actual triangle edge boundaries form a linear triple system
at every subfamily of the live allowed faces. -/
theorem physical_live_triangle_system (P : Finset (Finset V))
    (hP : ∀ T ∈ P, T.card = 3) :
    (∀ T ∈ P.image triEdges, T.card = 3) ∧
    ∀ T ∈ P.image triEdges, ∀ U ∈ P.image triEdges, T ≠ U → (T ∩ U).card ≤ 1 := by
  constructor
  · intro T hT
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hT
    exact card_triEdges_three (hP R hR)
  · intro T hT U hU hne
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hT
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hU
    exact physical_triangle_inter_le_one (hP R hR) (hP S hS)
      (fun h => hne (congrArg triEdges h))

end DLP.Round8

#print axioms DLP.Round8.physical_live_triangle_system
