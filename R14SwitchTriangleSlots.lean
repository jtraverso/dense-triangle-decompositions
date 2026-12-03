module

public import R14SwitchCycleRouting
public import R14SwitchIncidenceTransport

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle Round15

noncomputable section
open Classical

variable {V : Type} [Fintype V]

omit [Fintype V] in
theorem triangle_fin_card (T : Finset V) (h : T.card = 3) : Fintype.card (↥T) = 3 :=
  (Fintype.card_coe T).trans h

/-- A cyclic ordering of the three vertices of a physical triangle. -/
def triangleVertexSlots (T : Finset V) (h : T.card = 3) : Fin 3 ↪ V :=
  (Fintype.equivOfCardEq (α := Fin 3) (β := ↥T)
    ((Fintype.card_fin 3).trans (triangle_fin_card T h).symm)).toEmbedding.trans
    (Function.Embedding.subtype _)

theorem triangleVertexSlots_mem (T : Finset V) (h : T.card = 3) (i : Fin 3) :
    triangleVertexSlots T h i ∈ T := by
  unfold triangleVertexSlots
  exact Subtype.property _

theorem rotate_three_ne : ∀ i : Fin 3, i ≠ finRotate 3 i := by decide

theorem tri_cycle_edges_injective :
    Function.Injective (fun i : Fin 3 => s(i,finRotate 3 i)) := by
  change ∀ i j : Fin 3, s(i,finRotate 3 i) = s(j,finRotate 3 j) → i = j
  decide

/-- The three consecutive sides of the cyclic ordering enumerate all
physical edges of the triangle without duplication. -/
def triangleEdgeSlots (T : Finset V) (h : T.card = 3) : Fin 3 ≃ ↥(triEdges T) := by
  let x := triangleVertexSlots T h
  let f (i : Fin 3) : ↥(triEdges T) :=
    ⟨s(x i,x (finRotate 3 i)),mem_triEdges.mpr
      ⟨triangleVertexSlots_mem T h i,triangleVertexSlots_mem T h (finRotate 3 i),
        x.injective.ne (rotate_three_ne i)⟩⟩
  have hinj : Function.Injective f := by
    intro i j heq
    have hh : s(x i,x (finRotate 3 i)) = s(x j,x (finRotate 3 j)) := congrArg Subtype.val heq
    apply tri_cycle_edges_injective
    apply Sym2.eq_iff.mpr
    rcases Sym2.eq_iff.mp hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨x.injective h₁,x.injective h₂⟩
    · exact Or.inr ⟨x.injective h₁,x.injective h₂⟩
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj,by rw [Fintype.card_fin,Fintype.card_coe,card_triEdges_three h]⟩)

theorem triangleEdgeSlots_edge (T : Finset V) (h : T.card = 3) (i : Fin 3) :
    (triangleEdgeSlots T h i).val = s(triangleVertexSlots T h i,triangleVertexSlots T h (finRotate 3 i)) := rfl

/-- The three slots at each occurrence enumerate the signed incidence
type once, including certificates with repeated physical triangles. -/
def occurrenceSlots (w : Finset V → ℕ) (h : ∀ o : TriangleOccurrence w, o.1.card = 3) :
    (TriangleOccurrence w × Fin 3) ≃ OccurrenceEdge w :=
  (Equiv.sigmaEquivProd (TriangleOccurrence w) (Fin 3)).symm.trans
    (Equiv.sigmaCongrRight (fun o => triangleEdgeSlots o.1 (h o)))

theorem occurrenceSlots_edge (w : Finset V → ℕ)
    (h : ∀ o : TriangleOccurrence w, o.1.card = 3) (o : TriangleOccurrence w) (i : Fin 3) :
    (occurrenceSlots w h (o,i)).2.val =
      s(triangleVertexSlots o.1 (h o) i,triangleVertexSlots o.1 (h o) (finRotate 3 i)) := rfl

end
end DLP.Round14

#print axioms DLP.Round14.occurrenceSlots_edge
