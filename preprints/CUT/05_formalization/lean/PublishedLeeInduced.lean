module

public import DLP.TypedEncoding
public import DLP.Trades
public import PublishedLeeOutsideFaces

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical TypedTriangle

variable {V : Type*} [Fintype V]

def sliceEmbedding (S : Finset V) : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩

/-- The induced complex keeps exactly the permitted faces on the retained vertices. -/
def inducedComplex (C : Complex V) (S : Finset V) : Complex ↥S where
  graph := C.graph.comap (sliceEmbedding S)
  faces := (univ : Finset ↥S).powerset.filter fun T => T.map (sliceEmbedding S) ∈ C.faces
  face_valid T hT := by
    have h := C.face_valid _ (mem_filter.mp hT).2
    refine ⟨?_, by simpa only [card_map] using h.card_eq⟩
    intro x hx y hy hxy
    exact h.isClique (mem_map.mpr ⟨x, hx, rfl⟩) (mem_map.mpr ⟨y, hy, rfl⟩)
      ((sliceEmbedding S).injective.ne hxy)

omit [Fintype V] in
theorem inducedComplex_face (C : Complex V) (S : Finset V) (T : Finset ↥S) :
    T ∈ (inducedComplex C S).faces ↔ T.map (sliceEmbedding S) ∈ C.faces := by
  change T ∈ (univ : Finset ↥S).powerset.filter _ ↔ _
  simp only [mem_filter, mem_powerset, subset_univ, true_and]

theorem inducedComplex_link (C : Complex V) (S : Finset V) [DecidableEq ↥S] (u v : ↥S) :
    ((inducedComplex C S).link u v).map (sliceEmbedding S) = (C.link u.val v.val) ∩ S := by
  have htri (w : ↥S) : (inducedComplex C S).Tri u v w ↔ C.Tri u.val v.val w.val := by
    unfold Complex.Tri
    rw [inducedComplex_face]
    simp [sliceEmbedding]
  ext w
  simp only [mem_map, Complex.mem_link, mem_inter, htri]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x.property⟩
  · rintro ⟨hw, hs⟩
    exact ⟨⟨w, hs⟩, hw, rfl⟩

/-- Deleting vertices costs at most their number from each retained link. -/
theorem inducedComplex_link_lower (C : Complex V) (S : Finset V) [DecidableEq ↥S] (u v : ↥S) :
    ((C.link u.val v.val).card : ℝ) - (univ \ S).card ≤
      (((inducedComplex C S).link u v).card : ℝ) := by
  have h : C.link u.val v.val \ (univ \ S) = (C.link u.val v.val) ∩ S := by
    ext w
    simp
  have hh := card_sdiff_lower (C.link u.val v.val) (univ \ S)
  rw [h, ← inducedComplex_link C S u v, card_map] at hh
  exact hh

omit [Fintype V] in
private theorem triEdges_map {U : Type*} (L : U ↪ V) (T : Finset U) :
    triEdges (T.map L) = (triEdges T).map L.sym2Map := by
  rw [DLP.Trades.triEdges_embedding, map_eq_image]
  rfl

/-- The literal faces and edges of an induced decomposition lift to the ambient complex. -/
theorem inducedComplex_decomposition (C : Complex V) (S : Finset V)
    {E : Finset (Sym2 ↥S)} {D : Finset (Finset ↥S)}
    (hD : IsDecomposition (DLP.TypedEncoding.host (inducedComplex C S))
      (DLP.TypedEncoding.types (inducedComplex C S)) E D) :
    IsDecomposition (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C)
      (E.map (sliceEmbedding S).sym2Map) (D.map (Finset.mapEmbedding (sliceEmbedding S)).toEmbedding) := by
  let e := sliceEmbedding S
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hT
    exact (DLP.TypedEncoding.isAllowed_iff C _).mpr ((inducedComplex_face C S A).mp
      ((DLP.TypedEncoding.isAllowed_iff (inducedComplex C S) _).mp (hD.1 A hA)))
  · intro T hT U hU hne
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hT
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hU
    change Disjoint (triEdges (A.map e)) (triEdges (B.map e))
    rw [triEdges_map, triEdges_map]
    apply disjoint_left.mpr
    intro d hdA hdB
    obtain ⟨a, ha, hae⟩ := mem_map.mp hdA
    obtain ⟨b, hb, hbe⟩ := mem_map.mp hdB
    have hab := e.sym2Map.injective (hae.trans hbe.symm)
    exact disjoint_left.mp (hD.2.1 hA hB (fun h => hne (congrArg _ h))) ha (hab ▸ hb)
  · ext d
    constructor
    · intro hd
      obtain ⟨T, hT, hdT⟩ := mem_biUnion.mp hd
      obtain ⟨A, hA, rfl⟩ := mem_map.mp hT
      change d ∈ triEdges (A.map e) at hdT
      rw [triEdges_map] at hdT
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hdT
      exact mem_map.mpr ⟨a, hD.subset hA ha, rfl⟩
    · intro hd
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hd
      obtain ⟨A, hA, ha⟩ := hD.exists_mem ha
      refine mem_biUnion.mpr ⟨A.map e, mem_map.mpr ⟨A,hA,rfl⟩, ?_⟩
      rw [triEdges_map]
      exact mem_map.mpr ⟨a, ha, rfl⟩

end DLP.Published.Lee

#print axioms DLP.Published.Lee.inducedComplex_link
#print axioms DLP.Published.Lee.inducedComplex_link_lower
#print axioms DLP.Published.Lee.inducedComplex_decomposition
