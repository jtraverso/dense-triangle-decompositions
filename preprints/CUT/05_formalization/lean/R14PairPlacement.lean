module

public import DLP.Trades
public import DLP.TypedEncoding
public import R15AlgebraCandidate

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private def finiteTriEdges (T : Finset (Fin 6)) : Finset (Sym2 (Fin 6)) :=
  T.sym2.filter (fun e => ¬e.IsDiag)

private theorem finiteTriEdges_eq (T : Finset (Fin 6)) : finiteTriEdges T = triEdges T := by
  ext e
  simp [finiteTriEdges,triEdges]

private def offFaces : Finset (Finset (Fin 6)) := Round15.pairOff.toFinset

private def onFaces : Finset (Finset (Fin 6)) := Round15.pairOn.toFinset

private def privateEdges : Finset (Sym2 (Fin 6)) := offFaces.biUnion finiteTriEdges

private def rootEdges : Finset (Sym2 (Fin 6)) :=
  finiteTriEdges {0,1,2} ∪ finiteTriEdges {0,4,5}

private theorem off_pairwise : (offFaces : Set (Finset (Fin 6))).PairwiseDisjoint triEdges := by
  have h : ∀ T ∈ offFaces, ∀ U ∈ offFaces,
      T ≠ U → Disjoint (finiteTriEdges T) (finiteTriEdges U) := by decide +kernel
  intro T hT U hU hne
  simpa only [finiteTriEdges_eq] using h T hT U hU hne

private theorem on_pairwise : (onFaces : Set (Finset (Fin 6))).PairwiseDisjoint triEdges := by
  have h : ∀ T ∈ onFaces, ∀ U ∈ onFaces,
      T ≠ U → Disjoint (finiteTriEdges T) (finiteTriEdges U) := by decide +kernel
  intro T hT U hU hne
  simpa only [finiteTriEdges_eq] using h T hT U hU hne

private theorem off_cover : offFaces.biUnion triEdges = privateEdges := by
  rw [privateEdges,show finiteTriEdges = triEdges from funext finiteTriEdges_eq]

private theorem private_disjoint_roots : Disjoint privateEdges rootEdges := by decide +kernel

private theorem on_cover : onFaces.biUnion triEdges = privateEdges ∪ rootEdges := by
  have h : onFaces.biUnion finiteTriEdges = privateEdges ∪ rootEdges := by decide +kernel
  have he : finiteTriEdges = triEdges := funext finiteTriEdges_eq
  simpa only [he] using h

private theorem private_card : privateEdges.card = 6 := by decide +kernel

/-- The private edge set of the pair gadget in physical coordinates. -/
def pairPrivateEdges (b c x y z : V) : Finset (Sym2 V) :=
  {s(x,b),s(x,c),s(x,y),s(x,z),s(b,z),s(c,y)}

private theorem embedded_private_edges (ι : Fin 6 ↪ V) :
    Trades.embeddedEdges ι privateEdges = pairPrivateEdges (ι 1) (ι 2) (ι 3) (ι 4) (ι 5) := by
  have h : privateEdges = {s(3,1),s(3,2),s(3,4),s(3,5),s(1,5),s(2,4)} := by decide +kernel
  rw [h]
  ext e
  simp only [Trades.embeddedEdges,pairPrivateEdges,mem_image,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,rfl | rfl | rfl | rfl | rfl | rfl,hj⟩ <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_,Or.inl rfl,rfl⟩
    · exact ⟨_,Or.inr (Or.inl rfl),rfl⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),rfl⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inl rfl))),rfl⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),rfl⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),rfl⟩

/-- R14's pair gadget in the original host. The two root triangles
are graph triangles and need not be allowed faces. -/
theorem pair_gadget_placement_explicit (C : Complex V) (ι : Fin 6 ↪ V)
    (hoff₁ : C.Tri (ι 3) (ι 1) (ι 5)) (hoff₂ : C.Tri (ι 3) (ι 4) (ι 2))
    (hon₁ : C.Tri (ι 0) (ι 1) (ι 5)) (hon₂ : C.Tri (ι 0) (ι 4) (ι 2))
    (hon₃ : C.Tri (ι 3) (ι 1) (ι 2)) (hon₄ : C.Tri (ι 3) (ι 4) (ι 5)) :
    ∃ J : Finset (Sym2 V), J = pairPrivateEdges (ι 1) (ι 2) (ι 3) (ι 4) (ι 5) ∧ J.card = 6 ∧
      Disjoint J (triEdges {ι 0,ι 1,ι 2} ∪ triEdges {ι 0,ι 4,ι 5}) ∧
      (∃ P, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) J P) ∧
      (∃ P, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (J ∪ (triEdges {ι 0,ι 1,ι 2} ∪ triEdges {ι 0,ι 4,ι 5})) P) := by
  have hJoin (S T : Finset (Sym2 (Fin 6))) : Trades.embeddedEdges ι (S ∪ T) =
      Trades.embeddedEdges ι S ∪ Trades.embeddedEdges ι T := by
    ext e
    simp only [Trades.embeddedEdges,mem_union,mem_image]
    constructor
    · rintro ⟨j,hj | hj,he⟩
      · exact Or.inl ⟨j,hj,he⟩
      · exact Or.inr ⟨j,hj,he⟩
    · rintro (⟨j,hj,he⟩ | ⟨j,hj,he⟩)
      · exact ⟨j,Or.inl hj,he⟩
      · exact ⟨j,Or.inr hj,he⟩
  have hroot : Trades.embeddedEdges ι rootEdges =
      triEdges {ι 0,ι 1,ι 2} ∪ triEdges {ι 0,ι 4,ι 5} := by
    have h (a b c : Fin 6) : Trades.embeddedEdges ι (finiteTriEdges {a,b,c}) =
        triEdges {ι a,ι b,ι c} := by
      rw [finiteTriEdges_eq,← Trades.triEdges_embedding]
      simp
    rw [rootEdges,hJoin,h,h]
  let J := Trades.embeddedEdges ι privateEdges
  refine ⟨J,embedded_private_edges ι,?_,?_,?_,?_⟩
  · change (Trades.embeddedEdges ι privateEdges).card = 6
    let e : Sym2 (Fin 6) ↪ Sym2 V := ⟨Sym2.map ι,Sym2.map.injective ι.injective⟩
    have hmap : Trades.embeddedEdges ι privateEdges = privateEdges.map e := by
      ext j
      simp only [Trades.embeddedEdges,mem_image,mem_map] <;> rfl
    rw [hmap,card_map,private_card]
  · rw [← hroot]
    exact Trades.embeddedEdges_disjoint ι private_disjoint_roots
  · refine ⟨_, Trades.decomposition_embedding ι _ _ off_pairwise off_cover ?_⟩
    intro T hT
    apply (TypedEncoding.isAllowed_iff C _).mpr
    simp only [offFaces,Round15.pairOff,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,
      mem_insert,mem_singleton] at hT
    rcases hT with rfl | rfl
    · simpa [Complex.Tri] using hoff₁
    · simpa [Complex.Tri] using hoff₂
  · have hgraph : Trades.embeddedEdges ι (privateEdges ∪ rootEdges) =
        J ∪ (triEdges {ι 0,ι 1,ι 2} ∪ triEdges {ι 0,ι 4,ι 5}) := by
      rw [← hroot]
      exact hJoin _ _
    rw [← hgraph]
    refine ⟨_, Trades.decomposition_embedding ι _ _ on_pairwise on_cover ?_⟩
    intro T hT
    apply (TypedEncoding.isAllowed_iff C _).mpr
    simp only [onFaces,Round15.pairOn,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,
      mem_insert,mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · simpa [Complex.Tri] using hon₁
    · simpa [Complex.Tri] using hon₂
    · simpa [Complex.Tri] using hon₃
    · simpa [Complex.Tri] using hon₄

theorem pair_gadget_placement (C : Complex V) (ι : Fin 6 ↪ V)
    (hoff₁ : C.Tri (ι 3) (ι 1) (ι 5)) (hoff₂ : C.Tri (ι 3) (ι 4) (ι 2))
    (hon₁ : C.Tri (ι 0) (ι 1) (ι 5)) (hon₂ : C.Tri (ι 0) (ι 4) (ι 2))
    (hon₃ : C.Tri (ι 3) (ι 1) (ι 2)) (hon₄ : C.Tri (ι 3) (ι 4) (ι 5)) :
    ∃ J : Finset (Sym2 V), J.card = 6 ∧
      Disjoint J (triEdges {ι 0,ι 1,ι 2} ∪ triEdges {ι 0,ι 4,ι 5}) ∧
      (∃ P, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) J P) ∧
      (∃ P, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (J ∪ (triEdges {ι 0,ι 1,ι 2} ∪ triEdges {ι 0,ι 4,ι 5})) P) := by
  obtain ⟨J,_,hJ⟩ := pair_gadget_placement_explicit C ι hoff₁ hoff₂ hon₁ hon₂ hon₃ hon₄
  exact ⟨J,hJ⟩

end
end DLP.Round14

#print axioms DLP.Round14.pair_gadget_placement
#print axioms DLP.Round14.pair_gadget_placement_explicit
