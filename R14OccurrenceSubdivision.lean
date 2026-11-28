module

public import R14SwitchLocalDecompositions
public import R14SwitchModes

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round11

noncomputable section
open Classical

variable {V : Type} [Fintype V]

def switchWedgeFaces (u v : V) (p : V × V × V) : Finset (Finset V) := {{u,v,p.1}}

def switchRouteFaces (u v : V) (p : V × V × V) : Finset (Finset V) :=
  {{u,p.1,p.2.1}} ∪ {{v,p.1,p.2.2}}

private theorem biUnion_union_family {ι E : Type*} [Fintype ι] [DecidableEq E]
    (A B : ι → Finset E) : univ.biUnion (fun i => A i ∪ B i) = univ.biUnion A ∪ univ.biUnion B := by
  ext e
  simp only [mem_biUnion,mem_univ,true_and,mem_union]
  exact exists_or

set_option maxHeartbeats 1900000 in
/-- Assemble the three subdivisions of a triangle occurrence into its
two local families. The face sets use the reference orientation of
each matched route, and the roots use physical unoriented edges. -/
theorem occurrence_subdivision_modes (C : Complex V) (S : Finset V)
    (T : Finset V) (u v : Fin 3 → V) (p : Fin 3 → V × V × V)
    (hS : ∀ i, u i ∈ S ∧ v i ∈ S)
    (hRoot : univ.biUnion (fun i => ({s(u i,v i)} : Finset (Sym2 V))) = triEdges T)
    (hRootInj : Function.Injective (fun i => s(u i,v i)))
    (hAux : ∀ i, Disjoint (subdivisionAux (p i)) S)
    (hFresh : ∀ i j, i ≠ j → Disjoint (subdivisionAux (p i)) (subdivisionAux (p j)))
    (hParts : ∀ i, [u i,v i,(p i).1,(p i).2.1,(p i).2.2].Nodup ∧
      C.graph.IsNClique 3 ({u i,v i,(p i).1} : Finset V) ∧
      C.graph.IsNClique 3 ({u i,(p i).1,(p i).2.1} : Finset V) ∧
      C.graph.IsNClique 3 ({v i,(p i).1,(p i).2.2} : Finset V)) :
    let H := TypedEncoding.host (ordinaryComplex C)
    let F := TypedEncoding.types (ordinaryComplex C)
    let W := univ.biUnion (fun i => switchWedgeEdges (u i) (v i) (p i).1)
    let P := univ.biUnion (fun i => switchRouteEdges (u i) (v i) (p i))
    let D₀ := univ.biUnion (fun i => switchWedgeFaces (u i) (v i) (p i))
    let D₁ := univ.biUnion (fun i => switchRouteFaces (u i) (v i) (p i))
    IsDecomposition H F (triEdges T ∪ W) D₀ ∧ IsDecomposition H F (W ∪ P) D₁ ∧
      Disjoint (triEdges T) (W ∪ P) ∧ Disjoint W P ∧
      ∀ mark, decompositionParity mark D₁ - decompositionParity mark D₀ =
        ∑ i, (decompositionParity mark (switchRouteFaces (u i) (v i) (p i)) -
          decompositionParity mark (switchWedgeFaces (u i) (v i) (p i))) := by
  intro H F W P D₀ D₁
  let R (i : Fin 3) : Finset (Sym2 V) := {s(u i,v i)}
  let A (i : Fin 3) := switchWedgeEdges (u i) (v i) (p i).1
  let B (i : Fin 3) := switchRouteEdges (u i) (v i) (p i)
  let U₀ (i : Fin 3) := switchWedgeFaces (u i) (v i) (p i)
  let U₁ (i : Fin 3) := switchRouteFaces (u i) (v i) (p i)
  have h₀ (i : Fin 3) : IsDecomposition H F (R i ∪ A i) (U₀ i) :=
    (switch_subdivision_modes C (hParts i).1 (hParts i).2.1 (hParts i).2.2.1 (hParts i).2.2.2).1
  have h₁ (i : Fin 3) : IsDecomposition H F (A i ∪ B i) (U₁ i) :=
    (switch_subdivision_modes C (hParts i).1 (hParts i).2.1 (hParts i).2.2.1 (hParts i).2.2.2).2
  have hFreshEdge (i : Fin 3) {e : Sym2 V} (he : e ∈ A i ∪ B i) :
      ∃ z ∈ e, z ∈ subdivisionAux (p i) := by
    rcases mem_union.mp he with hw | hp
    · have hh : e = s(u i,(p i).1) ∨ e = s(v i,(p i).1) := by
        simpa only [A,switchWedgeEdges,mem_insert,mem_singleton] using hw
      rcases hh with rfl | rfl <;> exact ⟨(p i).1,by simp,by simp [subdivisionAux]⟩
    · exact switchRoute_has_aux hp
  have hSupport (i : Fin 3) {e : Sym2 V} (he : e ∈ A i ∪ B i) {z : V} (hz : z ∈ e) :
      z ∈ S ∨ z ∈ subdivisionAux (p i) := by
    rcases mem_union.mp he with hw | hp
    · rcases switchWedge_vertex_support hw hz with hz' | hz' | hz'
      · exact Or.inl (hz' ▸ (hS i).1)
      · exact Or.inl (hz' ▸ (hS i).2)
      · exact Or.inr (hz' ▸ (by simp [subdivisionAux]))
    · rcases switchRoute_vertex_support hp hz with hz' | hz' | hz'
      · exact Or.inl (hz' ▸ (hS i).1)
      · exact Or.inl (hz' ▸ (hS i).2)
      · exact Or.inr hz'
  have hRAB (i j : Fin 3) : Disjoint (R i) (A j ∪ B j) := by
    apply Finset.disjoint_left.mpr
    intro e he hj
    obtain ⟨z,hze,hz⟩ := hFreshEdge j hj
    have he' : e = s(u i,v i) := mem_singleton.mp he
    rw [he',Sym2.mem_iff] at hze
    exact Finset.disjoint_left.mp (hAux j) hz (hze.elim (fun hh => hh.symm ▸ (hS i).1)
      (fun hh => hh.symm ▸ (hS i).2))
  have hAB (i j : Fin 3) (hij : i ≠ j) : Disjoint (A i ∪ B i) (A j ∪ B j) := by
    apply Finset.disjoint_left.mpr
    intro e he hj
    obtain ⟨z,hze,hz⟩ := hFreshEdge i he
    exact (hSupport j hj hze).elim (Finset.disjoint_left.mp (hAux i) hz)
      (Finset.disjoint_left.mp (hFresh i j hij) hz)
  have hAB₀ (i j : Fin 3) : Disjoint (A i) (B j) := by
    by_cases hij : i = j
    · subst j
      exact switchWedge_route_disjoint (hParts i).1
    · exact (hAB i j hij).mono subset_union_left subset_union_right
  have h₀dis (i j : Fin 3) (hij : i ≠ j) : Disjoint (R i ∪ A i) (R j ∪ A j) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨by simpa [R] using hRootInj.ne hij, (hRAB i j).mono_right subset_union_left⟩,
      disjoint_union_right.mpr ⟨((hRAB j i).mono_right subset_union_left).symm,
        (hAB i j hij).mono subset_union_left subset_union_left⟩⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hh := isDecomposition_biUnion univ (fun i => R i ∪ A i) U₀ (fun i _ => h₀ i)
      (fun i _ j _ => h₀dis i j)
    rw [biUnion_union_family,hRoot] at hh
    exact hh
  · have hh := isDecomposition_biUnion univ (fun i => A i ∪ B i) U₁ (fun i _ => h₁ i)
      (fun i _ j _ => hAB i j)
    rw [biUnion_union_family] at hh
    exact hh
  · rw [← hRoot,← biUnion_union_family A B]
    rw [disjoint_biUnion_left]
    intro i _
    rw [disjoint_biUnion_right]
    exact fun j _ => hRAB i j
  · change Disjoint (univ.biUnion A) (univ.biUnion B)
    rw [disjoint_biUnion_left]
    intro i _
    rw [disjoint_biUnion_right]
    exact fun j _ => hAB₀ i j
  · intro mark
    change decompositionParity mark (univ.biUnion U₁) - decompositionParity mark (univ.biUnion U₀) = _
    rw [decompositionParity_biUnion mark _ U₁ h₁ hAB,
      decompositionParity_biUnion mark _ U₀ h₀ h₀dis]
    exact (sum_sub_distrib (fun i => decompositionParity mark (U₁ i))
      (fun i => decompositionParity mark (U₀ i))).symm

/-- The subdivision data retained by the routing step for one
occurrence. `support` will be protected during absorber placement. -/
structure OccurrenceSubdivision (C : Complex V) (T : Finset V) (P : Finset (Sym2 V)) (support : Finset V) where
  wedge : Finset (Sym2 V)
  before : Finset (Finset V)
  after : Finset (Finset V)
  before_mode : IsDecomposition (TypedEncoding.host (ordinaryComplex C))
    (TypedEncoding.types (ordinaryComplex C)) (triEdges T ∪ wedge) before
  after_mode : IsDecomposition (TypedEncoding.host (ordinaryComplex C))
    (TypedEncoding.types (ordinaryComplex C)) (wedge ∪ P) after
  root_disjoint : Disjoint (triEdges T) (wedge ∪ P)
  wedge_disjoint : Disjoint wedge P
  vertex_mem : ∀ e ∈ (triEdges T ∪ wedge) ∪ P, ∀ z ∈ e, z ∈ support

set_option maxHeartbeats 1300000 in
/-- Package the local partitions while retaining the exact sum of the
three subdivision contributions. -/
theorem occurrence_subdivision_on_support (C : Complex V) (S W : Finset V) (hSW : S ⊆ W)
    (T : Finset V) (u v : Fin 3 → V) (p : Fin 3 → V × V × V)
    (hS : ∀ i, u i ∈ S ∧ v i ∈ S)
    (hRoot : univ.biUnion (fun i => ({s(u i,v i)} : Finset (Sym2 V))) = triEdges T)
    (hRootInj : Function.Injective (fun i => s(u i,v i)))
    (hAux : ∀ i, subdivisionAux (p i) ⊆ W ∧ Disjoint (subdivisionAux (p i)) S)
    (hFresh : ∀ i j, i ≠ j → Disjoint (subdivisionAux (p i)) (subdivisionAux (p j)))
    (hParts : ∀ i, [u i,v i,(p i).1,(p i).2.1,(p i).2.2].Nodup ∧
      C.graph.IsNClique 3 ({u i,v i,(p i).1} : Finset V) ∧
      C.graph.IsNClique 3 ({u i,(p i).1,(p i).2.1} : Finset V) ∧
      C.graph.IsNClique 3 ({v i,(p i).1,(p i).2.2} : Finset V)) :
    ∃ U : OccurrenceSubdivision C T (univ.biUnion (fun i => switchRouteEdges (u i) (v i) (p i))) W,
      ∀ mark, decompositionParity mark U.after - decompositionParity mark U.before =
        ∑ i, (decompositionParity mark (switchRouteFaces (u i) (v i) (p i)) -
          decompositionParity mark (switchWedgeFaces (u i) (v i) (p i))) := by
  obtain ⟨h₀,h₁,hr,hw,hMark⟩ := occurrence_subdivision_modes C S T u v p hS hRoot hRootInj
    (fun i => (hAux i).2) hFresh hParts
  refine ⟨⟨_,_,_,h₀,h₁,hr,hw,?_⟩,hMark⟩
  intro e he z hz
  simp only [mem_union,← hRoot,mem_biUnion,mem_univ,true_and,mem_singleton] at he
  rcases he with (⟨i,rfl⟩ | ⟨i,hi⟩) | ⟨i,hi⟩
  · exact hSW ((Sym2.mem_iff.mp hz).elim (fun hh => hh.symm ▸ (hS i).1) (fun hh => hh.symm ▸ (hS i).2))
  · rcases switchWedge_vertex_support hi hz with rfl | rfl | rfl
    · exact hSW (hS i).1
    · exact hSW (hS i).2
    · exact (hAux i).1 (by simp [subdivisionAux])
  · rcases switchRoute_vertex_support hi hz with rfl | rfl | hh
    · exact hSW (hS i).1
    · exact hSW (hS i).2
    · exact (hAux i).1 hh

end
end DLP.Round14

#print axioms DLP.Round14.occurrence_subdivision_modes
#print axioms DLP.Round14.occurrence_subdivision_on_support
