module

public import DLP.Trades
public import RequestProject.TypedTriangle.LinkRobust

@[expose] public section

open Finset TypedTriangle
open scoped Classical BigOperators

noncomputable section

namespace DLP.PaperC.SlackTransfer

variable {V : Type*}

def firstEdge : Finset (Fin 7) := {0, 2}
def secondEdge : Finset (Fin 7) := {1, 3}
def firstFace : Finset (Fin 7) := {0, 1, 2}
def oldFace : Finset (Fin 7) := {1, 3, 5}
def secondFace : Finset (Fin 7) := {0, 1, 3}

/-- The two restrictions concern disjoint edges, but their required
triangles intersect in an edge. Labels 0 through 6 correspond to 1 through 7
in the written proof. -/
def restrictedFaces [Fintype V] (ι : Fin 7 ↪ V) : Finset (Finset V) :=
  (univ.powersetCard 3).filter fun T =>
    (firstEdge.map ι ⊆ T → T = firstFace.map ι) ∧
    (secondEdge.map ι ⊆ T → T = secondFace.map ι)

private theorem keepsMappedFace [Fintype V] (ι : Fin 7 ↪ V) (T : Finset (Fin 7))
    (hcard : T.card = 3)
    (hfirst : firstEdge ⊆ T → T = firstFace) (hsecond : secondEdge ⊆ T → T = secondFace) :
    T.map ι ∈ restrictedFaces ι := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simpa using hcard⟩, ?_, ?_⟩
  · exact fun h => congrArg (Finset.map ι) (hfirst (map_subset_map.mp h))
  · exact fun h => congrArg (Finset.map ι) (hsecond (map_subset_map.mp h))

private def octLabels : Fin 6 ↪ Fin 7 where
  toFun := ![5, 1, 3, 0, 4, 6]
  inj' := by decide

/-- The removed Steiner face is an integer combination of the other
seven octahedral faces. -/
theorem oldFace_mem_lattice [Fintype V] (ι : Fin 7 ↪ V) :
    ind (triEdges (oldFace.map ι)) ∈ DLP.Trades.faceLattice (restrictedFaces ι) := by
  let j := octLabels.trans ι
  have h₁ : ({j 0, j 1, j 5} : Finset V) ∈ restrictedFaces ι := by
    simpa [j, octLabels] using keepsMappedFace ι {5, 1, 6} (by decide) (by decide) (by decide)
  have h₂ : ({j 0, j 4, j 2} : Finset V) ∈ restrictedFaces ι := by
    simpa [j, octLabels] using keepsMappedFace ι {5, 4, 3} (by decide) (by decide) (by decide)
  have h₃ : ({j 3, j 1, j 2} : Finset V) ∈ restrictedFaces ι := by
    simpa [j, octLabels] using keepsMappedFace ι {0, 1, 3} (by decide) (by decide) (by decide)
  have h₄ : ({j 3, j 4, j 5} : Finset V) ∈ restrictedFaces ι := by
    simpa [j, octLabels] using keepsMappedFace ι {0, 4, 6} (by decide) (by decide) (by decide)
  have h₅ : ({j 0, j 4, j 5} : Finset V) ∈ restrictedFaces ι := by
    simpa [j, octLabels] using keepsMappedFace ι {5, 4, 6} (by decide) (by decide) (by decide)
  have h₆ : ({j 3, j 1, j 5} : Finset V) ∈ restrictedFaces ι := by
    simpa [j, octLabels] using keepsMappedFace ι {0, 1, 6} (by decide) (by decide) (by decide)
  have h₇ : ({j 3, j 4, j 2} : Finset V) ∈ restrictedFaces ι := by
    simpa [j, octLabels] using keepsMappedFace ι {0, 4, 3} (by decide) (by decide) (by decide)
  have h := DLP.Trades.octahedral_mem_lattice (restrictedFaces ι) j h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have heq : ({(5 : Fin 7), 1, 3} : Finset (Fin 7)) = oldFace := by decide
  simpa [DLP.Trades.triangleVector, j, octLabels, ← heq] using h

private theorem firstEdge_incidence (ι : Fin 7 ↪ V) {T : Finset V} :
    s(ι 0, ι 2) ∈ triEdges T ↔ firstEdge.map ι ⊆ T := by
  simp [mem_triEdges, firstEdge, insert_subset_iff, ι.injective.ne (by decide : (0 : Fin 7) ≠ 2)]

private theorem secondEdge_incidence (ι : Fin 7 ↪ V) {T : Finset V} :
    s(ι 1, ι 3) ∈ triEdges T ↔ secondEdge.map ι ⊆ T := by
  simp [mem_triEdges, secondEdge, insert_subset_iff, ι.injective.ne (by decide : (1 : Fin 7) ≠ 3)]

/-- Replacing one old Steiner face by the signed octahedral relation
preserves membership of the target edge vector in the permitted lattice. -/
theorem retained_lattice [Fintype V] {I : Type*}
    (ι : Fin 7 ↪ V) {H : Host V I} {F : Set (Multiset I)} {J : Finset (Sym2 V)}
    {D : Finset (Finset V)} (hD : IsDecomposition H F J D)
    (hfirst : firstFace.map ι ∈ D) (hold : oldFace.map ι ∈ D) :
    ind J ∈ DLP.Trades.faceLattice (restrictedFaces ι) := by
  rw [ind_eq_sum_of_decomposition hD]
  apply Submodule.sum_mem
  intro T hT
  by_cases hEq : T = oldFace.map ι
  · rw [hEq]
    exact oldFace_mem_lattice ι
  have hkept : T ∈ restrictedFaces ι := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, (hD.1 T hT).1⟩, ?_, ?_⟩
    · intro he
      have hsub : firstEdge ⊆ firstFace := by decide
      exact hD.unique hT hfirst ((firstEdge_incidence ι).mpr he)
        ((firstEdge_incidence ι).mpr (map_subset_map.mpr hsub))
    · intro he
      have hsub : secondEdge ⊆ oldFace := by decide
      exact (hEq (hD.unique hT hold ((secondEdge_incidence ι).mpr he)
        ((secondEdge_incidence ι).mpr (map_subset_map.mpr hsub)))).elim
  exact Submodule.subset_span ⟨T, hkept, rfl⟩

/-- Any exact cover would contain both forced triangles and cover
their common edge twice. -/
theorem no_restricted_decomposition [Fintype V] (ι : Fin 7 ↪ V) {J : Finset (Sym2 V)}
    (h₁ : s(ι 0, ι 2) ∈ J) (h₂ : s(ι 1, ι 3) ∈ J) :
    ¬ ∃ D ⊆ restrictedFaces ι, (D : Set (Finset V)).PairwiseDisjoint triEdges ∧
      D.biUnion triEdges = J := by
  rintro ⟨D, hD, hdisjoint, hcover⟩
  obtain ⟨A, hA, heA⟩ := mem_biUnion.mp (hcover.symm ▸ h₁)
  obtain ⟨B, hB, heB⟩ := mem_biUnion.mp (hcover.symm ▸ h₂)
  have heqA := (mem_filter.mp (hD hA)).2.1 ((firstEdge_incidence ι).mp heA)
  have heqB := (mem_filter.mp (hD hB)).2.2 ((secondEdge_incidence ι).mp heB)
  subst A
  subst B
  have hne : firstFace.map ι ≠ secondFace.map ι := fun h => (by decide : firstFace ≠ secondFace) (map_inj.mp h)
  have h01 : ι 0 ≠ ι 1 := ι.injective.ne (by decide)
  have hfirst : s(ι 0, ι 1) ∈ triEdges (firstFace.map ι) := by
    simp [mem_triEdges, firstFace, h01]
  have hsecond : s(ι 0, ι 1) ∈ triEdges (secondFace.map ι) := by
    simp [mem_triEdges, secondFace, h01]
  exact disjoint_left.mp (hdisjoint hA hB hne) hfirst hsecond

private theorem tripleThroughPair {T : Finset V} {u v : V}
    (hcard : T.card = 3) (hne : u ≠ v) (hu : u ∈ T) (hv : v ∈ T) :
    ∃ w, w ≠ u ∧ w ≠ v ∧ T = {u, v, w} := by
  have hsub : ({u, v} : Finset V) ⊆ T := by simp [insert_subset_iff, hu, hv]
  have hrest : (T \ {u, v}).card = 1 := by
    rw [card_sdiff_of_subset hsub, hcard, card_pair hne]
  obtain ⟨w, hw⟩ := card_eq_one.mp hrest
  have hmem : w ∈ T \ {u, v} := by simp [hw]
  have hneq : w ≠ u ∧ w ≠ v := by simpa using (mem_sdiff.mp hmem).2
  have heq := sdiff_union_of_subset hsub
  rw [hw] at heq
  refine ⟨w, hneq.1, hneq.2, ?_⟩
  rw [← heq]
  ext x
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

/-- The restrictions delete at most linearly many faces, independently
of the choice of original decomposition. -/
theorem removed_faces_card_le [Fintype V] (ι : Fin 7 ↪ V) :
    ((univ.powersetCard 3) \ restrictedFaces ι).card ≤ 2 * Fintype.card V := by
  let A := (univ : Finset V).image fun w => ({ι 0, ι 2, w} : Finset V)
  let B := (univ : Finset V).image fun w => ({ι 1, ι 3, w} : Finset V)
  have hsub : (univ.powersetCard 3) \ restrictedFaces ι ⊆ A ∪ B := by
    intro T hT
    obtain ⟨hcard, hnot⟩ := mem_sdiff.mp hT
    have hc := (mem_powersetCard.mp hcard).2
    by_cases h₁ : firstEdge.map ι ⊆ T
    · obtain ⟨hu, hv, hne⟩ := mem_triEdges.mp ((firstEdge_incidence ι).mpr h₁)
      obtain ⟨w, _, _, he⟩ := tripleThroughPair hc hne hu hv
      exact mem_union_left _ (mem_image.mpr ⟨w, mem_univ _, he.symm⟩)
    · have h₂ : secondEdge.map ι ⊆ T := by
        by_contra h₂
        exact hnot (mem_filter.mpr ⟨hcard, fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩)
      obtain ⟨hu, hv, hne⟩ := mem_triEdges.mp ((secondEdge_incidence ι).mpr h₂)
      obtain ⟨w, _, _, he⟩ := tripleThroughPair hc hne hu hv
      exact mem_union_right _ (mem_image.mpr ⟨w, mem_univ _, he.symm⟩)
  calc
    _ ≤ (A ∪ B).card := card_le_card hsub
    _ ≤ A.card + B.card := card_union_le _ _
    _ ≤ 2 * Fintype.card V := by
      simpa [A, B, two_mul] using Nat.add_le_add
        (card_image_le (s := (univ : Finset V)) (f := fun w => ({ι 0, ι 2, w} : Finset V)))
        (card_image_le (s := (univ : Finset V)) (f := fun w => ({ι 1, ι 3, w} : Finset V)))

/-- Any complete triangle decomposition on at least seven vertices
contains two intersecting faces with room for the remaining octahedral labels. -/
theorem exists_reference_labels [Fintype V] {I : Type*}
    {H : Host V I} {F : Set (Multiset I)} {D : Finset (Finset V)}
    (hsize : 7 ≤ Fintype.card V)
    (hD : IsDecomposition H F (triEdges (univ : Finset V)) D) :
    ∃ ι : Fin 7 ↪ V, firstFace.map ι ∈ D ∧ oldFace.map ι ∈ D := by
  have outside (S : Finset V) (hS : S.card < 7) : ∃ x, x ∉ S := by
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card
      (t := (univ : Finset V)) (by simpa using hS.trans_le hsize)
    exact ⟨x, hx⟩
  have third (u v : V) (hne : u ≠ v) :
      ∃ w, w ≠ u ∧ w ≠ v ∧ ({u, v, w} : Finset V) ∈ D := by
    obtain ⟨T, hT, he⟩ := hD.exists_mem (e := s(u, v)) (by simp [mem_triEdges, hne])
    obtain ⟨w, hu, hv, hw⟩ := tripleThroughPair (hD.1 T hT).1 hne
      (mem_triEdges.mp he).1 (mem_triEdges.mp he).2.1
    exact ⟨w, hu, hv, hw ▸ hT⟩
  obtain ⟨a, _⟩ := outside ∅ (by simp)
  obtain ⟨b, hb⟩ := outside {a} (by simp)
  have hba : b ≠ a := by simpa using hb
  obtain ⟨c, hca, hcb, habc⟩ := third a b hba.symm
  obtain ⟨d, hd⟩ := outside {a, b, c} (by
    simp [card_insert_of_notMem, hba.symm, hca.symm, hcb.symm])
  have hdne : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa using hd
  obtain ⟨f, hfb, hfd, hbdf⟩ := third b d hdne.2.1.symm
  have hf : f ∉ ({a, b, c} : Finset V) := by
    intro h
    have he := hD.unique hbdf habc
      (e := s(b, f)) (by simp [mem_triEdges, hfb.symm]) (by simp [mem_triEdges, h, hfb.symm])
    exact hd (he ▸ (by simp : d ∈ ({b, d, f} : Finset V)))
  have hfne : f ≠ a ∧ f ≠ b ∧ f ≠ c := by simpa using hf
  obtain ⟨e, he⟩ := outside {a, b, c, d, f} (by
    simp [card_insert_of_notMem, hba.symm, hca.symm, hcb.symm, hdne.1.symm,
      hdne.2.1.symm, hdne.2.2.symm, hfne.1.symm, hfb.symm, hfne.2.2.symm, hfd.symm])
  have hene : e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d ∧ e ≠ f := by simpa using he
  obtain ⟨g, hg⟩ := outside {a, b, c, d, e, f} (by
    simp [card_insert_of_notMem, hba.symm, hca.symm, hcb.symm, hdne.1.symm,
      hdne.2.1.symm, hdne.2.2.symm, hfne.1.symm, hfb.symm, hfne.2.2.symm, hfd.symm,
      hene.1.symm, hene.2.1.symm, hene.2.2.1.symm, hene.2.2.2.1.symm, hene.2.2.2.2])
  have hgne : g ≠ a ∧ g ≠ b ∧ g ≠ c ∧ g ≠ d ∧ g ≠ e ∧ g ≠ f := by simpa using hg
  let L := [a, b, c, d, e, f, g]
  have hL : L.Nodup := by
    simp [L, hba.symm, hca.symm, hcb.symm, hdne.1.symm, hdne.2.1.symm, hdne.2.2.symm,
      hfne.1.symm, hfb.symm, hfne.2.2.symm, hfd.symm, hene.1.symm, hene.2.1.symm,
      hene.2.2.1.symm, hene.2.2.2.1.symm, hene.2.2.2.2, hgne.1.symm, hgne.2.1.symm,
      hgne.2.2.1.symm, hgne.2.2.2.1.symm, hgne.2.2.2.2.1.symm, hgne.2.2.2.2.2.symm]
  let ι : Fin 7 ↪ V := ⟨L.get, hL.injective_get⟩
  exact ⟨ι, by simpa [firstFace, ι, L] using habc, by simpa [oldFace, ι, L] using hbdf⟩

/-- Every complete skeleton of order at least seven with a triangle
decomposition can lose at most 2n faces and become compatible but infeasible. -/
theorem compatible_infeasible_after_linear_face_deletions [Fintype V] {I : Type*}
    {H : Host V I} {F : Set (Multiset I)} {D : Finset (Finset V)}
    (hsize : 7 ≤ Fintype.card V)
    (hD : IsDecomposition H F (triEdges (univ : Finset V)) D) :
    ∃ X : Finset (Finset V), X ⊆ univ.powersetCard 3 ∧
      ((univ.powersetCard 3) \ X).card ≤ 2 * Fintype.card V ∧
      ind (triEdges (univ : Finset V)) ∈ DLP.Trades.faceLattice X ∧
      ¬ ∃ Q ⊆ X, (Q : Set (Finset V)).PairwiseDisjoint triEdges ∧
        Q.biUnion triEdges = triEdges (univ : Finset V) := by
  obtain ⟨ι, hfirst, hold⟩ := exists_reference_labels hsize hD
  refine ⟨restrictedFaces ι, filter_subset _ _, removed_faces_card_le ι,
    retained_lattice ι hD hfirst hold, no_restricted_decomposition ι ?_ ?_⟩
  · simp [mem_triEdges, ι.injective.ne (by decide : (0 : Fin 7) ≠ 2)]
  · simp [mem_triEdges, ι.injective.ne (by decide : (1 : Fin 7) ≠ 3)]

#print axioms retained_lattice
#print axioms no_restricted_decomposition
#print axioms removed_faces_card_le
#print axioms exists_reference_labels
#print axioms compatible_infeasible_after_linear_face_deletions

end DLP.PaperC.SlackTransfer
