import ThreeBlockPlacementBulkRecords
import Mathlib.Data.Finset.Powerset

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- All multisets of three labels in the finite alphabet. -/
def placementTemplateTriples (C : Type) [Fintype C] : Finset (Multiset C) :=
  (univ : Finset (C × C × C)).image (fun p => ({p.1,p.2.1,p.2.2} : Multiset C))

/-- Every bulk template can be indexed by a subset of a fixed finite
list of triples. Neither the vertex set nor its cell sizes enter the list. -/
theorem placement_bulk_faces_finite {V C J : Type} [Fintype V] [Fintype C]
    {cell : V → C} (demand : J → PlacementDemand cell) (bulk : J → Prop) :
    let triples := placementTemplateTriples C
    ∃ T ∈ triples.powerset, (T : Set (Multiset C)) = placementBulkFaces demand bulk := by
  intro triples
  let T := triples.filter (fun s => s ∈ placementBulkFaces demand bulk)
  refine ⟨T,mem_powerset.mpr (filter_subset _ _),?_⟩
  ext s
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨i,hi,rfl⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨((demand i).x,(demand i).y,(demand i).z),mem_univ _,rfl⟩,⟨i,hi,rfl⟩⟩

/-- A common positive tolerance and order threshold work for a
finite family of templates once they have been chosen individually. -/
theorem placement_uniform_thresholds {ι : Type} (S : Finset ι) (P : ι → ℝ → ℕ → Prop)
    (hEach : ∀ i ∈ S, ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, P i ζ N)
    (hMono : ∀ i ∈ S, ∀ ζ ζ' : ℝ, ∀ N N' : ℕ, 0 < ζ' → ζ' ≤ ζ → N ≤ N' →
      P i ζ N → P i ζ' N') :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, ∀ i ∈ S, P i ζ N := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,0,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨ζ₁,hζ₁,N₁,hA⟩ := hEach a (mem_insert_self _ _)
    have hSub : S ⊆ insert a S := subset_insert _ _
    obtain ⟨ζ₂,hζ₂,N₂,hS⟩ := ih (fun i hi => hEach i (hSub hi)) (fun i hi => hMono i (hSub hi))
    have hp := lt_min hζ₁ hζ₂
    refine ⟨min ζ₁ ζ₂,hp,max N₁ N₂,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi'
    · exact hMono i (mem_insert_self _ _) _ _ _ _ hp (min_le_left _ _) (le_max_left _ _) hA
    · exact hMono i hi _ _ _ _ hp (min_le_right _ _) (le_max_right _ _) (hS i hi')

#print axioms placement_bulk_faces_finite
#print axioms placement_uniform_thresholds

end

end DLP.PaperC
