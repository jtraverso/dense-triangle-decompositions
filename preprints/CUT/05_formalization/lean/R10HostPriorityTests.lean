module

public import R10HostWeightedReveal
public import R10PrioritySections

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle MeasureTheory

noncomputable section
open Classical

variable {V A : Type*} [Fintype V] {H : Host V A} {types : Set (Multiset A)}

def remainingCoordinates {E : Type*} [Fintype E] (e : E) (S : Finset E) :
    Finset {g : E // g ≠ e} :=
  univ.filter fun g => g.val ∈ S

private theorem map_remainingCoordinates {E : Type*} [Fintype E] (e : E) (S : Finset E)
    (he : e ∉ S) :
    (remainingCoordinates e S).map ⟨Subtype.val,Subtype.val_injective⟩ = S := by
  ext a
  simp only [mem_map,remainingCoordinates,mem_filter,mem_univ,true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨g,hg,ha⟩ => ha ▸ hg,fun ha => ⟨⟨a,fun h => he (h ▸ ha)⟩,ha,rfl⟩⟩

private theorem remaining_card {E : Type*} [Fintype E] {e : E} {S : Finset E} (he : e ∉ S) :
    (remainingCoordinates e S).card = S.card := by
  simpa only [card_map] using congrArg Finset.card (map_remainingCoordinates e S he)

private theorem remaining_disjoint {E : Type*} [Fintype E] (e : E) {S T : Finset E}
    (h : Disjoint S T) : Disjoint (remainingCoordinates e S) (remainingCoordinates e T) := by
  refine Finset.disjoint_left.mpr fun g hg hg' => ?_
  exact Finset.disjoint_left.mp h (mem_filter.mp hg).2 (mem_filter.mp hg').2

/-- The two companion edges and the two other owner triangles are the
threshold tests in R10 for an arbitrary host. -/
theorem host_priority_tests
    (P : HostDecomposition H types) (e : Sym2 V)
    (howner : edgeOwner P e ∈ P.val) (he : e ∈ triEdges (edgeOwner P e)) :
    let T₀ := edgeOwner P e
    let S := univ.filter (fun T : Finset V => IsAllowed H types T ∧ e ∈ triEdges T ∧ T ≠ T₀)
    let C := remainingCoordinates e ((triEdges T₀).erase e)
    let R := fun T => remainingCoordinates e (requiredOwnerEdges P e T)
    C.card = 2 ∧ (∀ T ∈ S, (R T).card = 6 ∧ Disjoint C (R T)) ∧
    ∀ (y : {g : Sym2 V // g ≠ e} → ℝ) (t : ℝ),
       (∀ i, 0 ≤ y i) →
       let k := priorityKey (prioritySections e (y,t))
       (firstOwnerEdge P k e ↔ y ∈ prioritiesBelow C t) ∧
       ∀ T ∈ S, (T ∈ candidatesAt P k e ↔ y ∈ prioritiesBelow (R T) t) := by
  intro T₀ S C R
  have hNo : e ∉ (triEdges T₀).erase e := notMem_erase _ _
  have hAlt (T : Finset V) (hT : T ∈ S) :=
    alternative_owner_edges P (mem_filter.mp hT).2.1 (mem_filter.mp hT).2.2.1 (mem_filter.mp hT).2.2.2
  have hOther (T : Finset V) (hT : T ∈ S) : e ∉ requiredOwnerEdges P e T :=
    fun hr => Finset.disjoint_left.mp (hAlt T hT).2.2 hr he
  refine ⟨?_,fun T hT => ⟨(remaining_card (hOther T hT)).trans (hAlt T hT).1,?_⟩,?_⟩
  · change (remainingCoordinates e ((triEdges T₀).erase e)).card = _
    rw [remaining_card hNo, card_erase_of_mem he,card_triEdges_three (P.property.1 _ howner).1]
  · exact remaining_disjoint e ((hAlt T hT).2.2.symm.mono_left (erase_subset _ _))
  · intro y t hy k
    have htest (Q : Finset (Sym2 V)) (hQ : e ∉ Q) :
        (∀ g ∈ Q, k e ≤ k g) ↔ y ∈ prioritiesBelow (remainingCoordinates e Q) t := by
      simp only [prioritiesBelow,Set.mem_pi,Finset.mem_coe,Set.mem_Icc,
        remainingCoordinates,Finset.mem_filter,mem_univ,true_and,k,priorityKey_le_iff]
      constructor
      · intro h g hg
        exact ⟨hy g,by simpa only [prioritySections_same,prioritySections_other] using h g.val hg⟩
      · intro h g hg
        have hne : g ≠ e := fun heq => hQ (heq ▸ hg)
        change prioritySections e (y,t) (⟨g,hne⟩ : {g : Sym2 V // g ≠ e}).val ≤ prioritySections e (y,t) e
        rw [prioritySections_other,prioritySections_same]
        exact (h ⟨g,hne⟩ hg).2
    refine ⟨?_,?_⟩
    · rw [← htest _ hNo]
      change (∀ g ∈ triEdges T₀, k e ≤ k g) ↔ (∀ g ∈ (triEdges T₀).erase e, k e ≤ k g)
      constructor
      · exact fun h g hg => h g (mem_of_mem_erase hg)
      · intro h g hg
        by_cases hge : g = e
        · exact hge ▸ le_rfl
        · exact h g (mem_erase.mpr ⟨hge,hg⟩)
    · intro T hT
      rw [← htest _ (hOther T hT)]
      obtain ⟨ha,heT,_⟩ := (mem_filter.mp hT).2
      simp only [candidatesAt,mem_filter,mem_univ,true_and,ha,heT,requiredOwnerEdges,mem_biUnion]
      constructor
      · rintro h g ⟨f,hf,hg⟩
        exact h f hf g hg
      · intro h f hf g hg
        exact h g ⟨f,hf,hg⟩

end
end DLP.R10

#print axioms DLP.R10.host_priority_tests

