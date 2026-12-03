import ThreeBlockPlacementFullTable
import RequestProject.TypedTriangle.SlotGadget

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable def placementPhysicalPairs {V : Type*} [Fintype V]
    (used : Finset (Sym2 V)) : Finset (V × V) :=
  univ.filter (fun p => s(p.1,p.2) ∈ used)

/-- A clean table for three distinct cells gives an edge-disjoint
physical packing. Its row count and each of its vertex multiplicities
are preserved upon passing to unordered triangles. -/
theorem placement_physical_rows_exact {Row V C I : Type*} [Fintype V]
    (H : Host V I) (F : Set (Multiset I)) (cell : V → C)
    (rows : Finset Row) (a b c : Row → V) (x y z : C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : ∀ r ∈ rows, cell (a r) = x) (hb : ∀ r ∈ rows, cell (b r) = y)
    (hc : ∀ r ∈ rows, cell (c r) = z)
    (hAllowed : ∀ r ∈ rows, IsAllowed H F {a r,b r,c r})
    (used : Finset (Sym2 V))
    (hAB : PlacementPairClean rows (fun r => (a r,b r)) (placementPhysicalPairs used))
    (hAC : PlacementPairClean rows (fun r => (a r,c r)) (placementPhysicalPairs used))
    (hBC : PlacementPairClean rows (fun r => (b r,c r)) (placementPhysicalPairs used)) :
    ∃ D : Finset (Finset V), IsDecomposition H F (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧ D.card = rows.card ∧
      (∀ v, cell v = x → (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => a r = v)).card) ∧
      (∀ v, cell v = y → (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => b r = v)).card) ∧
      (∀ v, cell v = z → (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => c r = v)).card) ∧
      (∀ T ∈ D, ∃ u v w, T = {u,v,w} ∧ cell u = x ∧ cell v = y ∧ cell w = z) ∧
      D = rows.image (fun r => ({a r,b r,c r} : Finset V)) := by
  let face (r : Row) : Finset V := {a r,b r,c r}
  have hab (r s : Row) (hr : r ∈ rows) (hs : s ∈ rows) : a r ≠ b s :=
    fun h => hxy ((ha r hr).symm.trans ((congrArg cell h).trans (hb s hs)))
  have hac (r s : Row) (hr : r ∈ rows) (hs : s ∈ rows) : a r ≠ c s :=
    fun h => hxz ((ha r hr).symm.trans ((congrArg cell h).trans (hc s hs)))
  have hbc (r s : Row) (hr : r ∈ rows) (hs : s ∈ rows) : b r ≠ c s :=
    fun h => hyz ((hb r hr).symm.trans ((congrArg cell h).trans (hc s hs)))
  have hEdges (r : Row) (hr : r ∈ rows) :
      triEdges (face r) = {s(a r,b r),s(a r,c r),s(b r,c r)} :=
    triEdges_three (hab r r hr hr) (hac r r hr hr) (hbc r r hr hr)
  have hPairs (r s : Row) (hr : r ∈ rows) (hs : s ∈ rows) (hrs : r ≠ s) :
      Disjoint (triEdges (face r)) (triEdges (face s)) := by
    rw [hEdges r hr,hEdges s hs]
    apply disjoint_left.mpr
    intro e he hf
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with h | h | h <;>
      simp only [Sym2.eq_iff,hab r s hr hs,hab s r hs hr,hac r s hr hs,hac s r hs hr,
        hbc r s hr hs,hbc s r hs hr,Ne.symm (hab r s hr hs),Ne.symm (hab s r hs hr),
        Ne.symm (hac r s hr hs),Ne.symm (hac s r hs hr),
        Ne.symm (hbc r s hr hs),Ne.symm (hbc s r hs hr),
        and_false,false_and,or_false,false_or] at h
    · exact (hAB r hr).2 s hs hrs.symm (Prod.ext h.1.symm h.2.symm)
    · exact (hAC r hr).2 s hs hrs.symm (Prod.ext h.1.symm h.2.symm)
    · exact (hBC r hr).2 s hs hrs.symm (Prod.ext h.1.symm h.2.symm)
  have hInject : Set.InjOn face (rows : Set Row) := by
    intro r hr s hs h
    by_contra hne
    have hd := hPairs r s hr hs hne
    rw [← h] at hd
    exact (disjoint_left.mp hd) (show s(a r,b r) ∈ triEdges (face r)
      from mem_triEdges.mpr ⟨by simp [face],by simp [face],hab r r hr hr⟩)
      (mem_triEdges.mpr ⟨by simp [face],by simp [face],hab r r hr hr⟩)
  let D := rows.image face
  have hValid : ∀ T ∈ D, IsAllowed H F T := by
    intro T ht
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    exact hAllowed r hr
  have hDisjoint : (D : Set (Finset V)).PairwiseDisjoint triEdges := by
    intro S hS T hT hST
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hS
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hT
    exact hPairs r s hr hs (fun h => hST (congrArg face h))
  have hUsed : Disjoint (D.biUnion triEdges) used := by
    apply disjoint_left.mpr
    intro e he hu
    obtain ⟨T,hT,hE⟩ := mem_biUnion.mp he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hT
    rw [hEdges r hr] at hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl
    · exact (hAB r hr).1 (mem_filter.mpr ⟨mem_univ _,hu⟩)
    · exact (hAC r hr).1 (mem_filter.mpr ⟨mem_univ _,hu⟩)
    · exact (hBC r hr).1 (mem_filter.mpr ⟨mem_univ _,hu⟩)
  have hCount (v : V) (slot : Row → V)
      (hSlot : ∀ r ∈ rows, v ∈ face r ↔ slot r = v) :
      (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => slot r = v)).card := by
    have hSet : D.filter (fun T => v ∈ T) = (rows.filter (fun r => slot r = v)).image face := by
      ext T
      constructor
      · intro ht
        obtain ⟨hd,hv⟩ := mem_filter.mp ht
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
        exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,(hSlot r hr).mp hv⟩,rfl⟩
      · intro ht
        obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
        obtain ⟨hr,he⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem_image.mpr ⟨r,hr,rfl⟩,(hSlot r hr).mpr he⟩
    rw [hSet,card_image_of_injOn]
    exact hInject.mono (filter_subset _ _)
  refine ⟨D,⟨hValid,hDisjoint,rfl⟩,hUsed,card_image_of_injOn hInject,?_,?_,?_,?_,rfl⟩
  · intro v hv
    apply hCount v a
    intro r hr
    have h₁ : v ≠ b r := fun e => hxy (hv.symm.trans ((congrArg cell e).trans (hb r hr)))
    have h₂ : v ≠ c r := fun e => hxz (hv.symm.trans ((congrArg cell e).trans (hc r hr)))
    simp [face,h₁,h₂,eq_comm]
  · intro v hv
    apply hCount v b
    intro r hr
    have h₁ : v ≠ a r := fun e => hxy ((ha r hr).symm.trans ((congrArg cell e).symm.trans hv))
    have h₂ : v ≠ c r := fun e => hyz (hv.symm.trans ((congrArg cell e).trans (hc r hr)))
    simp [face,h₁,h₂,eq_comm]
  · intro v hv
    apply hCount v c
    intro r hr
    have h₁ : v ≠ a r := fun e => hxz ((ha r hr).symm.trans ((congrArg cell e).symm.trans hv))
    have h₂ : v ≠ b r := fun e => hyz ((hb r hr).symm.trans ((congrArg cell e).symm.trans hv))
    simp [face,h₁,h₂,eq_comm]

  · intro T hT
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hT
    exact ⟨a r,b r,c r,rfl,ha r hr,hb r hr,hc r hr⟩

theorem placement_physical_rows_typed {Row V C I : Type*} [Fintype V]
    (H : Host V I) (F : Set (Multiset I)) (cell : V → C)
    (rows : Finset Row) (a b c : Row → V) (x y z : C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : ∀ r ∈ rows, cell (a r) = x) (hb : ∀ r ∈ rows, cell (b r) = y)
    (hc : ∀ r ∈ rows, cell (c r) = z)
    (hAllowed : ∀ r ∈ rows, IsAllowed H F {a r,b r,c r})
    (used : Finset (Sym2 V))
    (hAB : PlacementPairClean rows (fun r => (a r,b r)) (placementPhysicalPairs used))
    (hAC : PlacementPairClean rows (fun r => (a r,c r)) (placementPhysicalPairs used))
    (hBC : PlacementPairClean rows (fun r => (b r,c r)) (placementPhysicalPairs used)) :
    ∃ D : Finset (Finset V), IsDecomposition H F (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧ D.card = rows.card ∧
      (∀ v, cell v = x → (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => a r = v)).card) ∧
      (∀ v, cell v = y → (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => b r = v)).card) ∧
      (∀ v, cell v = z → (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => c r = v)).card) ∧
      (∀ T ∈ D, ∃ u v w, T = {u,v,w} ∧ cell u = x ∧ cell v = y ∧ cell w = z) := by
  obtain ⟨D,hD,hUsed,hCard,hA,hB,hC,hShape,_⟩ := placement_physical_rows_exact H F cell
    rows a b c x y z hxy hxz hyz ha hb hc hAllowed used hAB hAC hBC
  exact ⟨D,hD,hUsed,hCard,hA,hB,hC,hShape⟩

theorem placement_physical_rows {Row V C I : Type*} [Fintype V]
    (H : Host V I) (F : Set (Multiset I)) (cell : V → C)
    (rows : Finset Row) (a b c : Row → V) (x y z : C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : ∀ r ∈ rows, cell (a r) = x) (hb : ∀ r ∈ rows, cell (b r) = y)
    (hc : ∀ r ∈ rows, cell (c r) = z)
    (hAllowed : ∀ r ∈ rows, IsAllowed H F {a r,b r,c r})
    (used : Finset (Sym2 V))
    (hAB : PlacementPairClean rows (fun r => (a r,b r)) (placementPhysicalPairs used))
    (hAC : PlacementPairClean rows (fun r => (a r,c r)) (placementPhysicalPairs used))
    (hBC : PlacementPairClean rows (fun r => (b r,c r)) (placementPhysicalPairs used)) :
    ∃ D : Finset (Finset V), IsDecomposition H F (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧ D.card = rows.card ∧
      (∀ v, cell v = x → (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => a r = v)).card) ∧
      (∀ v, cell v = y → (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => b r = v)).card) ∧
      (∀ v, cell v = z → (D.filter (fun T => v ∈ T)).card = (rows.filter (fun r => c r = v)).card) := by
  obtain ⟨D,hD,hUsed,hCard,hA,hB,hC,_⟩ := placement_physical_rows_typed H F cell
    rows a b c x y z hxy hxz hyz ha hb hc hAllowed used hAB hAC hBC
  exact ⟨D,hD,hUsed,hCard,hA,hB,hC⟩

#print axioms placement_physical_rows_exact
#print axioms placement_physical_rows_typed
#print axioms placement_physical_rows

end DLP.PaperC
