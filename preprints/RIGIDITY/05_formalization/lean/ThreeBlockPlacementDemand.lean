import ThreeBlockPlacementDirectedDegree

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

/-- Three degree records of a type, in the order of the table columns. -/
structure PlacementDemand {V C : Type*} [Fintype V] (cell : V → C) where
  x : C
  y : C
  z : C
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  count : ℕ
  first : V → ℕ
  second : V → ℕ
  third : V → ℕ
  firstTotal : ∑ u, first u = count
  secondTotal : ∑ u, second u = count
  thirdTotal : ∑ u, third u = count
  firstSupport : ∀ u, 0 < first u → cell u = x
  secondSupport : ∀ u, 0 < second u → cell u = y
  thirdSupport : ∀ u, 0 < third u → cell u = z

namespace PlacementDemand

variable {V C I : Type*} [Fintype V] {cell : V → C}
variable (P : PlacementDemand cell)

def Allows (H : Host V I) (F : Set (Multiset I)) : Prop :=
  ∀ u v w, cell u = P.x → cell v = P.y → cell w = P.z → IsAllowed H F {u,v,w}

def HasType (T : Finset V) : Prop :=
  ∃ u v w, T = {u,v,w} ∧ cell u = P.x ∧ cell v = P.y ∧ cell w = P.z

def Contains (c : C) : Prop := P.x = c ∨ P.y = c ∨ P.z = c

def degree (u : V) : ℕ := P.first u + P.second u + P.third u

noncomputable def directedLoad (u : V) (c : C) : ℕ :=
  if P.Contains c ∧ cell u ≠ c then P.degree u else 0

structure Realizes (H : Host V I) (F : Set (Multiset I)) (D : Finset (Finset V)) : Prop where
  decomposes : IsDecomposition H F (D.biUnion triEdges) D
  count : D.card = P.count
  first : ∀ u, cell u = P.x → (D.filter (fun T => u ∈ T)).card = P.first u
  second : ∀ u, cell u = P.y → (D.filter (fun T => u ∈ T)).card = P.second u
  third : ∀ u, cell u = P.z → (D.filter (fun T => u ∈ T)).card = P.third u
  typed : ∀ T ∈ D, P.HasType T

theorem hasType_meets {T : Finset V} (hT : P.HasType T) (c : C) :
    (∃ v ∈ T, cell v = c) ↔ P.Contains c := by
  obtain ⟨u,v,w,rfl,hu,hv,hw⟩ := hT
  constructor
  · rintro ⟨a,ha,he⟩
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Or.inl (hu.symm.trans he)
    · exact Or.inr (Or.inl (hv.symm.trans he))
    · exact Or.inr (Or.inr (hw.symm.trans he))
  · intro he
    rcases he with he | he | he
    · exact ⟨u,by simp,hu.trans he⟩
    · exact ⟨v,by simp,hv.trans he⟩
    · exact ⟨w,by simp,hw.trans he⟩

theorem hasType_injOn {T : Finset V} (hT : P.HasType T) : Set.InjOn cell T := by
  obtain ⟨u,v,w,rfl,hu,hv,hw⟩ := hT
  intro a ha b hb he
  change a ∈ ({u,v,w} : Finset V) at ha
  change b ∈ ({u,v,w} : Finset V) at hb
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | rfl | simp only [hu,hv,hw] at he
  · exact False.elim (P.xy he)
  · exact False.elim (P.xz he)
  · exact False.elim (P.xy he.symm)
  · exact False.elim (P.yz he)
  · exact False.elim (P.xz he.symm)
  · exact False.elim (P.yz he.symm)

theorem degree_counts {H : Host V I} {F : Set (Multiset I)}
    {D : Finset (Finset V)} (hD : P.Realizes H F D) (u : V) :
    (D.filter (fun T => u ∈ T)).card = P.degree u := by
  have hs₁ (h : cell u ≠ P.x) : P.first u = 0 :=
    Nat.eq_zero_of_not_pos (fun hp => h (P.firstSupport u hp))
  have hs₂ (h : cell u ≠ P.y) : P.second u = 0 :=
    Nat.eq_zero_of_not_pos (fun hp => h (P.secondSupport u hp))
  have hs₃ (h : cell u ≠ P.z) : P.third u = 0 :=
    Nat.eq_zero_of_not_pos (fun hp => h (P.thirdSupport u hp))
  by_cases hx : cell u = P.x
  · rw [hD.first u hx,degree,hs₂ (hx ▸ P.xy),hs₃ (hx ▸ P.xz)]
    simp
  · by_cases hy : cell u = P.y
    · rw [hD.second u hy,degree,hs₁ (hy ▸ P.xy.symm),hs₃ (hy ▸ P.yz)]
      simp
    · by_cases hz : cell u = P.z
      · rw [hD.third u hz,degree,hs₁ hx,hs₂ hy]
        simp
      · have he : (D.filter (fun T => u ∈ T)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro T ht
          obtain ⟨hT,hu⟩ := mem_filter.mp ht
          rcases (P.hasType_meets (hD.typed T hT) (cell u)).mp ⟨u,hu,rfl⟩ with he | he | he
          · exact hx he.symm
          · exact hy he.symm
          · exact hz he.symm
        rw [he,card_empty,degree,hs₁ hx,hs₂ hy,hs₃ hz]

/-- Each realized type contributes the prescribed directed load, on
every opposite cell. No loss from unrelated pairs enters this count. -/
theorem directed_load_of_realizes {H : Host V I} {F : Set (Multiset I)}
    {D : Finset (Finset V)} (hD : P.Realizes H F D) (u : V) (c : C) :
    placementDirectedDegree cell (D.biUnion triEdges) u c = P.directedLoad u c := by
  by_cases hc : cell u = c
  · have hEmpty : (univ.filter (fun v => cell v = c ∧ s(u,v) ∈ D.biUnion triEdges)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨_,hvc,hCover⟩ := mem_filter.mp hv
      obtain ⟨T,hT,hEdge⟩ := mem_biUnion.mp hCover
      obtain ⟨hu,hv,hNe⟩ := mem_triEdges.mp hEdge
      exact hNe ((P.hasType_injOn (hD.typed T hT)) hu hv (hc.trans hvc.symm))
    rw [placementDirectedDegree,hEmpty,card_empty,directedLoad,ite_eq_right (fun h => h.2 hc)]
  · rw [placement_directed_degree_of_packing H F cell D hD.decomposes u c hc
      (fun T hT => P.hasType_injOn (hD.typed T hT))]
    by_cases hs : P.Contains c
    · have he : D.filter (fun T => u ∈ T ∧ ∃ v ∈ T, cell v = c) = D.filter (fun T => u ∈ T) := by
        ext T
        by_cases ht : T ∈ D
        · simp [ht,(P.hasType_meets (hD.typed T ht) c).mpr hs]
        · simp [ht]
      rw [he,P.degree_counts hD u,directedLoad,if_pos ⟨hs,hc⟩]
    · have he : D.filter (fun T => u ∈ T ∧ ∃ v ∈ T, cell v = c) = ∅ := by
        ext T
        by_cases ht : T ∈ D
        · simp [ht,(P.hasType_meets (hD.typed T ht) c).not.mpr hs]
        · simp [ht]
      simp [he,directedLoad,hs]

end PlacementDemand

#print axioms PlacementDemand.degree_counts
#print axioms PlacementDemand.directed_load_of_realizes

end DLP.PaperC
