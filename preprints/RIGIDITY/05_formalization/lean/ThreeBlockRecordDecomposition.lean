import ThreeBlockRecordEdgeExchange
import RequestProject.TypedTriangle.Basic

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

variable {V C I : Type*} [Fintype V]

noncomputable def recordTriangleThrough (a b : C) (j : Finset C) : Bool :=
  decide (a ≠ b ∧ a ∈ j ∧ b ∈ j)

noncomputable def recordOwner (D : Finset (Finset V)) (e : Sym2 V) : Finset V :=
  if h : ∃ T ∈ D, e ∈ triEdges T then h.choose else ∅

omit [Fintype V] in
theorem recordOwner_spec {D : Finset (Finset V)} {e : Sym2 V}
    (h : ∃ T ∈ D, e ∈ triEdges T) : recordOwner D e ∈ D ∧ e ∈ triEdges (recordOwner D e) := by
  simpa only [recordOwner,dite_eq_left h] using h.choose_spec

omit [Fintype V] in
theorem recordOwner_eq {H : Host V I} {F : Set (Multiset I)} {D : Finset (Finset V)}
    {J : Finset (Sym2 V)} (hD : IsDecomposition H F J D) {T : Finset V}
    (hT : T ∈ D) {e : Sym2 V} (hE : e ∈ triEdges T) : recordOwner D e = T := by
  obtain ⟨h₁,h₂⟩ := recordOwner_spec ⟨T,hT,hE⟩
  exact hD.unique h₁ hT h₂ hE

noncomputable def recordTypeFaces (cell : V → C) (D : Finset (Finset V)) (j : Finset C) :
    Finset (Finset V) := D.filter (fun T => T.image cell = j)

noncomputable def recordInitialDegree (cell : V → C) (D : Finset (Finset V))
    (a : V) (j : Finset C) : ℤ := ((recordTypeFaces cell D j).filter (fun T => a ∈ T)).card

omit [Fintype V] in
theorem record_triangle_cell_injective {H : Host V I} {F : Set (Multiset I)} {T : Finset V}
    {cell : V → C} {adj : C → C → Bool} (hNoLoop : ∀ c, adj c c = false)
    (hAdj : ∀ a b, H.G.Adj a b ↔ adj (cell a) (cell b) = true)
    (hT : IsAllowed H F T) : (T : Set V).InjOn cell := by
  intro a ha b hb hab
  by_contra hne
  have hp := (hAdj a b).1 (hT.2.1 a ha b hb hne)
  simp [hab,hNoLoop] at hp

private theorem recordInitial_mem_neighbors {H : Host V I} {cell : V → C} {adj : C → C → Bool}
    (hAdj : ∀ a b, H.G.Adj a b ↔ adj (cell a) (cell b) = true) {a b : V} :
    b ∈ recordNeighbors cell adj a ↔ H.G.Adj a b := by
  simp [recordNeighbors,hAdj]

/-- The triangle assigned to an edge is its unique block in the
decomposition. At a fixed vertex and neighbor cell, the appropriate
neighbors and the incident triangles are in bijection. -/
theorem record_labeling_of_decomposition {H : Host V I} {F : Set (Multiset I)}
    {D : Finset (Finset V)} (hD : IsDecomposition H F (edges H) D)
    (cell : V → C) (adj : C → C → Bool) (hNoLoop : ∀ c, adj c c = false)
    (hAdj : ∀ a b, H.G.Adj a b ↔ adj (cell a) (cell b) = true) :
    ∃ A : RecordEdgeLabeling cell adj recordTriangleThrough,
      (∀ a b, A.label a b = (recordOwner D s(a,b)).image cell) ∧
      (∀ a j, A.degrees a j = recordInitialDegree cell D a j) ∧
      (∀ a j, (¬∃ c, recordTriangleThrough (cell a) c j = true) → A.degrees a j = 0) := by
  let label (a b : V) := (recordOwner D s(a,b)).image cell
  have hOwn (a b : V) (hb : b ∈ recordNeighbors cell adj a) :
      recordOwner D s(a,b) ∈ D ∧ s(a,b) ∈ triEdges (recordOwner D s(a,b)) := by
    apply recordOwner_spec (hD.exists_mem _)
    simpa [edges] using (recordInitial_mem_neighbors hAdj).1 hb
  have hThrough (a b : V) (hb : b ∈ recordNeighbors cell adj a) :
      recordTriangleThrough (cell a) (cell b) (label a b) = true := by
    obtain ⟨hT,hE⟩ := hOwn a b hb
    obtain ⟨ha,hbT,hab⟩ := mem_triEdges.mp hE
    have hI := record_triangle_cell_injective hNoLoop hAdj (hD.1 _ hT)
    simp only [recordTriangleThrough,decide_eq_true_eq]
    exact ⟨fun h => hab (hI ha hbT h), mem_image_of_mem _ ha,mem_image_of_mem _ hbT⟩
  have hRows (a : V) :
      RecordValidRow (recordTriangleThrough (cell a)) (recordNeighbors cell adj a) cell
        (label a) (recordInitialDegree cell D a) := by
    intro p
    rcases p with ⟨c,j⟩
    let S := (recordNeighbors cell adj a).filter (fun b => (cell b,label a b) = (c,j))
    let T := (recordTypeFaces cell D j).filter (fun U => a ∈ U)
    have hMembers (b : V) (hb : b ∈ S) :
        b ∈ recordNeighbors cell adj a ∧ cell b = c ∧ label a b = j := by
      obtain ⟨hn,hm⟩ := mem_filter.mp hb
      exact ⟨hn,congrArg Prod.fst hm,congrArg Prod.snd hm⟩
    have hSum :
        (∑ b ∈ recordNeighbors cell adj a, recordLabelScore (c,j) (cell b) (label a b)) =
          (S.card : ℤ) := by
      calc
        _ = ∑ b ∈ S, (1 : ℤ) := by
          dsimp only [S]
          rw [sum_filter]
          apply sum_congr rfl
          intro b _
          by_cases he : (cell b,label a b) = (c,j) <;> simp [recordLabelScore,he]
        _ = _ := by simp
    change (if recordTriangleThrough (cell a) c j then (T.card : ℤ) else 0) = _
    rw [hSum]
    by_cases hp : recordTriangleThrough (cell a) c j = true
    · rw [ite_eq_left hp]
      have hCard : S.card = T.card := by
        refine card_bij (fun b _ => recordOwner D s(a,b)) ?_ ?_ ?_
        · intro b hb
          obtain ⟨hn,_,hj⟩ := hMembers b hb
          obtain ⟨hd,he⟩ := hOwn a b hn
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hj⟩,(mem_triEdges.mp he).1⟩
        · intro b hb b' hb' he
          obtain ⟨hna,hbc,_⟩ := hMembers b hb
          obtain ⟨hna',hbc',_⟩ := hMembers b' hb'
          obtain ⟨hd,he₀⟩ := hOwn a b hna
          have he₁ := (hOwn a b' hna').2
          rw [← he] at he₁
          exact record_triangle_cell_injective hNoLoop hAdj (hD.1 _ hd)
            (mem_triEdges.mp he₀).2.1 (mem_triEdges.mp he₁).2.1 (hbc.trans hbc'.symm)
        · intro U hu
          obtain ⟨ht,ha⟩ := mem_filter.mp hu
          obtain ⟨hd,hj⟩ := mem_filter.mp ht
          have hp' : cell a ≠ c ∧ cell a ∈ j ∧ c ∈ j := by
            simpa only [recordTriangleThrough,decide_eq_true_eq] using hp
          obtain ⟨b,hb,hbc⟩ := mem_image.mp (hj.symm ▸ hp'.2.2)
          have hab : a ≠ b := fun h => hp'.1 ((congrArg cell h).trans hbc)
          have hn : b ∈ recordNeighbors cell adj a :=
            (recordInitial_mem_neighbors hAdj).2 ((hD.1 U hd).2.1 a ha b hb hab)
          have he := recordOwner_eq hD hd (mem_triEdges.mpr ⟨ha,hb,hab⟩)
          have hj' : label a b = j := by simp only [label,he,hj]
          exact ⟨b,mem_filter.mpr ⟨hn,Prod.ext hbc hj'⟩,he⟩
      exact_mod_cast hCard.symm
    · rw [ite_eq_right hp]
      have hz : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨hn,hbc,hj⟩ := hMembers b hb
        exact hp (by simpa only [hbc,hj] using hThrough a b hn)
      simp [hz]
  refine ⟨⟨label,recordInitialDegree cell D,?_,hRows⟩,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  · intro a b
    exact congrArg (fun e => (recordOwner D e).image cell) Sym2.eq_swap
  · intro a j h
    have hd : (recordTypeFaces cell D j).filter (fun T => a ∈ T) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T ht
      obtain ⟨ht,ha⟩ := mem_filter.mp ht
      obtain ⟨hTd,hTj⟩ := mem_filter.mp ht
      have hcard : T.card = 3 := (hD.1 T hTd).1
      obtain ⟨b,hb,hba⟩ : ∃ b ∈ T, b ≠ a := by
        by_contra! he
        have hsub : T ⊆ {a} := fun b hb => mem_singleton.mpr (he b hb)
        have hm := card_le_card hsub
        simp [hcard] at hm
      have hInject := record_triangle_cell_injective hNoLoop hAdj (hD.1 T hTd)
      apply h
      refine ⟨cell b,?_⟩
      simp only [recordTriangleThrough,decide_eq_true_eq]
      exact ⟨fun he => hba (hInject hb ha he.symm),hTj ▸ mem_image_of_mem _ ha,
        hTj ▸ mem_image_of_mem _ hb⟩
    simp [recordInitialDegree,hd]

#print axioms recordOwner_eq
#print axioms record_triangle_cell_injective
#print axioms record_labeling_of_decomposition

end DLP.PaperC
