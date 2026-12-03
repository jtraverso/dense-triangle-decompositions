import ThreeBlockReserveGroupLedger
import ThreeBlockPlacementFixedPhysical

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] {cell : V → C} {x y : C}

def placementFibrePairEmbedding (cell : V → C) (x y : C) :
    ReserveFibre cell x × ReserveFibre cell y ↪ V × V :=
  ⟨fun e => (e.1.1,e.2.1),fun _ _ he =>
    Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))⟩

/-- Read a labeled pair of cell fibers as ordered pairs on the host. -/
def placementFibrePairs (S : Finset (ReserveFibre cell x × ReserveFibre cell y)) : Finset (V × V) :=
  S.map (placementFibrePairEmbedding cell x y)

theorem placement_fibre_pairs_cells (S : Finset (ReserveFibre cell x × ReserveFibre cell y)) :
    ∀ e ∈ placementFibrePairs S, cell e.1 = x ∧ cell e.2 = y := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  exact ⟨a.1.2,a.2.2⟩

private theorem mem_partners_witness {E A B : Type*} (S : Finset E)
    (a : E → A) (b : E → B) (v : B) (w : A) :
    w ∈ placementPartners S a b v ↔ ∃ e ∈ S, b e = v ∧ a e = w := by
  simp [placementPartners, and_assoc]

private theorem placement_fibre_left_partners (S : Finset (ReserveFibre cell x × ReserveFibre cell y))
    (u : ReserveFibre cell x) :
    placementPartners (placementFibrePairs S) Prod.snd Prod.fst u.1 =
      (placementPartners S Prod.snd Prod.fst u).image Subtype.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,hv⟩ := mem_image.mp hv
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    obtain ⟨e,he,rfl⟩ := mem_map.mp ha
    exact mem_image.mpr ⟨e.2,(mem_partners_witness S _ _ _ _).mpr
      ⟨e,he,Subtype.ext hu,rfl⟩,hv⟩
  · intro hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨e,he,hu,hv⟩ := (mem_partners_witness S _ _ _ _).mp hw
    exact mem_image.mpr ⟨(e.1.1,e.2.1),mem_filter.mpr
      ⟨mem_map.mpr ⟨e,he,rfl⟩,congrArg Subtype.val hu⟩,congrArg Subtype.val hv⟩

private theorem placement_fibre_right_partners (S : Finset (ReserveFibre cell x × ReserveFibre cell y))
    (v : ReserveFibre cell y) :
    placementPartners (placementFibrePairs S) Prod.fst Prod.snd v.1 =
      (placementPartners S Prod.fst Prod.snd v).image Subtype.val := by
  ext u
  constructor
  · intro hu
    obtain ⟨a,ha,hu⟩ := mem_image.mp hu
    obtain ⟨ha,hv⟩ := mem_filter.mp ha
    obtain ⟨e,he,rfl⟩ := mem_map.mp ha
    exact mem_image.mpr ⟨e.1,(mem_partners_witness S _ _ _ _).mpr
      ⟨e,he,Subtype.ext hv,rfl⟩,hu⟩
  · intro hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨e,he,hv,hu⟩ := (mem_partners_witness S _ _ _ _).mp hw
    exact mem_image.mpr ⟨(e.1.1,e.2.1),mem_filter.mpr
      ⟨mem_map.mpr ⟨e,he,rfl⟩,congrArg Subtype.val hv⟩,congrArg Subtype.val hu⟩

/-- The degrees of a labeled pair extend by zero outside its two
cells when the pair is read on the host. -/
theorem placement_fibre_pair_degrees (S : Finset (ReserveFibre cell x × ReserveFibre cell y))
    (left right : V → ℕ)
    (hLeft : ∀ u : ReserveFibre cell x, (placementPartners S Prod.snd Prod.fst u).card = left u.1)
    (hRight : ∀ v : ReserveFibre cell y, (placementPartners S Prod.fst Prod.snd v).card = right v.1)
    (hLeftZero : ∀ u, cell u ≠ x → left u = 0)
    (hRightZero : ∀ v, cell v ≠ y → right v = 0) :
    (∀ u, (placementPartners (placementFibrePairs S) Prod.snd Prod.fst u).card = left u) ∧
    ∀ v, (placementPartners (placementFibrePairs S) Prod.fst Prod.snd v).card = right v := by
  constructor
  · intro u
    by_cases hu : cell u = x
    · have h := congrArg Finset.card (placement_fibre_left_partners S ⟨u,hu⟩)
      rw [card_image_of_injective _ Subtype.val_injective] at h
      exact h.trans (hLeft ⟨u,hu⟩)
    · have hEmpty : placementPartners (placementFibrePairs S) Prod.snd Prod.fst u = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨e,he,_⟩ := mem_image.mp hv
        obtain ⟨he,heU⟩ := mem_filter.mp he
        exact hu (heU ▸ (placement_fibre_pairs_cells S e he).1)
      simp [hEmpty,hLeftZero u hu]
  · intro v
    by_cases hv : cell v = y
    · have h := congrArg Finset.card (placement_fibre_right_partners S ⟨v,hv⟩)
      rw [card_image_of_injective _ Subtype.val_injective] at h
      exact h.trans (hRight ⟨v,hv⟩)
    · have hEmpty : placementPartners (placementFibrePairs S) Prod.fst Prod.snd v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨e,he,_⟩ := mem_image.mp hu
        obtain ⟨he,heV⟩ := mem_filter.mp he
        exact hv (heV ▸ (placement_fibre_pairs_cells S e he).2)
      simp [hEmpty,hRightZero v hv]

/-- The labeled current pair supplies all the fixed-row data for
placing its type with one vertex in a later cell. -/
theorem placement_fixed_rows_of_fibre (P : PlacementDemand cell)
    (S : Finset (ReserveFibre cell P.y × ReserveFibre cell P.z)) (used : Finset (Sym2 V))
    (hCount : S.card = P.count)
    (hLeft : ∀ u, (placementPartners S Prod.snd Prod.fst u).card = P.second u.1)
    (hRight : ∀ v, (placementPartners S Prod.fst Prod.snd v).card = P.third v.1)
    (hFree : ∀ e ∈ S, s(e.1.1,e.2.1) ∉ used) :
    PlacementFixedRows P used (placementFibrePairs S) := by
  have hx (u : V) (hu : cell u ≠ P.y) : P.second u = 0 :=
    Nat.eq_zero_of_not_pos (fun h => hu (P.secondSupport u h))
  have hy (v : V) (hv : cell v ≠ P.z) : P.third v = 0 :=
    Nat.eq_zero_of_not_pos (fun h => hv (P.thirdSupport v h))
  obtain ⟨hX,hY⟩ := placement_fibre_pair_degrees S P.second P.third hLeft hRight hx hy
  refine ⟨fun e he => (placement_fibre_pairs_cells S e he).1,
    fun e he => (placement_fibre_pairs_cells S e he).2,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    exact hFree a ha
  · exact (card_map _).trans hCount
  · intro u
    rw [← hX u]
    unfold placementPartners
    symm
    apply card_image_of_injOn
    intro a ha b hb hs
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hs
  · intro v
    rw [← hY v]
    unfold placementPartners
    symm
    apply card_image_of_injOn
    intro a ha b hb hs
    exact Prod.ext hs ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

/-- View the used edges of a physical pair of cells as the holes of
its rectangular ledger. -/
def placementFibreHoles (used : Finset (Sym2 V)) (x y : C) :
    Finset (ReserveFibre cell x × ReserveFibre cell y) :=
  univ.filter (fun r => s(r.1.1,r.2.1) ∈ used)

theorem placement_fibre_holes_physical (used : Finset (Sym2 V)) :
    placementFibrePairs (placementFibreHoles (cell := cell) used x y) =
      placementCellPairs cell used x y := by
  ext e
  obtain ⟨u,v⟩ := e
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_map.mp h
    have hu : a.1 = u := congrArg Prod.fst he
    have hv : b.1 = v := congrArg Prod.snd he
    subst u v
    have hUsed : s(a.1,b.1) ∈ used := (mem_filter.mp hab).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hUsed⟩,a.2,b.2⟩
  · intro h
    obtain ⟨hUsed,hu,hv⟩ := mem_filter.mp h
    exact mem_map.mpr ⟨(⟨u,hu⟩,⟨v,hv⟩),
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hUsed).2⟩,rfl⟩

theorem placement_fibre_holes_degrees (used : Finset (Sym2 V)) :
    (∀ u : ReserveFibre cell x,
      (placementPartners (placementFibreHoles (cell := cell) used x y) Prod.snd Prod.fst u).card =
        placementDirectedDegree cell used u.1 y) ∧
    ∀ v : ReserveFibre cell y,
      (placementPartners (placementFibreHoles (cell := cell) used x y) Prod.fst Prod.snd v).card =
        placementDirectedDegree cell used v.1 x := by
  constructor
  · intro u
    have h := congrArg Finset.card (placement_fibre_left_partners (placementFibreHoles used x y) u)
    rw [card_image_of_injective _ Subtype.val_injective,placement_fibre_holes_physical] at h
    exact h.symm.trans (by
      obtain ⟨u,hu⟩ := u
      cases hu
      exact placement_cell_partners_degree cell used u y)
  · intro v
    have h := congrArg Finset.card (placement_fibre_right_partners (placementFibreHoles used x y) v)
    rw [card_image_of_injective _ Subtype.val_injective,placement_fibre_holes_physical] at h
    exact h.symm.trans (by
      obtain ⟨v,hv⟩ := v
      cases hv
      exact placement_cell_partners_degree_reverse cell used v x)

#print axioms placement_fibre_pair_degrees
#print axioms placement_fixed_rows_of_fibre
#print axioms placement_fibre_holes_physical
#print axioms placement_fibre_holes_degrees

end

end DLP.PaperC
