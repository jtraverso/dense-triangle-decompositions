import ThreeBlockPlacementFibrePairs
import ThreeBlockPlacementOrdered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C J L : Type*} [Fintype V] [Fintype J] {cell : V → C}

private theorem placement_supported_cell_sum (f : V → ℕ) (x : C)
    (h : ∀ u, 0 < f u → cell u = x) :
    (∑ u : ReserveFibre cell x, f u.1) = ∑ u, f u := by
  trans ∑ u ∈ (univ : Finset V).filter (fun u => cell u = x), f u
  · rw [sum_subtype (p := fun u => cell u = x) _ (fun u => by simp)]
  · apply sum_subset (filter_subset _ _)
    intro u _ hu
    exact Nat.eq_zero_of_not_pos (fun hp => hu (mem_filter.mpr ⟨mem_univ _,h u hp⟩))

theorem PlacementDemand.degree_eq_zero_outside (P : PlacementDemand cell) (u : V)
    (h : ¬ P.Contains (cell u)) : P.degree u = 0 := by
  have h₁ := Nat.eq_zero_of_not_pos (fun hp => h (Or.inl (P.firstSupport u hp).symm))
  have h₂ := Nat.eq_zero_of_not_pos (fun hp => h (Or.inr (Or.inl (P.secondSupport u hp).symm)))
  have h₃ := Nat.eq_zero_of_not_pos (fun hp => h (Or.inr (Or.inr (P.thirdSupport u hp).symm)))
  simp [PlacementDemand.degree,h₁,h₂,h₃]

/-- The degree records of a type have the same mass in each
of its three cells. -/
theorem PlacementDemand.sum_degree_fibre (P : PlacementDemand cell) (x : C)
    (hx : P.Contains x) : (∑ u : ReserveFibre cell x, P.degree u.1) = P.count := by
  have h₁ (u : V) (hu : cell u ≠ P.x) : P.first u = 0 :=
    Nat.eq_zero_of_not_pos (fun h => hu (P.firstSupport u h))
  have h₂ (u : V) (hu : cell u ≠ P.y) : P.second u = 0 :=
    Nat.eq_zero_of_not_pos (fun h => hu (P.secondSupport u h))
  have h₃ (u : V) (hu : cell u ≠ P.z) : P.third u = 0 :=
    Nat.eq_zero_of_not_pos (fun h => hu (P.thirdSupport u h))
  rcases hx with rfl | rfl | rfl
  · calc
      _ = ∑ u : ReserveFibre cell P.x, P.first u.1 := by
        apply sum_congr rfl
        intro u _
        simp [PlacementDemand.degree,h₂ _ (u.2 ▸ P.xy),h₃ _ (u.2 ▸ P.xz)]
      _ = _ := (placement_supported_cell_sum P.first P.x P.firstSupport).trans P.firstTotal
  · calc
      _ = ∑ u : ReserveFibre cell P.y, P.second u.1 := by
        apply sum_congr rfl
        intro u _
        simp [PlacementDemand.degree,h₁ _ (u.2 ▸ P.xy.symm),h₃ _ (u.2 ▸ P.yz)]
      _ = _ := (placement_supported_cell_sum P.second P.y P.secondSupport).trans P.secondTotal
  · calc
      _ = ∑ u : ReserveFibre cell P.z, P.third u.1 := by
        apply sum_congr rfl
        intro u _
        simp [PlacementDemand.degree,h₁ _ (u.2 ▸ P.xz.symm),h₂ _ (u.2 ▸ P.yz.symm)]
      _ = _ := (placement_supported_cell_sum P.third P.z P.thirdSupport).trans P.thirdTotal

theorem placement_load_sum_indexed (types : List (PlacementDemand cell)) (u : V) (x : C) :
    (∑ i : Fin types.length, (types.get i).directedLoad u x) = placementLoadSum types u x := by
  induction types with
  | nil => simp [placementLoadSum]
  | cons P tail ih =>
      change (∑ i : Fin (tail.length+1), ((P::tail).get i).directedLoad u x) = _
      rw [Fin.sum_univ_succ]
      change P.directedLoad u x + (∑ i : Fin tail.length, (tail.get i).directedLoad u x) = _
      rw [ih]
      rfl

theorem placement_available_fibre_degrees (available : Finset (Sym2 V)) (x y : C) :
    (∀ u : ReserveFibre cell x,
      ((univ : Finset (ReserveFibre cell y)).filter (fun v => s(u.1,v.1) ∈ available)).card =
        placementDirectedDegree cell available u.1 y) ∧
    (∀ v : ReserveFibre cell y,
      ((univ : Finset (ReserveFibre cell x)).filter (fun u => s(u.1,v.1) ∈ available)).card =
        placementDirectedDegree cell available v.1 x) := by
  obtain ⟨hX,hY⟩ := placement_fibre_holes_degrees (cell := cell) (x := x) (y := y) available
  constructor
  · intro u
    have he : placementPartners (placementFibreHoles available x y) Prod.snd Prod.fst u =
        (univ.filter (fun v : ReserveFibre cell y => s(u.1,v.1) ∈ available)) := by
      ext v
      simp only [placementPartners,placementFibreHoles,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨⟨a,b⟩,⟨h,ha⟩,hb⟩
        exact ha ▸ hb ▸ h
      · intro h
        exact ⟨(u,v),⟨h,rfl⟩,rfl⟩
    exact (congrArg Finset.card he).symm.trans (hX u)
  · intro v
    have he : placementPartners (placementFibreHoles available x y) Prod.fst Prod.snd v =
        (univ.filter (fun u : ReserveFibre cell x => s(u.1,v.1) ∈ available)) := by
      ext u
      simp only [placementPartners,placementFibreHoles,mem_filter,mem_univ,true_and,mem_image]
      constructor
      · rintro ⟨⟨a,b⟩,⟨h,hb⟩,ha⟩
        exact ha ▸ hb ▸ h
      · intro h
        exact ⟨(u,v),⟨h,rfl⟩,rfl⟩
    exact (congrArg Finset.card he).symm.trans (hY v)

def placementPairTypes (demand : J → PlacementDemand cell) (x y : C) : Finset J :=
  univ.filter (fun j => (demand j).Contains x ∧ (demand j).Contains y)

theorem placement_mem_pair_types (demand : J → PlacementDemand cell) (x y : C) (j : J) :
    j ∈ placementPairTypes demand x y ↔ (demand j).Contains x ∧ (demand j).Contains y := by
  simp [placementPairTypes]

def placementPairClass (demand : J → PlacementDemand cell) (kind : J → L) (x y : C) (l : L) :
    Finset J :=
  (placementPairTypes demand x y).filter (fun j => kind j = l)

private theorem placement_pair_sum_grouped (demand : J → PlacementDemand cell)
    (kind : J → L) (x y : C) (f : J → ℕ) :
    (∑ l : ↥((placementPairTypes demand x y).image kind),
      ∑ i ∈ placementPairClass demand kind x y l.1, f i) = ∑ i ∈ placementPairTypes demand x y, f i := by
  let labels := (placementPairTypes demand x y).image kind
  calc
    _ = ∑ l ∈ labels, ∑ i ∈ placementPairClass demand kind x y l, f i :=
      (sum_subtype (p := fun l => l ∈ labels) labels (fun _ => Iff.rfl)
        (fun l => ∑ i ∈ placementPairClass demand kind x y l, f i)).symm
    _ = _ := sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem kind hi) f

theorem placement_pair_degree_sum (demand : J → PlacementDemand cell)
    (x y : C) (hne : x ≠ y) (u : ReserveFibre cell x) :
    (∑ i ∈ placementPairTypes demand x y, (demand i).degree u.1) =
      ∑ i, (demand i).directedLoad u.1 y := by
  have hu : cell u.1 ≠ y := fun he => hne (u.2.symm.trans he)
  rw [placementPairTypes, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : (demand i).Contains x ∧ (demand i).Contains y
  · rw [ite_eq_left hi,PlacementDemand.directedLoad,ite_eq_left ⟨hi.2,hu⟩]
  · rw [ite_eq_right hi]
    by_cases hy : (demand i).Contains y
    · have hx : ¬ (demand i).Contains (cell u.1) := fun hx => hi ⟨by simpa only [u.2] using hx,hy⟩
      rw [PlacementDemand.directedLoad,ite_eq_left ⟨hy,hu⟩, (demand i).degree_eq_zero_outside _ hx]
    · rw [PlacementDemand.directedLoad,ite_eq_right (fun h => hy h.1)]

/-- Read a physical pair from the remaining degree equations. The
label map can keep a crossing type separate and aggregate every
internal bulk type into one reserve label. -/
def placement_pair_ledger (demand : J → PlacementDemand cell) (kind : J → L)
    (available : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hLoad : ∀ u c, placementDirectedDegree cell available u c = ∑ i, (demand i).directedLoad u c) :
    ReservePairLedger (ReserveFibre cell x) (ReserveFibre cell y) L where
  labels := (placementPairTypes demand x y).image kind
  nonempty := hTypes.image kind
  live u v := s(u.1,v.1) ∈ available
  mass l := ∑ i ∈ placementPairClass demand kind x y l.1, (demand i).count
  left u l := ∑ i ∈ placementPairClass demand kind x y l.1, (demand i).degree u.1
  right v l := ∑ i ∈ placementPairClass demand kind x y l.1, (demand i).degree v.1
  leftSum u := by
    rw [placement_pair_sum_grouped,placement_pair_degree_sum demand x y hne u,← hLoad]
    convert ((placement_available_fibre_degrees available x y).1 u).symm using 3 <;>
      ext v <;> simp only [mem_filter,mem_univ,true_and]
  rightSum v := by
    rw [placement_pair_sum_grouped]
    have he : placementPairTypes demand x y = placementPairTypes demand y x := by
      ext i
      simp only [placement_mem_pair_types,and_comm]
    rw [he,placement_pair_degree_sum demand y x hne.symm v,← hLoad]
    convert ((placement_available_fibre_degrees available x y).2 v).symm using 3 <;>
      ext u <;> simp only [mem_filter,mem_univ,true_and]
  leftMass l := by
    rw [sum_comm]
    exact sum_congr rfl (fun i hi => (demand i).sum_degree_fibre x
      ((placement_mem_pair_types demand x y i).mp (mem_filter.mp hi).1).1)
  rightMass l := by
    rw [sum_comm]
    exact sum_congr rfl (fun i hi => (demand i).sum_degree_fibre y
      ((placement_mem_pair_types demand x y i).mp (mem_filter.mp hi).1).2)

#print axioms PlacementDemand.sum_degree_fibre
#print axioms placement_load_sum_indexed
#print axioms placement_pair_ledger

end

end DLP.PaperC
