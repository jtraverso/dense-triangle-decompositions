import ThreeBlockPlacementBulkRecords

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {C J I : Type} [Fintype C] [Fintype J]

local instance (priority := 2000) {X : C → Type} : DecidableEq (Sigma X) :=
  fun a b => Classical.propDecidable (a = b)

private theorem placement_sigma_directed_degree (X : C → Type) [∀ x, Fintype (X x)]
    (E : Finset (Sym2 (Sigma X))) (u : Sigma X) (b : C) :
    (placementDirectedDegree Sigma.fst E u b : ℤ) =
      ∑ v : X b, ind E s(u,⟨b,v⟩) := by
  have he : (placementDirectedDegree Sigma.fst E u b : ℤ) =
      ∑ v : Sigma X, if v.1 = b then ind E s(u,v) else 0 := by
    unfold placementDirectedDegree
    rw [card_filter]
    push_cast
    apply sum_congr rfl
    intro v _
    by_cases hv : v.1 = b <;> by_cases he : s(u,v) ∈ E <;> simp [hv,he,ind]
  rw [he,Fintype.sum_sigma]
  rw [sum_eq_single b]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

/-- The directed bulk records of the physical reserve supply all
integer lattice equations. The quotient edge equations follow by
summing the link equations over the root cell. -/
theorem placement_bulk_physical_of_directed (X : C → Type) [∀ x, Fintype (X x)]
    (o : ∀ i, X i) (G H : Host (Sigma X) I) (F : Set (Multiset I))
    (P : C → C → C → Prop)
    (demand : J → PlacementDemand (Sigma.fst : Sigma X → C)) (bulk : J → Prop)
    (hP₁ : ∀ x y z, P y x z ↔ P x y z) (hP₂ : ∀ x y z, P x z y ↔ P x y z)
    (hAllowed : ∀ x y z (a : X x) (b : X y) (c : X z),
      IsAllowed G F {⟨x,a⟩,⟨y,b⟩,⟨z,c⟩} ↔ P x y z)
    (hBulk : ∀ i, bulk i → ∀ x y z, (demand i).signature = {x,y,z} → P x y z)
    (hDirected : ∀ u y, placementDirectedDegree Sigma.fst (edges H) u y =
      ∑ i ∈ univ.filter bulk, (demand i).directedLoad u y) :
    IsPhysical G F (edges H) := by
  let q := placementBulkQuotient demand bulk
  let l (x y z : C) (a : X x) :=
    placementBulkLink demand bulk x y z ⟨⟨x,a⟩,rfl⟩
  have hl (x y : C) (a : X x) :
      (∑ z, l x y z a) = ∑ b : X y, ind (edges H) s(⟨x,a⟩,⟨y,b⟩) := by
    rw [← placement_sigma_directed_degree]
    rw [placement_bulk_link_pair_sum]
    exact_mod_cast (hDirected ⟨x,a⟩ y).symm
  have hTotal (x y z : C) : (∑ a, l x y z a) = q x y z := by
    let e : X x ≃ ReserveFibre (Sigma.fst : Sigma X → C) x :=
      { toFun := fun a => ⟨⟨x,a⟩,rfl⟩
        invFun := fun a => a.2 ▸ a.1.2
        left_inv := by intro a; rfl
        right_inv := by rintro ⟨⟨j,a⟩,ha⟩; dsimp at ha; subst j; rfl }
    calc
      _ = ∑ u : ReserveFibre (Sigma.fst : Sigma X → C) x, placementBulkLink demand bulk x y z u :=
        e.sum_comp (placementBulkLink demand bulk x y z)
      _ = _ := placement_bulk_link_total demand bulk x y z
  refine reserve_physical_of_integer_records X o G H F P q l hP₁ hP₂ hAllowed
    (placement_bulk_quotient_swap demand bulk) (placement_bulk_quotient_swap_last demand bulk)
    (fun x y z a => placement_bulk_link_swap demand bulk x y z ⟨⟨x,a⟩,rfl⟩)
    ?_ ?_ ?_ hl hTotal
  · intro x y z h
    apply sum_eq_zero
    intro i hi
    obtain ⟨hb,he⟩ := (mem_filter.mp hi).2
    exact (h (hBulk i hb x y z he)).elim
  · intro x y z h a
    apply sum_eq_zero
    intro i hi
    obtain ⟨hb,he⟩ := (mem_filter.mp hi).2
    exact (h (hBulk i hb x y z he)).elim
  · intro x y
    calc
      (∑ z, q x y z) = ∑ z, ∑ a : X x, l x y z a := sum_congr rfl (fun z _ => (hTotal x y z).symm)
      _ = ∑ a : X x, ∑ z, l x y z a := sum_comm
      _ = _ := sum_congr rfl (fun a _ => hl x y a)

#print axioms placement_bulk_physical_of_directed

end

end DLP.PaperC
