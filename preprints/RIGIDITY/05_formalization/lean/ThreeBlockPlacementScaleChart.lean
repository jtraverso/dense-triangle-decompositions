import ThreeBlockPlacementBulkRecords

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V C : Type} [Fintype V] {cell : V → C}

abbrev PlacementScaleCell (current : Finset C) := {x // x ∈ current}

scoped instance (priority := 2000) placementScaleCellDecidableEq [LinearOrder C]
    (current : Finset C) : DecidableEq (PlacementScaleCell current) :=
  LinearOrder.toDecidableEq

open scoped DLP.PaperC

/-- The vertices of a scale, grouped by their current cell. -/
abbrev PlacementScaleVertex (cell : V → C) (current : Finset C) :=
  Σ x : PlacementScaleCell current, ReserveFibre cell x.1

def placementScaleVertexEquiv (cell : V → C) (current : Finset C) :
    PlacementScaleVertex cell current ≃ {u : V // cell u ∈ current} where
  toFun a := ⟨a.2.1,a.2.2.symm ▸ a.1.2⟩
  invFun u := ⟨⟨cell u.1,u.2⟩,⟨u.1,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨u,hu⟩⟩
    dsimp at hu
    subst x
    rfl
  right_inv := by intro u; rfl

def placementScaleEmbed (cell : V → C) (current : Finset C) :
    PlacementScaleVertex cell current ↪ V :=
  (placementScaleVertexEquiv cell current).toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩

theorem placement_scale_embed_cell (current : Finset C) (u : PlacementScaleVertex cell current) :
    cell (placementScaleEmbed cell current u) = u.1.1 :=
  u.2.2

def placementScaleFibreEquiv (current : Finset C) (x : PlacementScaleCell current) :
    ReserveFibre (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current) x ≃
      ReserveFibre cell x.1 where
  toFun u := u.2 ▸ u.1.2
  invFun u := ⟨⟨x,u⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨y,u⟩,hy⟩
    dsimp at hy
    subst y
    rfl
  right_inv := by intro u; rfl

theorem placement_scale_fibre_embed (current : Finset C) (x : PlacementScaleCell current)
    (u : ReserveFibre (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current) x) :
    (placementScaleFibreEquiv current x u).1 = placementScaleEmbed cell current u.1 := by
  rcases u with ⟨⟨y,a⟩,hy⟩
  dsimp at hy
  subst y
  rfl

theorem placement_scale_order [Fintype C] [LinearOrder C] (current : Finset C) :
    Fintype.card (PlacementScaleVertex cell current) =
      ((univ : Finset V).filter (fun u => cell u ∈ current)).card := by
  rw [Fintype.card_congr (placementScaleVertexEquiv cell current),Fintype.card_subtype]

theorem placement_scale_fibre_card_le [LinearOrder C] (current : Finset C)
    (x : PlacementScaleCell current) :
    Fintype.card (ReserveFibre cell x.1) ≤ Fintype.card (PlacementScaleVertex cell current) := by
  exact Fintype.card_le_of_injective (fun u : ReserveFibre cell x.1 =>
    (⟨x,u⟩ : PlacementScaleVertex cell current)) (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)

private theorem placement_scale_sum [Fintype C] [LinearOrder C] (current : Finset C)
    (f : V → ℕ) (hSupport : ∀ u, 0 < f u → cell u ∈ current) :
    (∑ u : PlacementScaleVertex cell current, f (placementScaleEmbed cell current u)) = ∑ u, f u := by
  calc
    _ = ∑ u : {u : V // cell u ∈ current}, f u.1 :=
      (placementScaleVertexEquiv cell current).sum_comp (fun u => f u.1)
    _ = ∑ u ∈ (univ : Finset V).filter (fun u => cell u ∈ current), f u :=
      (sum_subtype _ (fun u => by simp) f).symm
    _ = _ := sum_subset (filter_subset _ _) (fun u _ hu =>
      Nat.eq_zero_of_not_pos (fun hp => hu (mem_filter.mpr ⟨mem_univ _,hSupport u hp⟩)))

/-- Restrict an internal type to the compact vertex set of its scale.
The omitted vertices have zero record in all three cells. -/
def PlacementDemand.onScale [Fintype C] [LinearOrder C] (P : PlacementDemand cell) (current : Finset C)
    (hX : P.x ∈ current) (hY : P.y ∈ current) (hZ : P.z ∈ current) :
    PlacementDemand (Sigma.fst : PlacementScaleVertex cell current → PlacementScaleCell current) where
  x := ⟨P.x,hX⟩
  y := ⟨P.y,hY⟩
  z := ⟨P.z,hZ⟩
  xy := fun h => P.xy (congrArg Subtype.val h)
  xz := fun h => P.xz (congrArg Subtype.val h)
  yz := fun h => P.yz (congrArg Subtype.val h)
  count := P.count
  first u := P.first (placementScaleEmbed cell current u)
  second u := P.second (placementScaleEmbed cell current u)
  third u := P.third (placementScaleEmbed cell current u)
  firstTotal :=
    (placement_scale_sum current P.first (fun u hu => (P.firstSupport u hu).symm ▸ hX)).trans P.firstTotal
  secondTotal :=
    (placement_scale_sum current P.second (fun u hu => (P.secondSupport u hu).symm ▸ hY)).trans P.secondTotal
  thirdTotal :=
    (placement_scale_sum current P.third (fun u hu => (P.thirdSupport u hu).symm ▸ hZ)).trans P.thirdTotal
  firstSupport u h := Subtype.ext (u.2.2.symm.trans (P.firstSupport _ h))
  secondSupport u h := Subtype.ext (u.2.2.symm.trans (P.secondSupport _ h))
  thirdSupport u h := Subtype.ext (u.2.2.symm.trans (P.thirdSupport _ h))

theorem placement_on_scale_directed_load [Fintype C] [LinearOrder C] (P : PlacementDemand cell)
    (current : Finset C) (hX : P.x ∈ current) (hY : P.y ∈ current) (hZ : P.z ∈ current)
    (u : PlacementScaleVertex cell current) (y : PlacementScaleCell current) :
    (P.onScale current hX hY hZ).directedLoad u y =
      P.directedLoad (placementScaleEmbed cell current u) y.1 := by
  simp only [PlacementDemand.directedLoad,PlacementDemand.Contains,PlacementDemand.degree,
    PlacementDemand.onScale,placement_scale_embed_cell,ne_eq,Subtype.ext_iff]

#print axioms placementScaleFibreEquiv
#print axioms placement_scale_order
#print axioms placement_scale_fibre_card_le
#print axioms PlacementDemand.onScale
#print axioms placement_on_scale_directed_load

end

end DLP.PaperC
