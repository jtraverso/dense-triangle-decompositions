import ThreeBlockPlacementPairRecords

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I J L : Type*} [Fintype V] [Fintype J] {cell : V → C}

/-- The support of a permitted type certifies every host edge
between its two chosen cells. In the ledger, the only holes
in such a pair are therefore the already occupied edges. -/
theorem placement_pair_ledger_live_iff_not_used
    (G : Host V I) (F : Set (Multiset I)) (demand : J → PlacementDemand cell)
    (kind : J → L) (used : Finset (Sym2 V)) (x y : C) (hne : x ≠ y)
    (hTypes : (placementPairTypes demand x y).Nonempty)
    (hAllow : ∀ i, (demand i).Allows G F)
    (hNonempty : ∀ i z, (demand i).Contains z → Nonempty (ReserveFibre cell z))
    (hLoad : ∀ u c, placementDirectedDegree cell (edges G \ used) u c =
      ∑ i, (demand i).directedLoad u c) :
    let D := placement_pair_ledger demand kind (edges G \ used) x y hne hTypes hLoad
    ∀ u v, D.live u v ↔ (u,v) ∉ placementFibreHoles used x y := by
  intro D u v
  obtain ⟨i,hi⟩ := hTypes
  let P := demand i
  obtain ⟨hx,hy⟩ := (placement_mem_pair_types demand x y i).mp hi
  let rep (z : {z // P.Contains z}) : V :=
    if z.1 = x then u.1 else if z.1 = y then v.1 else
      (Classical.choice (hNonempty i z.1 z.2)).1
  have hRep (z : {z // P.Contains z}) : cell (rep z) = z.1 := by
    unfold rep
    split
    · rename_i he
      exact u.2.trans he.symm
    · split
      · rename_i he
        exact v.2.trans he.symm
      · exact (Classical.choice (hNonempty i z.1 z.2)).2
  let a : {z // P.Contains z} := ⟨P.x,Or.inl rfl⟩
  let b : {z // P.Contains z} := ⟨P.y,Or.inr (Or.inl rfl)⟩
  let c : {z // P.Contains z} := ⟨P.z,Or.inr (Or.inr rfl)⟩
  have hT := hAllow i (rep a) (rep b) (rep c) (hRep a) (hRep b) (hRep c)
  have hMem (z : {z // P.Contains z}) : rep z ∈ ({rep a,rep b,rep c} : Finset V) := by
    have he : z = a ∨ z = b ∨ z = c := by
      rcases z.2 with he | he | he
      · exact Or.inl (Subtype.ext he.symm)
      · exact Or.inr (Or.inl (Subtype.ext he.symm))
      · exact Or.inr (Or.inr (Subtype.ext he.symm))
    rcases he with rfl | rfl | rfl <;> simp
  have hU : rep ⟨x,hx⟩ = u.1 := by simp [rep]
  have hV : rep ⟨y,hy⟩ = v.1 := by simp [rep,hne.symm]
  have hu := hU ▸ hMem ⟨x,hx⟩
  have hv := hV ▸ hMem ⟨y,hy⟩
  have hAdj := hT.2.1 u.1 hu v.1 hv (fun he => hne
    (u.2.symm.trans ((congrArg cell he).trans v.2)))
  have hEdge : s(u.1,v.1) ∈ edges G := by simpa [edges] using hAdj
  change s(u.1,v.1) ∈ edges G \ used ↔ _
  simp [hEdge,placementFibreHoles]

#print axioms placement_pair_ledger_live_iff_not_used

end

end DLP.PaperC
