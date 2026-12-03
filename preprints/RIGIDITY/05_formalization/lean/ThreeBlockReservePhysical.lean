module

public import ThreeBlockReserveOctahedra
public import RequestProject.TypedTriangle.Absorb

@[expose] public section

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

omit [Fintype V] in
/-- A typed triangle indicator is the sum of its three edge units. -/
theorem reserveTriangleColumn_eq_ind {u v z : V} (huv : u ≠ v) (huz : u ≠ z)
    (hvz : v ≠ z) :
    reserveTriangleColumn (fun a b : V => s(a,b)) u v z = ind (triEdges {u,v,z}) := by
  rw [triEdges_eq_insert_wedge huv huz hvz]
  funext e
  have h₁ : s(u,v) ≠ s(u,z) := by simp [huz, hvz]
  have h₂ : s(u,v) ≠ s(v,z) := by simp [huv, huz, hvz]
  have h₃ : s(u,z) ≠ s(v,z) := by simp [huv, huz]
  by_cases ha : e = s(u,v) <;> by_cases hb : e = s(u,z) <;> by_cases hc : e = s(v,z) <;>
    simp_all [reserveTriangleColumn, triangleCharge, reserveEdgeUnit, ind, wedge]

/-- The local octahedral construction now supplies the span replacement
hypothesis rather than taking it as an input. Hence it transfers an
integer demand supported on the reserve to the reserve's physical lattice. -/
theorem reserve_isPhysical_of_local_clones {G H : Host V I} (F : Set (Multiset I))
    {J : Finset (Sym2 V)} (missing : Finset (Sym2 V)) (canonical : Sym2 V → Sym2 V → ℤ)
    (hCover : ∀ u v z,
      ReserveClean (fun a b : V => s(a,b)) missing (IsAllowed G F) u v z →
        IsAllowed H F {u,v,z})
    (hCanonical : ReserveCanonicalClones (fun a b : V => s(a,b)) missing
      (IsAllowed G F) canonical)
    (hOctahedral : ReserveOctahedralClones (fun a b : V => s(a,b)) missing
      (IsAllowed G F))
    (hFull : IsPhysical G F J) (hMissing : Disjoint missing J) :
    IsPhysical H F J := by
  unfold IsPhysical lattice at *
  refine supported_span_transfer _ _ missing canonical ?_ hFull ?_
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨u,v,z,huv,huz,hvz,rfl⟩ := card_eq_three.mp hT.1
    change removeCanonical missing canonical (ind (triEdges {u,v,z})) ∈ lattice H F
    rw [← reserveTriangleColumn_eq_ind huv huz hvz]
    apply reserve_local_replacement_of_clones (fun a b : V => s(a,b)) (fun a b => by
      simp [Sym2.eq_iff]) missing (IsAllowed G F) canonical (lattice H F) _ hCanonical
      hOctahedral hT
    intro a b c h
    have hT' := hCover a b c h
    obtain ⟨hab,hac,hbc⟩ := distinct_of_card_three hT'.1
    rw [reserveTriangleColumn_eq_ind hab hac hbc]
    exact isPhysical_triEdges hT'
  · intro e he
    simp [ind, disjoint_left.mp hMissing he]

#print axioms reserve_isPhysical_of_local_clones

end

end DLP.PaperC
