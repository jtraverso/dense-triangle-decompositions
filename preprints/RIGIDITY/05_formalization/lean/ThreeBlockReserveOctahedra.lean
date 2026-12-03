module

public import ThreeBlockReserveTransfer

@[expose] public section

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V E : Type*}

/-- The signed edge basis vector at a single edge. -/
def reserveEdgeUnit (edge : E) : E → ℤ := fun e => if e = edge then 1 else 0

/-- The integer boundary of the three pairs, with unordered edges supplied
by the pair map. -/
def reserveTriangleColumn (pair : V → V → E) (u v z : V) : E → ℤ :=
  triangleCharge (fun a b => reserveEdgeUnit (pair a b)) u v z

/-- A full-template triangle whose three edges survive. -/
def ReserveClean (pair : V → V → E) (missing : Finset E) (allowed : Finset V → Prop)
    (u v z : V) : Prop :=
  allowed {u,v,z} ∧ pair u v ∉ missing ∧ pair u z ∉ missing ∧ pair v z ∉ missing

/-- An allowed triangle with a surviving wedge, in any of the three
orientations. -/
def ReserveWedge (pair : V → V → E) (missing : Finset E) (allowed : Finset V → Prop)
    (u v z : V) : Prop :=
  allowed {u,v,z} ∧
    ((pair u z ∉ missing ∧ pair v z ∉ missing) ∨
     (pair u v ∉ missing ∧ pair v z ∉ missing) ∨
     (pair u v ∉ missing ∧ pair u z ∉ missing))

private theorem removeCanonical_edgeUnit (missing : Finset E) (canonical : E → E → ℤ)
    (edge : E) :
    removeCanonical missing canonical (reserveEdgeUnit edge) =
      reserveEdgeUnit edge - if edge ∈ missing then canonical edge else 0 := by
  change reserveEdgeUnit edge - (∑ e ∈ missing, reserveEdgeUnit edge e • canonical e) = _
  simp only [reserveEdgeUnit, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']

private theorem removeCanonical_triangleColumn (pair : V → V → E) (missing : Finset E)
    (canonical : E → E → ℤ) (u v z : V) :
    removeCanonical missing canonical (reserveTriangleColumn pair u v z) =
      triangleCharge (fun a b => removeCanonical missing canonical (reserveEdgeUnit (pair a b)))
        u v z := by
  simp only [reserveTriangleColumn, triangleCharge, map_add]

private theorem reserveClean_mem (pair : V → V → E) (missing : Finset E)
    (allowed : Finset V → Prop) (L : Submodule ℤ (E → ℤ))
    (hClean : ∀ u v z, ReserveClean pair missing allowed u v z →
      reserveTriangleColumn pair u v z ∈ L)
    (canonical : E → E → ℤ) {u v z : V}
    (h : ReserveClean pair missing allowed u v z) :
    removeCanonical missing canonical (reserveTriangleColumn pair u v z) ∈ L := by
  rw [removeCanonical_triangleColumn]
  simp only [triangleCharge, removeCanonical_edgeUnit, ite_eq_right h.2.1,
    ite_eq_right h.2.2.1, ite_eq_right h.2.2.2, sub_zero]
  exact hClean u v z h

/-- The six present triangles around a missing pair supply its canonical
replacement. Both third vertices need to complete the same missing pair. -/
def ReserveCanonicalClones (pair : V → V → E) (missing : Finset E)
    (allowed : Finset V → Prop) (canonical : E → E → ℤ) : Prop :=
  ∀ u v z, allowed {u,v,z} → pair u v ∈ missing →
    pair u z ∉ missing → pair v z ∉ missing →
    ∃ c x y, canonical (pair u v) = reserveTriangleColumn pair u v c ∧
      ReserveClean pair missing allowed u y z ∧ ReserveClean pair missing allowed x v z ∧
      ReserveClean pair missing allowed x y c ∧ ReserveClean pair missing allowed u y c ∧
      ReserveClean pair missing allowed x v c ∧ ReserveClean pair missing allowed x y z

/-- Three faces of the octahedral exchange retain a root pair. Its other
four faces lie entirely on surviving pairs. -/
def ReserveOctahedralClones (pair : V → V → E) (missing : Finset E)
    (allowed : Finset V → Prop) : Prop :=
  ∀ u v z, allowed {u,v,z} →
    ∃ x y w, ReserveWedge pair missing allowed u v w ∧
      ReserveWedge pair missing allowed u y z ∧
      ReserveWedge pair missing allowed x v z ∧
      ReserveClean pair missing allowed x y w ∧
      ReserveClean pair missing allowed u y w ∧
      ReserveClean pair missing allowed x v w ∧
      ReserveClean pair missing allowed x y z

private theorem reserve_wedge_mem (pair : V → V → E) (hSymm : ∀ x y, pair x y = pair y x)
    (missing : Finset E) (allowed : Finset V → Prop) (canonical : E → E → ℤ)
    (L : Submodule ℤ (E → ℤ))
    (hClean : ∀ u v z, ReserveClean pair missing allowed u v z →
      reserveTriangleColumn pair u v z ∈ L)
    (hCanonical : ReserveCanonicalClones pair missing allowed canonical)
    {u v z : V} (h : ReserveWedge pair missing allowed u v z) :
    removeCanonical missing canonical (reserveTriangleColumn pair u v z) ∈ L := by
  have first (a b c : V) (ha : allowed {a,b,c}) (hac : pair a c ∉ missing)
      (hbc : pair b c ∉ missing) :
      removeCanonical missing canonical (reserveTriangleColumn pair a b c) ∈ L := by
    by_cases hab : pair a b ∈ missing
    · obtain ⟨d,x,y,heq,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hCanonical a b c ha hab hac hbc
      have hrepair :
          removeCanonical missing canonical (reserveTriangleColumn pair a b c) =
            reserveTriangleColumn pair a b c - reserveTriangleColumn pair a b d := by
        rw [removeCanonical_triangleColumn]
        simp only [triangleCharge, reserveTriangleColumn, removeCanonical_edgeUnit,
          ite_eq_left hab, ite_eq_right hac, ite_eq_right hbc, heq, sub_zero]
        abel
      rw [hrepair]
      change triangleCharge _ a b c - triangleCharge _ a b d ∈ L
      rw [canonical_triangle_charge_exchange
        (fun i j => reserveEdgeUnit (pair i j)) a b c d x y]
      exact L.sub_mem (L.sub_mem (L.sub_mem
        (L.add_mem (L.add_mem (hClean _ _ _ h₁) (hClean _ _ _ h₂)) (hClean _ _ _ h₃))
        (hClean _ _ _ h₄)) (hClean _ _ _ h₅)) (hClean _ _ _ h₆)
    · exact reserveClean_mem pair missing allowed L hClean canonical ⟨ha,hab,hac,hbc⟩
  obtain ⟨ha, hw | hw | hw⟩ := h
  · exact first u v z ha hw.1 hw.2
  · have ht : ({u,z,v} : Finset V) = {u,v,z} := by
      ext x
      simp [or_comm]
    have hc : reserveTriangleColumn pair u z v = reserveTriangleColumn pair u v z := by
      dsimp only [reserveTriangleColumn, triangleCharge]
      rw [hSymm z v]
      abel
    rw [← hc]
    exact first u z v (ht ▸ ha) hw.1 (by simpa only [hSymm z v] using hw.2)
  · have ht : ({v,z,u} : Finset V) = {u,v,z} := by
      ext x
      simp [or_comm, or_left_comm]
    have hc : reserveTriangleColumn pair v z u = reserveTriangleColumn pair u v z := by
      dsimp only [reserveTriangleColumn, triangleCharge]
      rw [hSymm v u, hSymm z u]
      abel
    rw [← hc]
    exact first v z u (ht ▸ ha) (by simpa only [hSymm v u] using hw.1)
      (by simpa only [hSymm z u] using hw.2)

/-- The octahedral and canonical clone systems give local replacement
columns for every full-template triangle, including those with three
missing edges. -/
theorem reserve_local_replacement_of_clones
    (pair : V → V → E) (hSymm : ∀ x y, pair x y = pair y x)
    (missing : Finset E) (allowed : Finset V → Prop) (canonical : E → E → ℤ)
    (L : Submodule ℤ (E → ℤ))
    (hClean : ∀ u v z, ReserveClean pair missing allowed u v z →
      reserveTriangleColumn pair u v z ∈ L)
    (hCanonical : ReserveCanonicalClones pair missing allowed canonical)
    (hOctahedral : ReserveOctahedralClones pair missing allowed)
    {u v z : V} (h : allowed {u,v,z}) :
    removeCanonical missing canonical (reserveTriangleColumn pair u v z) ∈ L := by
  obtain ⟨x,y,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hOctahedral u v z h
  have wedge (a b c : V) (h : ReserveWedge pair missing allowed a b c) :=
    reserve_wedge_mem pair hSymm missing allowed canonical L hClean hCanonical h
  have clean (a b c : V) (h : ReserveClean pair missing allowed a b c) :=
    reserveClean_mem pair missing allowed L hClean canonical h
  have hocta : reserveTriangleColumn pair u v z =
      reserveTriangleColumn pair u v w + reserveTriangleColumn pair u y z +
      reserveTriangleColumn pair x v z + reserveTriangleColumn pair x y w -
      reserveTriangleColumn pair u y w - reserveTriangleColumn pair x v w -
      reserveTriangleColumn pair x y z :=
    octahedral_charge_exchange (fun a b => reserveEdgeUnit (pair a b)) u v z x y w
  rw [hocta]
  simp only [map_add, map_sub]
  exact L.sub_mem (L.sub_mem (L.sub_mem
    (L.add_mem (L.add_mem (L.add_mem (wedge _ _ _ h₁) (wedge _ _ _ h₂)) (wedge _ _ _ h₃))
      (clean _ _ _ h₄)) (clean _ _ _ h₅)) (clean _ _ _ h₆)) (clean _ _ _ h₇)

#print axioms reserve_local_replacement_of_clones

end

end DLP.PaperC
