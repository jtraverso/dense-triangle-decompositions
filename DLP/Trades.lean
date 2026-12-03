module

public import DLP.Complex
public import RequestProject.TypedTriangle.Basic
public import RequestProject.TypedTriangle.ApplicationsOctahedronLedger
public import PartitionedTriangleAbsorption.HingeTemplate

@[expose] public section

/-!
# Physical triangle trades

Integer triangle boundaries reuse `TypedTriangle.triEdges` and
`TypedTriangle.ind`.  The face lattice below is the same construction for an
arbitrary prescribed family of faces, rather than a family selected by labels.
-/

open Finset
open scoped Classical

noncomputable section

namespace DLP.Trades

variable {V : Type*}

def edgeVector (a b : V) : Sym2 V → ℤ :=
  TypedTriangle.ind {s(a, b)}

def triangleVector (a b c : V) : Sym2 V → ℤ :=
  TypedTriangle.ind (TypedTriangle.triEdges {a, b, c})

theorem triEdges_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    TypedTriangle.triEdges ({a, b, c} : Finset V) = {s(a, b), s(a, c), s(b, c)} := by
  ext e
  refine Sym2.inductionOn e (fun u v => ?_)
  simp only [TypedTriangle.mem_triEdges, Finset.mem_insert, Finset.mem_singleton,
    Sym2.eq_iff]
  aesop

theorem triangleVector_eq {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triangleVector a b c = edgeVector a b + edgeVector a c + edgeVector b c := by
  have he₁ : s(a, b) ≠ s(a, c) := by simp [hac, hbc]
  have he₂ : s(a, b) ≠ s(b, c) := by simp [hab, hac, hbc]
  have he₃ : s(a, c) ≠ s(b, c) := by simp [hab, hac]
  funext e
  simp only [triangleVector, triEdges_triple hab hac hbc, edgeVector,
    TypedTriangle.ind, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h₁ : e = s(a, b) <;> by_cases h₂ : e = s(a, c) <;>
    by_cases h₃ : e = s(b, c) <;> simp_all

/-- The integer span of physical boundaries of an arbitrary prescribed face family. -/
def faceLattice (faces : Finset (Finset V)) : Submodule ℤ (Sym2 V → ℤ) :=
  Submodule.span ℤ ((fun T => TypedTriangle.ind (TypedTriangle.triEdges T)) ''
    (faces : Set (Finset V)))

theorem triangleVector_mem {faces : Finset (Finset V)} {a b c : V}
    (h : ({a, b, c} : Finset V) ∈ faces) : triangleVector a b c ∈ faceLattice faces := by
  exact Submodule.subset_span ⟨{a, b, c}, h, rfl⟩

/-- Compatibility with the existing typed physical lattice. -/
theorem faceLattice_allowed [Fintype V] {I : Type*}
    (H : TypedTriangle.Host V I) (F : Set (Multiset I)) :
    faceLattice (TypedTriangle.allowed H F) = TypedTriangle.lattice H F := by
  unfold faceLattice TypedTriangle.lattice
  congr 1
  ext v
  simp [TypedTriangle.allowed]

/-- The octahedral/Pasch relation, with three opposite pairs represented by an embedding. -/
theorem octahedral_identity (ι : Fin 6 ↪ V) :
    triangleVector (ι 0) (ι 1) (ι 2) =
      triangleVector (ι 0) (ι 1) (ι 5) +
      triangleVector (ι 0) (ι 4) (ι 2) +
      triangleVector (ι 3) (ι 1) (ι 2) +
      triangleVector (ι 3) (ι 4) (ι 5) -
      triangleVector (ι 0) (ι 4) (ι 5) -
      triangleVector (ι 3) (ι 1) (ι 5) -
      triangleVector (ι 3) (ι 4) (ι 2) := by
  have hne : ∀ i j : Fin 6, i ≠ j → ι i ≠ ι j := fun _ _ h => ι.injective.ne h
  rw [triangleVector_eq (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide)),
    triangleVector_eq (hne 0 1 (by decide)) (hne 0 5 (by decide)) (hne 1 5 (by decide)),
    triangleVector_eq (hne 0 4 (by decide)) (hne 0 2 (by decide)) (hne 4 2 (by decide)),
    triangleVector_eq (hne 3 1 (by decide)) (hne 3 2 (by decide)) (hne 1 2 (by decide)),
    triangleVector_eq (hne 3 4 (by decide)) (hne 3 5 (by decide)) (hne 4 5 (by decide)),
    triangleVector_eq (hne 0 4 (by decide)) (hne 0 5 (by decide)) (hne 4 5 (by decide)),
    triangleVector_eq (hne 3 1 (by decide)) (hne 3 5 (by decide)) (hne 1 5 (by decide)),
    triangleVector_eq (hne 3 4 (by decide)) (hne 3 2 (by decide)) (hne 4 2 (by decide))]
  abel

/-- Seven allowed faces certify the missing eighth boundary in the physical lattice. -/
theorem octahedral_mem_lattice (faces : Finset (Finset V)) (ι : Fin 6 ↪ V)
    (h₁ : ({ι 0, ι 1, ι 5} : Finset V) ∈ faces)
    (h₂ : ({ι 0, ι 4, ι 2} : Finset V) ∈ faces)
    (h₃ : ({ι 3, ι 1, ι 2} : Finset V) ∈ faces)
    (h₄ : ({ι 3, ι 4, ι 5} : Finset V) ∈ faces)
    (h₅ : ({ι 0, ι 4, ι 5} : Finset V) ∈ faces)
    (h₆ : ({ι 3, ι 1, ι 5} : Finset V) ∈ faces)
    (h₇ : ({ι 3, ι 4, ι 2} : Finset V) ∈ faces) :
    triangleVector (ι 0) (ι 1) (ι 2) ∈ faceLattice faces := by
  rw [octahedral_identity ι]
  exact Submodule.sub_mem _
    (Submodule.sub_mem _
      (Submodule.sub_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.add_mem _ (triangleVector_mem h₁) (triangleVector_mem h₂))
            (triangleVector_mem h₃))
          (triangleVector_mem h₄))
        (triangleVector_mem h₅))
      (triangleVector_mem h₆))
    (triangleVector_mem h₇)

/-! ## Transport of the verified six-vertex hinge -/

def embeddedEdges {W : Type*} (ι : W ↪ V) (J : Finset (Sym2 W)) : Finset (Sym2 V) :=
  J.image (Sym2.map ι)

theorem triEdges_embedding {W : Type*} (ι : W ↪ V) (T : Finset W) :
    TypedTriangle.triEdges (T.map ι) = embeddedEdges ι (TypedTriangle.triEdges T) := by
  classical
  ext e
  constructor
  · intro he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hx, hy, hxy⟩ := TypedTriangle.mem_triEdges.mp he
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact mem_image.mpr ⟨s(u, v), TypedTriangle.mem_triEdges.mpr
        ⟨hu, hv, fun h => hxy (congrArg ι h)⟩, rfl⟩
  · intro he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    induction f using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, huv⟩ := TypedTriangle.mem_triEdges.mp hf
      exact TypedTriangle.mem_triEdges.mpr
        ⟨mem_map.mpr ⟨u, hu, rfl⟩, mem_map.mpr ⟨v, hv, rfl⟩,
          fun h => huv (ι.injective (by simpa only using h))⟩

theorem embedded_triEdges_triple {W : Type*} [DecidableEq W]
    (ι : W ↪ V) (a b c : W) :
    embeddedEdges ι (TypedTriangle.triEdges {a, b, c}) =
      TypedTriangle.triEdges {ι a, ι b, ι c} := by
  rw [← triEdges_embedding]
  simp

theorem embeddedEdges_disjoint {W : Type*} (ι : W ↪ V)
    {J K : Finset (Sym2 W)} (h : Disjoint J K) :
    Disjoint (embeddedEdges ι J) (embeddedEdges ι K) := by
  apply Finset.disjoint_left.mpr
  intro e heJ heK
  obtain ⟨a, ha, hae⟩ := mem_image.mp heJ
  obtain ⟨b, hb, hbe⟩ := mem_image.mp heK
  have hab : a = b := (Sym2.map.injective ι.injective) (hae.trans hbe.symm)
  exact Finset.disjoint_left.mp h ha (hab ▸ hb)

/-- Transfer only the physical decomposition geometry, supplying allowedness
in the target host explicitly. -/
theorem decomposition_embedding {W I : Type*} [DecidableEq W] [Fintype V]
    (ι : W ↪ V) (H : TypedTriangle.Host V I) (F : Set (Multiset I))
    {J : Finset (Sym2 W)} {D : Finset (Finset W)}
    (hpair : (D : Set (Finset W)).PairwiseDisjoint TypedTriangle.triEdges)
    (hcover : D.biUnion TypedTriangle.triEdges = J)
    (hallowed : ∀ T ∈ D, TypedTriangle.IsAllowed H F (T.map ι)) :
    TypedTriangle.IsDecomposition H F (embeddedEdges ι J)
      (D.image (fun T => T.map ι)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hT
    exact hallowed U hU
  · intro T hT U hU hne
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hU
    change Disjoint (TypedTriangle.triEdges (A.map ι)) (TypedTriangle.triEdges (B.map ι))
    rw [triEdges_embedding, triEdges_embedding]
    exact embeddedEdges_disjoint ι
      (hpair hA hB (fun h => hne (congrArg (fun T => T.map ι) h)))
  · ext e
    simp only [embeddedEdges, mem_biUnion, mem_image]
    constructor
    · rintro ⟨T, ⟨U, hU, rfl⟩, he⟩
      rw [triEdges_embedding] at he
      obtain ⟨f, hf, hfe⟩ := mem_image.mp he
      refine ⟨f, ?_, hfe⟩
      rw [← hcover]
      exact mem_biUnion.mpr ⟨U, hU, hf⟩
    · rintro ⟨f, hf, hfe⟩
      rw [← hcover] at hf
      obtain ⟨T, hT, hfT⟩ := mem_biUnion.mp hf
      refine ⟨T.map ι, ⟨T, hT, rfl⟩, ?_⟩
      rw [triEdges_embedding]
      exact mem_image.mpr ⟨f, hfT, hfe⟩

/-- Roots are `0=u, 1=v, 2=a, 3=b`; fresh vertices are `4=x, 5=y`. -/
def hingeEdges (ι : Fin 6 ↪ V) : Finset (Sym2 V) :=
  embeddedEdges ι TypedTriangle.Applications.Octahedron.core

def hingeMode (ι : Fin 6 ↪ V) (a b : Fin 6) : Finset (Finset V) :=
  (TypedTriangle.Applications.Octahedron.mode a b).image (fun T => T.map ι)

theorem hingeEdges_explicit (ι : Fin 6 ↪ V) :
    hingeEdges ι =
      {s(ι 0, ι 5), s(ι 4, ι 1), s(ι 4, ι 5), s(ι 4, ι 2),
        s(ι 4, ι 3), s(ι 5, ι 2), s(ι 5, ι 3)} := by
  simp [hingeEdges, embeddedEdges, TypedTriangle.Applications.Octahedron.core]

theorem hingeMode_explicit (ι : Fin 6 ↪ V) (a b : Fin 6) :
    hingeMode ι a b = {{ι 0, ι 5, ι a}, {ι 4, ι 1, ι a}, {ι 4, ι 5, ι b}} := by
  simp [hingeMode, TypedTriangle.Applications.Octahedron.mode]

theorem hinge_mode_decomposition [Fintype V] {I : Type*}
    (H : TypedTriangle.Host V I) (F : Set (Multiset I)) (ι : Fin 6 ↪ V)
    (a b : Fin 6) (hab : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
    (hall : ∀ T ∈ hingeMode ι a b, TypedTriangle.IsAllowed H F T) :
    TypedTriangle.IsDecomposition H F
      (hingeEdges ι ∪ TypedTriangle.wedge (ι 0) (ι 1) (ι a)) (hingeMode ι a b) := by
  have h := decomposition_embedding ι H F
    (TypedTriangle.Applications.Octahedron.mode_pairwise a b hab)
    (by simpa using TypedTriangle.Applications.Octahedron.mode_cover a b hab)
    (fun T hT => hall (T.map ι) (mem_image.mpr ⟨T, hT, rfl⟩))
  simpa only [hingeEdges, hingeMode, embeddedEdges, image_union,
    TypedTriangle.wedge, image_insert, image_singleton, Sym2.map_mk] using h

theorem hinge_avoids (ι : Fin 6 ↪ V) :
    Disjoint (hingeEdges ι)
      (TypedTriangle.triEdges {ι 0, ι 1, ι 2} ∪
        TypedTriangle.triEdges {ι 0, ι 1, ι 3}) := by
  have h := embeddedEdges_disjoint ι TypedTriangle.Applications.Octahedron.core_avoids
  change Disjoint (hingeEdges ι) (embeddedEdges ι
    (TypedTriangle.triEdges {0, 1, 2} ∪ TypedTriangle.triEdges {0, 1, 3})) at h
  rw [show embeddedEdges ι
      (TypedTriangle.triEdges {0, 1, 2} ∪ TypedTriangle.triEdges {0, 1, 3}) =
      embeddedEdges ι (TypedTriangle.triEdges {0, 1, 2}) ∪
        embeddedEdges ι (TypedTriangle.triEdges {0, 1, 3}) by
          exact image_union _ _] at h
  simpa only [embedded_triEdges_triple] using h

theorem hinge_isHinge [Fintype V] {I : Type*}
    (H : TypedTriangle.Host V I) (F : Set (Multiset I)) (ι : Fin 6 ↪ V)
    (hleft : ∀ T ∈ hingeMode ι 2 3, TypedTriangle.IsAllowed H F T)
    (hright : ∀ T ∈ hingeMode ι 3 2, TypedTriangle.IsAllowed H F T) :
    TypedTriangle.IsHinge H F (ι 0) (ι 1) (ι 2) (ι 3) (hingeEdges ι) := by
  have hL := hinge_mode_decomposition H F ι 2 3 (Or.inl ⟨rfl, rfl⟩) hleft
  have hR := hinge_mode_decomposition H F ι 3 2 (Or.inr ⟨rfl, rfl⟩) hright
  refine ⟨?_, ?_, ⟨hingeMode ι 2 3, ?_⟩, ⟨hingeMode ι 3 2, ?_⟩⟩
  rotate_left
  · simpa using hinge_avoids ι
  · simpa using hL
  · simpa using hR
  intro e he
  obtain ⟨T, hT, heT⟩ := hL.exists_mem (Finset.mem_union_left _ he)
  exact TypedTriangle.triEdges_subset_edges (hleft T hT) heT

theorem support_embedding {W : Type*} [Fintype W] [Fintype V]
    (ι : W ↪ V) (J : Finset (Sym2 W)) :
    TypedTriangle.support (embeddedEdges ι J) = (TypedTriangle.support J).map ι := by
  classical
  ext v
  simp only [TypedTriangle.support, mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨e, he, hve⟩
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    obtain ⟨x, hxf, hix⟩ := Sym2.mem_map.mp hve
    exact ⟨x, ⟨f, hf, hxf⟩, hix⟩
  · rintro ⟨x, ⟨e, he, hxe⟩, rfl⟩
    exact ⟨Sym2.map ι e, mem_image.mpr ⟨e, he, rfl⟩,
      Sym2.mem_map.mpr ⟨x, hxe, rfl⟩⟩

theorem hinge_support_card [Fintype V] (ι : Fin 6 ↪ V) :
    (TypedTriangle.support (hingeEdges ι)).card = 6 := by
  rw [hingeEdges, support_embedding, TypedTriangle.Applications.Octahedron.core_support]
  simp

theorem hinge_edges_card (ι : Fin 6 ↪ V) : (hingeEdges ι).card = 7 := by
  rw [hingeEdges, embeddedEdges, card_image_of_injective _ (Sym2.map.injective ι.injective)]
  norm_num [TypedTriangle.Applications.Octahedron.core, Sym2.eq_iff]

theorem mem_hinge_root_zero (ι : Fin 6 ↪ V) (z : V) :
    s(ι 0, z) ∈ hingeEdges ι ↔ z = ι 5 := by
  have hne : ∀ i : Fin 6, i ≠ 0 → ι 0 ≠ ι i := fun _ hi => ι.injective.ne (Ne.symm hi)
  rw [hingeEdges_explicit]
  simp [hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
    hne 4 (by decide), hne 5 (by decide)]

theorem mem_hinge_root_one (ι : Fin 6 ↪ V) (z : V) :
    s(ι 1, z) ∈ hingeEdges ι ↔ z = ι 4 := by
  have hne : ∀ i : Fin 6, i ≠ 1 → ι 1 ≠ ι i := fun _ hi => ι.injective.ne (Ne.symm hi)
  rw [hingeEdges_explicit]
  simp [hne 0 (by decide), hne 2 (by decide), hne 3 (by decide),
    hne 4 (by decide), hne 5 (by decide)]

/-- Distinct choices of the ordered fresh pair give distinct physical edge sets. -/
theorem hinge_fresh_recover (ι κ : Fin 6 ↪ V)
    (h₀ : ι 0 = κ 0) (h₁ : ι 1 = κ 1) (hJ : hingeEdges ι = hingeEdges κ) :
    ι 4 = κ 4 ∧ ι 5 = κ 5 := by
  constructor
  · have h : s(ι 1, ι 4) ∈ hingeEdges ι := (mem_hinge_root_one ι _).mpr rfl
    rw [hJ, h₁] at h
    exact (mem_hinge_root_one κ _).mp h
  · have h : s(ι 0, ι 5) ∈ hingeEdges ι := (mem_hinge_root_zero ι _).mpr rfl
    rw [hJ, h₀] at h
    exact (mem_hinge_root_zero κ _).mp h

/-! ## A rational unit-edge repair inside a complete five-vertex complex -/

/-- Clearing denominators in the `K₅` repair produces six times a unit edge.
This is an integer identity; a single edge is not asserted to lie in the
integer triangle lattice. -/
theorem k5_integer_identity (ι : Fin 5 ↪ V) :
    (2 : ℤ) •
        (triangleVector (ι 0) (ι 1) (ι 2) +
          triangleVector (ι 0) (ι 1) (ι 3) +
          triangleVector (ι 0) (ι 1) (ι 4) +
          triangleVector (ι 2) (ι 3) (ι 4)) -
      (triangleVector (ι 0) (ι 2) (ι 3) +
        triangleVector (ι 0) (ι 2) (ι 4) +
        triangleVector (ι 0) (ι 3) (ι 4) +
        triangleVector (ι 1) (ι 2) (ι 3) +
        triangleVector (ι 1) (ι 2) (ι 4) +
        triangleVector (ι 1) (ι 3) (ι 4)) =
      (6 : ℤ) • edgeVector (ι 0) (ι 1) := by
  have hne : ∀ i j : Fin 5, i ≠ j → ι i ≠ ι j := fun _ _ h => ι.injective.ne h
  rw [triangleVector_eq (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide)),
    triangleVector_eq (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide)),
    triangleVector_eq (hne 0 1 (by decide)) (hne 0 4 (by decide)) (hne 1 4 (by decide)),
    triangleVector_eq (hne 2 3 (by decide)) (hne 2 4 (by decide)) (hne 3 4 (by decide)),
    triangleVector_eq (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 2 3 (by decide)),
    triangleVector_eq (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 2 4 (by decide)),
    triangleVector_eq (hne 0 3 (by decide)) (hne 0 4 (by decide)) (hne 3 4 (by decide)),
    triangleVector_eq (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide)),
    triangleVector_eq (hne 1 2 (by decide)) (hne 1 4 (by decide)) (hne 2 4 (by decide)),
    triangleVector_eq (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 3 4 (by decide))]
  abel

def realTriangleVector (a b c : V) : Sym2 V → ℝ := fun e => (triangleVector a b c e : ℝ)

def realEdgeVector (a b : V) : Sym2 V → ℝ := fun e => (edgeVector a b e : ℝ)

/-- The positive coefficients are `1/3`, the negative coefficients are `-1/6`. -/
theorem k5_unit_edge_repair (ι : Fin 5 ↪ V) :
    (1 / 3 : ℝ) •
        (realTriangleVector (ι 0) (ι 1) (ι 2) +
          realTriangleVector (ι 0) (ι 1) (ι 3) +
          realTriangleVector (ι 0) (ι 1) (ι 4) +
          realTriangleVector (ι 2) (ι 3) (ι 4)) -
      (1 / 6 : ℝ) •
        (realTriangleVector (ι 0) (ι 2) (ι 3) +
          realTriangleVector (ι 0) (ι 2) (ι 4) +
          realTriangleVector (ι 0) (ι 3) (ι 4) +
          realTriangleVector (ι 1) (ι 2) (ι 3) +
          realTriangleVector (ι 1) (ι 2) (ι 4) +
          realTriangleVector (ι 1) (ι 3) (ι 4)) =
      realEdgeVector (ι 0) (ι 1) := by
  funext e
  have h := congrFun (k5_integer_identity ι) e
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at hreal
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    realTriangleVector, realEdgeVector]
  linarith

end DLP.Trades
