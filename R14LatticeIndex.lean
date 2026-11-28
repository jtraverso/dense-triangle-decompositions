module

public import R14LatticeGeometry
public import R15AlgebraCandidate
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- The quotient of the ordinary triangle span by the permitted lattice. -/
abbrev LatticeQuotient (C : Complex V) :=
  let B := Trades.faceLattice (C.graph.cliqueFinset 3)
  B ⧸ (lattice (TypedEncoding.host C) (TypedEncoding.types C)).comap B.subtype

theorem permitted_lattice_le_ordinary (C : Complex V) :
    lattice (TypedEncoding.host C) (TypedEncoding.types C) ≤
      Trades.faceLattice (C.graph.cliqueFinset 3) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  exact Submodule.subset_span
    ⟨T,mem_cliqueFinset_iff.mpr (C.face_valid T ((TypedEncoding.isAllowed_iff C T).mp hT)),rfl⟩

/-- The class of a triangle of the ordinary skeleton. -/
def ordinaryTriangleClass (C : Complex V) (T : ↥(C.graph.cliqueFinset 3)) :
    LatticeQuotient C :=
  let B := Trades.faceLattice (C.graph.cliqueFinset 3)
  let N := (lattice (TypedEncoding.host C) (TypedEncoding.types C)).comap B.subtype
  N.mkQ ⟨ind (triEdges T.val),Submodule.subset_span ⟨T.val,T.property,rfl⟩⟩

theorem ordinaryTriangleClass_closure (C : Complex V) :
    AddSubgroup.closure (Set.range (ordinaryTriangleClass C)) = ⊤ := by
  let B := Trades.faceLattice (C.graph.cliqueFinset 3)
  let N := (lattice (TypedEncoding.host C) (TypedEncoding.types C)).comap B.subtype
  let K := (AddSubgroup.closure (Set.range (ordinaryTriangleClass C))).toIntSubmodule
  have hB : B ≤ (K.comap N.mkQ).map B.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,hT,rfl⟩
    refine ⟨⟨ind (triEdges T),Submodule.subset_span ⟨T,hT,rfl⟩⟩,?_,rfl⟩
    exact AddSubgroup.subset_closure ⟨⟨T,hT⟩,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨b,rfl⟩ := N.mkQ_surjective x
  obtain ⟨a,ha,heq⟩ := hB b.property
  have hab : a = b := Subtype.ext heq
  exact hab ▸ ha

private theorem ordinaryTriangleClass_zero (C : Complex V)
    {T : ↥(C.graph.cliqueFinset 3)}
    (h : IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) (triEdges T.val)) :
    ordinaryTriangleClass C T = 0 := by
  simp only [ordinaryTriangleClass,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact h

private theorem ordinaryTriangleClass_eq (C : Complex V)
    {T U : ↥(C.graph.cliqueFinset 3)}
    (h : ind (triEdges T.val)-ind (triEdges U.val) ∈
      lattice (TypedEncoding.host C) (TypedEncoding.types C)) :
    ordinaryTriangleClass C T = ordinaryTriangleClass C U := by
  apply sub_eq_zero.mp
  unfold ordinaryTriangleClass
  dsimp only
  rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact h

/-- The geometric classification on the actual quotient. A single
class of order dividing two represents every hard layer-four root. -/
theorem ordinary_triangle_classification (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order) :
    ∃ g : LatticeQuotient C, g+g = 0 ∧
      ∀ T : ↥(C.graph.cliqueFinset 3),
        ordinaryTriangleClass C T = if T.val ∈ absorbableLayer C 4 then 0 else g := by
  have hsoft {T : ↥(C.graph.cliqueFinset 3)} (hT : T.val ∈ absorbableLayer C 4) :
      ordinaryTriangleClass C T = 0 :=
    ordinaryTriangleClass_zero C (layer_four_mem_permitted_lattice C hn hT)
  by_cases hex : (hardLayer C 4).Nonempty
  · obtain ⟨R,hR⟩ := hex
    have hR' : (hardLayer C 4).Nonempty := ⟨R,hR⟩
    let U : ↥(C.graph.cliqueFinset 3) := ⟨R,(mem_sdiff.mp hR).1⟩
    have hd₂ (T : ↥(C.graph.cliqueFinset 3)) (hT : T.val ∉ absorbableLayer C 4) :
        T.val ∈ hardLayer C 2 :=
      mem_sdiff.mpr ⟨T.property,fun h => hT (absorbableLayer_step C 3 (absorbableLayer_step C 2 h))⟩
    have hU := hd₂ U (mem_sdiff.mp hR).2
    refine ⟨ordinaryTriangleClass C U,?_,?_⟩
    · have hh := (hard_two_common_lattice_class C hd h₁ h₂ hreg hn hR' hU hU).2
      unfold ordinaryTriangleClass
      dsimp only
      rw [← map_add,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact hh
    · intro T
      by_cases hT : T.val ∈ absorbableLayer C 4
      · rw [ite_eq_left hT]
        exact hsoft hT
      · rw [ite_eq_right hT]
        exact ordinaryTriangleClass_eq C
          (hard_two_common_lattice_class C hd h₁ h₂ hreg hn hR' (hd₂ T hT) hU).1
  · refine ⟨0,by simp,fun T => ?_⟩
    have hT : T.val ∈ absorbableLayer C 4 := by
      by_contra hh
      exact hex ⟨T.val,mem_sdiff.mpr ⟨T.property,hh⟩⟩
    rw [ite_eq_left hT]
    exact hsoft hT

/-- R14 §5.1 on the quotient by the original permitted triangle lattice. -/
theorem lattice_index_le_two (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order) :
    Finite (LatticeQuotient C) ∧ Nat.card (LatticeQuotient C) ≤ 2 := by
  obtain ⟨g,hg,hclass⟩ := ordinary_triangle_classification C hd h₁ h₂ hreg hn
  apply Round15.card_le_two_of_generators _ (ordinaryTriangleClass_closure C) g hg
  rintro _ ⟨T,rfl⟩
  rw [hclass T]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The quotient generator also determines every quotient element. -/
theorem quotient_class_zero_or_generator (C : Complex V) {g : LatticeQuotient C}
    (hg : g+g = 0)
    (hT : ∀ T : ↥(C.graph.cliqueFinset 3), ordinaryTriangleClass C T = 0 ∨ ordinaryTriangleClass C T = g)
    (q : LatticeQuotient C) : q = 0 ∨ q = g := by
  have hneg : -g = g := by
    have h := congrArg (fun z : LatticeQuotient C => z-g) hg
    simpa only [add_sub_cancel_right,zero_sub] using h.symm
  let K : AddSubgroup (LatticeQuotient C) :=
    { carrier := {q | q = 0 ∨ q = g}
      zero_mem' := Or.inl rfl
      add_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [hg]
      neg_mem' := by rintro _ (rfl | rfl) <;> simp [hneg] }
  have hle : (⊤ : AddSubgroup (LatticeQuotient C)) ≤ K := by
    rw [← ordinaryTriangleClass_closure C]
    exact (AddSubgroup.closure_le K).mpr (by rintro _ ⟨T,rfl⟩; exact hT T)
  exact hle (show q ∈ (⊤ : AddSubgroup (LatticeQuotient C)) by simp)

end
end DLP.Round14

#print axioms DLP.Round14.permitted_lattice_le_ordinary
#print axioms DLP.Round14.ordinary_triangle_classification
#print axioms DLP.Round14.lattice_index_le_two
#print axioms DLP.Round14.quotient_class_zero_or_generator
