module

public import R14ModFourIndex

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round15

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- Sum the signed multiplicities of the hard layer-four triangles
modulo two. -/
def hardTriangleParity (C : Complex V) : (Finset V → ℤ) →ₗ[ℤ] ZMod 2 where
  toFun z := ∑ T, z T • (if T ∈ hardLayer C 4 then 1 else 0 : ZMod 2)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_sum,RingHom.id_apply]
    exact sum_congr rfl (fun T _ => by
      rw [show a • x T = a*x T from rfl]
      simp only [zsmul_eq_mul,Int.cast_mul,mul_assoc])

theorem hardTriangleParity_unit (C : Complex V) (T : Finset V) :
    hardTriangleParity C (triangleUnit T) = (if T ∈ hardLayer C 4 then 1 else 0) := by
  change (∑ U, triangleUnit T U • _) = _
  rw [sum_eq_single T]
  · simp [triangleUnit]
  · intro U _ hU
    simp [triangleUnit,hU]
  · simp

/-- If the quotient is trivial while hard roots occur, the hard marks
cannot come from an additive character. The bounded relation supplies
the input to the physical switch construction. -/
theorem hard_odd_switch_relation (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 54*10^9 ≤ C.order) (htop : Subsingleton (LatticeQuotient C))
    (hhard : (hardLayer C 4).Nonempty) :
    ∃ r ∈ ordinaryCoefficientSubmodule C.graph,
      signedTriangleIncidence r = 0 ∧ hardTriangleParity C r = 1 ∧ coefficientL1 r ≤ 1822 := by
  obtain ⟨hspace,⟨e₀⟩⟩ := density_ordinary_inputs C hd h₂ hreg hn
  rcases host_short_odd_relation_or_character C hd.degree hspace e₀ (hardTriangleParity C) with
    ⟨χ,hadd,hchar⟩ | hrel
  · exfalso
    let B := Trades.faceLattice (C.graph.cliqueFinset 3)
    let L := lattice (TypedEncoding.host C) (TypedEncoding.types C)
    let N := L.comap B.subtype
    let χB : B →+ ZMod 2 :=
      { toFun := fun x => χ x.val
        map_zero' := by
          have h0 : OrdinaryArithmetic C.graph (0 : Sym2 V → ℤ) :=
            ordinary_span_arithmetic C (Submodule.zero_mem B)
          have h := hadd 0 0 h0 h0
          rw [zero_add] at h
          exact (add_left_cancel (show χ 0 + 0 = χ 0 + χ 0 by simpa using h)).symm
        map_add' := fun x y =>
          hadd _ _ (ordinary_span_arithmetic C x.property) (ordinary_span_arithmetic C y.property) }
    have hL : L ≤ (LinearMap.ker χB.toIntLinearMap).map B.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨T,hT,rfl⟩
      have hface := (TypedEncoding.isAllowed_iff C T).mp hT
      have hcl := C.face_valid T hface
      have hsoft : T ∈ absorbableLayer C 4 :=
        absorbableLayer_step C 3 (absorbableLayer_step C 2
          (absorbableLayer_step C 1 (absorbableLayer_step C 0 hface)))
      have hnot : T ∉ hardLayer C 4 := fun h => (mem_sdiff.mp h).2 hsoft
      refine ⟨⟨ind (triEdges T),Submodule.subset_span ⟨T,mem_cliqueFinset_iff.mpr hcl,rfl⟩⟩,?_,rfl⟩
      change χ (ind (triEdges T)) = 0
      rw [hchar T hcl,hardTriangleParity_unit,ite_eq_right hnot]
    obtain ⟨T,hT⟩ := hhard
    have hc := mem_cliqueFinset_iff.mp (mem_sdiff.mp hT).1
    let b : B := ⟨ind (triEdges T),Submodule.subset_span ⟨T,(mem_sdiff.mp hT).1,rfl⟩⟩
    have hb : N.mkQ b = 0 := htop.elim _ _
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hb
    have hbL : ind (triEdges T) ∈ L := hb
    obtain ⟨u,hu,he⟩ := hL hbL
    change χ u.val = 0 at hu
    change u.val = ind (triEdges T) at he
    rw [he,hchar T hc,hardTriangleParity_unit,ite_eq_left hT] at hu
    exact one_ne_zero hu
  · exact hrel

end
end DLP.Round14

#print axioms DLP.Round14.hardTriangleParity_unit
#print axioms DLP.Round14.hard_odd_switch_relation
