module

public import R14LatticeIndex
public import R15HostModFourCharacter
public import R15HostShortRelation

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round15

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

private def arithmeticAmbientExtension (G : SimpleGraph V) :
    arithmeticEdgeLattice G →ₗ[ℤ] (Sym2 V → ℤ) where
  toFun x := edgeExtension G x.val
  map_add' x y := by
    funext e
    by_cases he : e ∈ G.edgeFinset <;> simp [edgeExtension,he]
  map_smul' a x := by
    funext e
    by_cases he : e ∈ G.edgeFinset <;> simp [edgeExtension,he]

private def extendArithmeticToOrdinary (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order) (e₀ : ↥C.graph.edgeFinset) :
    arithmeticEdgeLattice C.graph →ₗ[ℤ] Trades.faceLattice (C.graph.cliqueFinset 3) :=
  (arithmeticAmbientExtension C.graph).codRestrict _
    (fun x => ordinary_arithmetic_mem C hdegree hspace e₀ _ x.property)

private theorem edgeExtension_restriction (G : SimpleGraph V) {f : Sym2 V → ℤ}
    (hf : OrdinaryArithmetic G f) :
    edgeExtension G (fun e : ↥G.edgeFinset => f e.val) = f := by
  funext e
  by_cases he : e ∈ G.edgeFinset
  · simp [edgeExtension,he]
  · rw [edgeExtension,dite_eq_right he,hf.1 e (fun h => he (mem_edgeFinset.mpr h))]

theorem ordinary_span_arithmetic (C : Complex V) {f : Sym2 V → ℤ}
    (hf : f ∈ Trades.faceLattice (C.graph.cliqueFinset 3)) : OrdinaryArithmetic C.graph f := by
  have hle : Trades.faceLattice (C.graph.cliqueFinset 3) ≤
      LinearMap.range (arithmeticAmbientExtension C.graph) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,hT,rfl⟩
    have h := clique_vector_arithmetic (mem_cliqueFinset_iff.mp hT)
    have he := edgeExtension_restriction C.graph h
    exact ⟨⟨fun e => ind (triEdges T) e.val,by
      change OrdinaryArithmetic C.graph (edgeExtension C.graph _)
      rwa [he]⟩,he⟩
  obtain ⟨x,rfl⟩ := hle hf
  exact x.property

theorem density_ordinary_inputs (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order) :
    1 < (1-4*d₁)*C.order ∧ Nonempty ↥C.graph.edgeFinset := by
  have hδ : (89/637 : ℝ) ≤ 1-4*d₁ := by linarith
  have hn₀ : 0 < C.order := by linarith
  have hspace : 1 < (1-4*d₁)*C.order := by
    have h := mul_le_mul_of_nonneg_right hδ hn₀.le
    linarith
  have hv : Nonempty V := Fintype.card_pos_iff.mp (by
    unfold Complex.order at hn₀
    exact_mod_cast hn₀)
  let u : V := Classical.choice hv
  have hdeg : 0 < C.degree u := by
    have h : 0 < 1-d₁ := by linarith
    exact (mul_pos h hn₀).trans_le (hd.degree u)
  have hnbr : (C.nbrs u).Nonempty := card_pos.mp (by
    unfold Complex.degree at hdeg
    exact_mod_cast hdeg)
  obtain ⟨v,hv⟩ := hnbr
  exact ⟨hspace,⟨⟨s(u,v),mem_edgeFinset.mpr (C.graph.mem_edgeSet.mpr (C.mem_nbrs.mp hv))⟩⟩⟩

theorem ordinary_span_iff_arithmetic (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order) (f : Sym2 V → ℤ) :
    f ∈ Trades.faceLattice (C.graph.cliqueFinset 3) ↔ OrdinaryArithmetic C.graph f := by
  obtain ⟨hspace,⟨e₀⟩⟩ := density_ordinary_inputs C hd h₂ hreg hn
  exact ⟨ordinary_span_arithmetic C,ordinary_arithmetic_mem C hd.degree hspace e₀ f⟩

/-- In the nontrivial case the quotient is detected by a mod-four
character on the ambient edge coordinates. The detected values on
ordinary arithmetical vectors are exactly the two even residues. -/
theorem lattice_index_modFour_character (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order)
    (hnt : Nontrivial (LatticeQuotient C)) :
    ∃ p : (↥C.graph.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4,
      (∀ f : Sym2 V → ℤ, OrdinaryArithmetic C.graph f →
        let b := p (fun e => f e.val)
        (b = 0 ↔ f ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C)) ∧
        (b = 0 ∨ b = 2)) ∧
      ∀ T : ↥(C.graph.cliqueFinset 3), p (fun e => ind (triEdges T.val) e.val) =
        if T.val ∈ absorbableLayer C 4 then 0 else 2 := by
  obtain ⟨g,hg,hclass⟩ := ordinary_triangle_classification C hd h₁ h₂ hreg hn
  have hall (q : LatticeQuotient C) : q = 0 ∨ q = g := by
    refine quotient_class_zero_or_generator C hg (fun T => ?_) q
    rw [hclass T]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hg₀ : g ≠ 0 := by
    let := hnt
    rintro rfl
    obtain ⟨q,hq⟩ := exists_ne (0 : LatticeQuotient C)
    exact (hall q).elim hq hq
  let bit : LatticeQuotient C →+ ZMod 2 :=
    { toFun := fun q => if q = 0 then 0 else 1
      map_zero' := ite_eq_left rfl
      map_add' := by
        intro x y
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl <;> simp [hg,hg₀]
        decide }
  obtain ⟨hspace,⟨e₀⟩⟩ := density_ordinary_inputs C hd h₂ hreg hn
  let B := Trades.faceLattice (C.graph.cliqueFinset 3)
  let L := lattice (TypedEncoding.host C) (TypedEncoding.types C)
  let N := L.comap B.subtype
  let lift := extendArithmeticToOrdinary C hd.degree hspace e₀
  let χ := bit.toIntLinearMap.comp (N.mkQ.comp lift)
  obtain ⟨p,hp⟩ := host_arithmetic_modFour_character C.graph χ
  have hkernel (f : Sym2 V → ℤ) (hf : OrdinaryArithmetic C.graph f) :
      (p (fun e => f e.val) = 0 ↔ f ∈ L) ∧
        (p (fun e => f e.val) = 0 ∨ p (fun e => f e.val) = 2) := by
    let x : arithmeticEdgeLattice C.graph :=
      ⟨fun e => f e.val, by
        change OrdinaryArithmetic C.graph (edgeExtension C.graph (fun e => f e.val))
        rwa [edgeExtension_restriction C.graph hf]⟩
    change (p x.val = 0 ↔ f ∈ L) ∧ (p x.val = 0 ∨ p x.val = 2)
    have hx : (lift x).val = f := edgeExtension_restriction C.graph hf
    have hq : N.mkQ (lift x) = 0 ↔ f ∈ L := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      change (lift x).val ∈ L ↔ f ∈ L
      rw [hx]
    rw [hp x]
    change (parityToModFour (bit (N.mkQ (lift x))) = 0 ↔ f ∈ L) ∧
      (parityToModFour (bit (N.mkQ (lift x))) = 0 ∨ parityToModFour (bit (N.mkQ (lift x))) = 2)
    by_cases hh : N.mkQ (lift x) = 0
    · rw [hh,bit.map_zero,parityToModFour.map_zero]
      exact ⟨⟨fun _ => hq.mp hh,fun _ => rfl⟩,Or.inl rfl⟩
    · have hb : bit (N.mkQ (lift x)) = 1 := ite_eq_right hh
      have htwo : parityToModFour (1 : ZMod 2) = 2 := by decide
      rw [hb,htwo]
      exact ⟨⟨fun h => (by decide : (2 : ZMod 4) ≠ 0) h |>.elim,
        fun h => (hh (hq.mpr h)).elim⟩,Or.inr rfl⟩
  refine ⟨p,hkernel,fun T => ?_⟩
  obtain ⟨hk,hr⟩ := hkernel _ (clique_vector_arithmetic (mem_cliqueFinset_iff.mp T.property))
  have hzero : ordinaryTriangleClass C T = 0 ↔ ind (triEdges T.val) ∈ L := by
    simp only [ordinaryTriangleClass,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rfl
  rw [hclass T] at hzero
  split_ifs at hzero ⊢ with hT
  · exact hk.mpr (hzero.mp rfl)
  · exact hr.resolve_left (fun h => hg₀ (hzero.mpr (hk.mp h)))

end
end DLP.Round14

#print axioms DLP.Round14.lattice_index_modFour_character
#print axioms DLP.Round14.ordinary_span_iff_arithmetic
