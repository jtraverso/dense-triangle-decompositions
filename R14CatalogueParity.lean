module

public import R14HardPhysicalSwitch
public import R14ModFourIndex
public import RequestProject.TypedTriangle.SparseEdgeDefs

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round11 Round15

noncomputable section
open Classical

variable {V : Type} [Fintype V]

def hardMark (C : Complex V) (T : Finset V) : ZMod 2 := if T ∈ hardLayer C 4 then 1 else 0

/-- A fixed ordinary switch can prescribe either hard parity while
retaining exactly the private graph of the switch. -/
theorem select_switch_parity {V A : Type*} {H : Host V A} {types : Set (Multiset A)}
    {J W : Finset (Sym2 V)} {Q S₀ S₁ : Finset (Finset V)}
    (hQ : IsDecomposition H types J Q) (h₀ : IsDecomposition H types W S₀)
    (h₁ : IsDecomposition H types W S₁) (hsep : Disjoint J W)
    (mark : Finset V → ZMod 2) (hbit : decompositionParity mark S₀ - decompositionParity mark S₁ = 1)
    (b : ZMod 2) : ∃ S ⊆ Q ∪ S₀ ∪ S₁,
      IsDecomposition H types (J ∪ W) S ∧ decompositionParity mark S = b := by
  have hun (D : Finset (Finset V)) (hD : IsDecomposition H types W D) :
      decompositionParity mark (Q ∪ D) = decompositionParity mark Q + decompositionParity mark D := by
    unfold decompositionParity
    apply sum_union
    apply Finset.disjoint_left.mpr
    intro T hT hT'
    have hc := card_triEdges_three (hQ.1 T hT).1
    obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (triEdges T).card)
    exact Finset.disjoint_left.mp hsep (hQ.subset hT he) (hD.subset hT' he)
  have hp : decompositionParity mark Q + decompositionParity mark S₀ = b ∨
      decompositionParity mark Q + decompositionParity mark S₁ = b := by
    exact (by decide : ∀ a x y b : ZMod 2, x-y = 1 → a+x=b ∨ a+y=b) _ _ _ _ hbit
  rcases hp with hp | hp
  · exact ⟨Q ∪ S₀,subset_union_left,hQ.union h₀ hsep,(hun S₀ h₀).trans hp⟩
  · exact ⟨Q ∪ S₁,union_subset (subset_union_left.trans subset_union_left) subset_union_right,
      hQ.union h₁ hsep,(hun S₁ h₁).trans hp⟩

/-- In the index-two case the character fixes the hard parity of
every ordinary decomposition over a compatible residual, even if
the ordinary basal graph itself has nonzero class. -/
theorem compatible_residual_hard_parity (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order) (hnt : Nontrivial (LatticeQuotient C))
    {J L : Finset (Sym2 V)} {Q₀ Q : Finset (Finset V)} (hJL : Disjoint J L)
    (hL : IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) L)
    (hQ₀ : IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) J Q₀)
    (hQ : IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) (J ∪ L) Q) :
    decompositionParity (hardMark C) Q = decompositionParity (hardMark C) Q₀ := by
  obtain ⟨p,hkernel,hface⟩ := lattice_index_modFour_character C hd h₁ h₂ hreg hn hnt
  let eval : (Sym2 V → ℤ) →+ ZMod 4 :=
    { toFun := fun f => p (fun e => f e.val)
      map_zero' := p.map_zero
      map_add' := fun f g => p.map_add (fun e => f e.val) (fun e => g e.val) }
  have hL' : eval (ind L) = 0 :=
    ((hkernel _ (ordinary_span_arithmetic C (permitted_lattice_le_ordinary C hL))).1).mpr hL
  have hmode {E : Finset (Sym2 V)} {D : Finset (Finset V)}
      (hD : IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) E D) :
      eval (ind E) = parityToModFour (decompositionParity (hardMark C) D) := by
    have hsum : ind (D.biUnion triEdges) = ∑ T ∈ D, ind (triEdges T) :=
      SparseEdge.ind_biUnion hD.2.1
    rw [← hD.2.2,hsum,map_sum,decompositionParity,map_sum]
    apply sum_congr rfl
    intro T hT
    have hc : T ∈ C.graph.cliqueFinset 3 := (TypedEncoding.isAllowed_iff (ordinaryComplex C) T).mp (hD.1 T hT)
    have hh := hface ⟨T,hc⟩
    change eval (ind (triEdges T)) = _ at hh
    have heq : T ∈ hardLayer C 4 ↔ T ∉ absorbableLayer C 4 := by simp [hardLayer,hc]
    rw [hh]
    by_cases hs : T ∈ absorbableLayer C 4
    · simp [hardMark,heq,hs]
    · simp [hardMark,heq,hs]
      decide
  have heq : eval (ind (J ∪ L)) = eval (ind J) := by rw [ind_union_of_disjoint hJL,map_add,hL',add_zero]
  have hinj : Function.Injective parityToModFour := by decide
  exact hinj ((hmode hQ).symm.trans (heq.trans (hmode hQ₀)))

end
end DLP.Round14

#print axioms DLP.Round14.select_switch_parity
#print axioms DLP.Round14.compatible_residual_hard_parity
