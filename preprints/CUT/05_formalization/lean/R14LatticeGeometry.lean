module

public import R14D2Absorber
public import R14SingleAbsorber
public import R15OrdinaryGeneration

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem root_physical_of_absorber {I : Type*} {H : Host V I}
    {F : Set (Multiset I)} {J P : Finset (Sym2 V)} (h : IsAbsorber H F J P) :
    IsPhysical H F P := by
  obtain ⟨hJP,⟨_,hoff⟩,⟨_,hon⟩⟩ := h
  have hsub : J ⊆ J ∪ P := subset_union_left
  have hh := isPhysical_sdiff_of_decomposition (isPhysical_of_isDecomposition hon) hoff hsub
  rwa [union_sdiff_cancel_left hJP] at hh

/-- The two modes of a layer-four single absorber give a certificate
that its root column lies in the permitted lattice. -/
theorem layer_four_mem_permitted_lattice (C : Complex V) (hn : 54*10^9 ≤ C.order)
    {T : Finset V} (hT : T ∈ absorbableLayer C 4) :
    IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) (triEdges T) := by
  have hd (v : V) : ((⊥ : SimpleGraph V).neighborFinset v).card ≤ 0 := by simp
  have hs : (((∅ : Finset V).card+0+9*4 : ℕ) : ℝ) ≤ C.order/10^9 := by
    simp only [card_empty,zero_add]
    norm_num
    linarith
  obtain ⟨_,_,_,hA,_⟩ := layer_single_absorber C (by linarith) 4 T hT ⊥ ∅ 0 hd hs
  exact root_physical_of_absorber hA

/-- Any two D₂ triangles have the same class modulo the permitted
lattice, and twice either column lies in that lattice. The fresh
common terminal handles overlapping roots and even repeated roots. -/
theorem hard_two_common_lattice_class (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order)
    (h₄ : (hardLayer C 4).Nonempty) {T U : Finset V}
    (hT : T ∈ hardLayer C 2) (hU : U ∈ hardLayer C 2) :
    let L := lattice (TypedEncoding.host C) (TypedEncoding.types C)
    ind (triEdges T)-ind (triEdges U) ∈ L ∧
      ind (triEdges T)+ind (triEdges T) ∈ L := by
  intro L
  let D : SimpleGraph V := ⊥
  have hd₀ (v : V) : (D.neighborFinset v).card ≤ 0 := by simp [D]
  have hTc := (mem_cliqueFinset_iff.mp (mem_sdiff.mp hT).1).card_eq
  have hUc := (mem_cliqueFinset_iff.mp (mem_sdiff.mp hU).1).card_eq
  have hcard : (T ∪ U).card ≤ 6 := (card_union_le _ _).trans (by rw [hTc,hUc])
  have hs : (((T ∪ U).card+0 : ℕ) : ℝ) ≤ C.order/10^9 := calc
    _ ≤ (6 : ℝ) := by exact_mod_cast (show (T ∪ U).card+0 ≤ 6 by omega)
    _ ≤ _ := by linarith
  obtain ⟨W,hW,hsep,_⟩ :=
    fresh_hard_layer_two C hd h₂ hreg (by linarith) h₄ (T ∪ U) D hd₀ hs
  have hTW : Disjoint (triEdges T) (triEdges W) :=
    triEdges_disjoint_of_overlap _ _ (fun _ vx _ _ vw _ =>
      (Finset.disjoint_left.mp hsep vw (mem_union_left _ vx)).elim)
  have hUW : Disjoint (triEdges U) (triEdges W) :=
    triEdges_disjoint_of_overlap _ _ (fun _ vx _ _ vw _ =>
      (Finset.disjoint_left.mp hsep vw (mem_union_right _ vx)).elim)
  have hbudget : (((∅ : Finset V).card+0+54 : ℕ) : ℝ) ≤ C.order/10^9 := by
    simp only [card_empty,zero_add,Nat.cast_ofNat]
    linarith
  have hpair {P Q : Finset V} (hP : P ∈ hardLayer C 2) (hQ : Q ∈ hardLayer C 2)
      (hPQ : Disjoint (triEdges P) (triEdges Q)) :
      ind (triEdges P)+ind (triEdges Q) ∈ L := by
    obtain ⟨_,_,_,hA,_⟩ :=
      d2_pair_absorber C hd h₁ h₂ hreg (by linarith) D ∅ hd₀ hbudget hP hQ hPQ
    simpa only [IsPhysical,ind_union_of_disjoint hPQ] using root_physical_of_absorber hA
  have hTW' := hpair hT hW hTW
  have hUW' := hpair hU hW hUW
  have hdiff : ind (triEdges T)-ind (triEdges U) ∈ L := by
    convert L.sub_mem hTW' hUW' using 1
    abel
  refine ⟨hdiff,?_⟩
  have hdiff' : ind (triEdges T)-ind (triEdges W) ∈ L := by
    have hcard' : (T ∪ W).card ≤ 6 :=
      (card_union_le _ _).trans
        (by rw [hTc,(mem_cliqueFinset_iff.mp (mem_sdiff.mp hW).1).card_eq])
    have hs' : (((T ∪ W).card+0 : ℕ) : ℝ) ≤ C.order/10^9 := calc
      _ ≤ (6 : ℝ) := by exact_mod_cast (show (T ∪ W).card+0 ≤ 6 by omega)
      _ ≤ _ := by linarith
    obtain ⟨Z,hZ,hsep',_⟩ :=
      fresh_hard_layer_two C hd h₂ hreg (by linarith) h₄ (T ∪ W) D hd₀ hs'
    have hTZ : Disjoint (triEdges T) (triEdges Z) :=
      triEdges_disjoint_of_overlap _ _ (fun _ vx _ _ vz _ =>
        (Finset.disjoint_left.mp hsep' vz (mem_union_left _ vx)).elim)
    have hWZ : Disjoint (triEdges W) (triEdges Z) :=
      triEdges_disjoint_of_overlap _ _ (fun _ vx _ _ vz _ =>
        (Finset.disjoint_left.mp hsep' vz (mem_union_right _ vx)).elim)
    convert L.sub_mem (hpair hT hZ hTZ) (hpair hW hZ hWZ) using 1
    abel
  convert L.add_mem hTW' hdiff' using 1
  abel

/-- Twice every vector of the ordinary arithmetical lattice belongs
to the permitted lattice on a sufficiently large host. -/
theorem twice_ordinary_arithmetic_mem_permitted (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 54*10^9 ≤ C.order)
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    (e₀ : ↥C.graph.edgeFinset) {f : Sym2 V → ℤ}
    (hf : Round15.OrdinaryArithmetic C.graph f) :
    f+f ∈ lattice (TypedEncoding.host C) (TypedEncoding.types C) := by
  let L := lattice (TypedEncoding.host C) (TypedEncoding.types C)
  have htriangle (T : Finset V) (hT : T ∈ C.graph.cliqueFinset 3) :
      ind (triEdges T)+ind (triEdges T) ∈ L := by
    by_cases he : T ∈ absorbableLayer C 4
    · have h := layer_four_mem_permitted_lattice C hn he
      exact L.add_mem h h
    · have hd₄ : T ∈ hardLayer C 4 := mem_sdiff.mpr ⟨hT,he⟩
      have hd₂ : T ∈ hardLayer C 2 :=
        mem_sdiff.mpr ⟨hT,fun h => he (absorbableLayer_step C 3 (absorbableLayer_step C 2 h))⟩
      exact (hard_two_common_lattice_class C hd h₁ h₂ hreg hn ⟨T,hd₄⟩ hd₂ hd₂).2
  have hf' := Round15.ordinary_arithmetic_mem C hdegree hspace e₀ f hf
  clear hf
  unfold Trades.faceLattice at hf'
  change f+f ∈ L
  induction hf' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T,hT,rfl⟩ := hx
    exact htriangle T hT
  | zero => simp
  | add x y _ _ hx hy =>
    convert L.add_mem hx hy using 1
    abel
  | smul a x _ hx =>
    rw [← smul_add]
    exact L.smul_mem a hx

end
end DLP.Round14

#print axioms DLP.Round14.layer_four_mem_permitted_lattice
#print axioms DLP.Round14.hard_two_common_lattice_class
#print axioms DLP.Round14.twice_ordinary_arithmetic_mem_permitted
