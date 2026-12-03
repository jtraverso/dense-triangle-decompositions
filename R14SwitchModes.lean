module

public import R14SwitchAbsorberFamily
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle

noncomputable section
open Classical

variable {V A I J : Type*} [Fintype V] [Fintype I] [Fintype J]

def decompositionParity (mark : Finset V → ZMod 2) (D : Finset (Finset V)) : ZMod 2 :=
  ∑ T ∈ D, mark T

omit [Fintype V] in
private theorem disjoint_modes_of_disjoint_graphs {H : Host V A} {F : Set (Multiset A)}
    {P Q : Finset (Sym2 V)} {D E : Finset (Finset V)}
    (hD : IsDecomposition H F P D) (hE : IsDecomposition H F Q E) (hPQ : Disjoint P Q) :
    Disjoint D E := by
  apply Finset.disjoint_left.mpr
  intro T hTD hTE
  have hcard := card_triEdges_three (hD.1 T hTD).1
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < (triEdges T).card)
  have hp : e ∈ P := hD.2.2 ▸ mem_biUnion.mpr ⟨T,hTD,he⟩
  have hq : e ∈ Q := hE.2.2 ▸ mem_biUnion.mpr ⟨T,hTE,he⟩
  exact Finset.disjoint_left.mp hPQ hp hq

omit [Fintype V] in
theorem decompositionParity_biUnion {K : Type*} [Fintype K]
    {H : Host V A} {F : Set (Multiset A)} (mark : Finset V → ZMod 2)
    (P : K → Finset (Sym2 V)) (D : K → Finset (Finset V))
    (hD : ∀ i, IsDecomposition H F (P i) (D i))
    (hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    decompositionParity mark (univ.biUnion D) = ∑ i, decompositionParity mark (D i) := by
  unfold decompositionParity
  exact sum_biUnion (fun i _ j _ h => disjoint_modes_of_disjoint_graphs (hD i) (hD j) (hdis i j h))

private theorem switch_side_mode {K : Type*} [Fintype K]
    (H : Host V A) (F : Set (Multiset A)) (mark : Finset V → ZMod 2)
    (P A₀ : K → Finset (Sym2 V)) (D : K → Finset (Finset V))
    (hD : ∀ i, IsDecomposition H F (A₀ i ∪ P i) (D i))
    (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hA : ∀ i j, i ≠ j → Disjoint (A₀ i) (A₀ j))
    (hAP : ∀ i j, Disjoint (A₀ i) (P j)) :
    IsDecomposition H F ((univ.biUnion A₀) ∪ (univ.biUnion P)) (univ.biUnion D) ∧
      decompositionParity mark (univ.biUnion D) = ∑ i, decompositionParity mark (D i) := by
  have hdis (i j : K) (h : i ≠ j) : Disjoint (A₀ i ∪ P i) (A₀ j ∪ P j) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hA i j h,hAP i j⟩,
      disjoint_union_right.mpr ⟨(hAP j i).symm,hP i j h⟩⟩
  have heq : (univ : Finset K).biUnion (fun i => A₀ i ∪ P i) =
      (univ.biUnion A₀) ∪ (univ.biUnion P) := by
    ext e
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    exact exists_or
  refine ⟨?_,decompositionParity_biUnion mark (fun i => A₀ i ∪ P i) D hD hdis⟩
  rw [← heq]
  exact isDecomposition_biUnion univ _ D (fun i _ => hD i) (fun i _ j _ h => hdis i j h)

omit [Fintype V] in
private theorem mode_unions_disjoint {K K' : Type*} [Fintype K] [Fintype K']
    (X : K → Finset (Sym2 V)) (Y : K' → Finset (Sym2 V)) (h : ∀ i j, Disjoint (X i) (Y j)) :
    Disjoint (univ.biUnion X) (univ.biUnion Y) := by
  rw [disjoint_biUnion_left]
  intro i _
  rw [disjoint_biUnion_right]
  exact fun j _ => h i j

set_option maxHeartbeats 1800000 in
/-- The two global modes trade a common set of paths between the
positive and negative absorbers. Each path edge is covered exactly
once, and the parity difference is the sum of the private changes. -/
theorem switch_global_modes (H : Host V A) (F : Set (Multiset A)) (mark : Finset V → ZMod 2)
    (P A₀ : I → Finset (Sym2 V)) (Q B₀ : J → Finset (Sym2 V))
    (DP₀ DP₁ : I → Finset (Finset V)) (DQ₀ DQ₁ : J → Finset (Finset V))
    (hP₀ : ∀ i, IsDecomposition H F (A₀ i) (DP₀ i))
    (hP₁ : ∀ i, IsDecomposition H F (A₀ i ∪ P i) (DP₁ i))
    (hQ₀ : ∀ j, IsDecomposition H F (B₀ j) (DQ₀ j))
    (hQ₁ : ∀ j, IsDecomposition H F (B₀ j ∪ Q j) (DQ₁ j))
    (hP : ∀ i i', i ≠ i' → Disjoint (P i) (P i'))
    (hQ : ∀ j j', j ≠ j' → Disjoint (Q j) (Q j'))
    (hA : ∀ i i', i ≠ i' → Disjoint (A₀ i) (A₀ i'))
    (hB : ∀ j j', j ≠ j' → Disjoint (B₀ j) (B₀ j'))
    (hAB : ∀ i j, Disjoint (A₀ i) (B₀ j))
    (hAP : ∀ i i', Disjoint (A₀ i) (P i'))
    (hBQ : ∀ j j', Disjoint (B₀ j) (Q j'))
    (hcover : univ.biUnion P = univ.biUnion Q) :
    let W := (univ.biUnion A₀) ∪ (univ.biUnion B₀) ∪ (univ.biUnion P)
    let Dplus := (univ.biUnion DP₁) ∪ (univ.biUnion DQ₀)
    let Dminus := (univ.biUnion DP₀) ∪ (univ.biUnion DQ₁)
    IsDecomposition H F W Dplus ∧ IsDecomposition H F W Dminus ∧
      decompositionParity mark Dplus-decompositionParity mark Dminus =
        (∑ i, (decompositionParity mark (DP₁ i)-decompositionParity mark (DP₀ i))) -
        (∑ j, (decompositionParity mark (DQ₁ j)-decompositionParity mark (DQ₀ j))) := by
  intro W Dp Dn
  obtain ⟨hpos,hposBit⟩ := switch_side_mode H F mark P A₀ DP₁ hP₁ hP hA hAP
  obtain ⟨hneg,hnegBit⟩ := switch_side_mode H F mark Q B₀ DQ₁ hQ₁ hQ hB hBQ
  have hbaseP := isDecomposition_biUnion (univ : Finset I) A₀ DP₀ (fun i _ => hP₀ i)
    (fun i _ j _ h => hA i j h)
  have hbaseQ := isDecomposition_biUnion (univ : Finset J) B₀ DQ₀ (fun j _ => hQ₀ j)
    (fun i _ j _ h => hB i j h)
  have hpsep : Disjoint (univ.biUnion A₀ ∪ univ.biUnion P) (univ.biUnion B₀) :=
    disjoint_union_left.mpr ⟨mode_unions_disjoint A₀ B₀ hAB,by
      rw [hcover]; exact (mode_unions_disjoint B₀ Q hBQ).symm⟩
  have hnsep : Disjoint (univ.biUnion A₀) (univ.biUnion B₀ ∪ univ.biUnion Q) :=
    disjoint_union_right.mpr ⟨mode_unions_disjoint A₀ B₀ hAB,by
      rw [← hcover]; exact mode_unions_disjoint A₀ P hAP⟩
  refine ⟨?_,?_,?_⟩
  · change IsDecomposition H F _ ((univ.biUnion DP₁) ∪ (univ.biUnion DQ₀))
    rw [show W = (univ.biUnion A₀ ∪ univ.biUnion P) ∪ univ.biUnion B₀ by
      dsimp only [W]; ac_rfl]
    exact hpos.union hbaseQ hpsep
  · change IsDecomposition H F _ ((univ.biUnion DP₀) ∪ (univ.biUnion DQ₁))
    rw [show W = univ.biUnion A₀ ∪ (univ.biUnion B₀ ∪ univ.biUnion Q) by
      dsimp only [W]; rw [hcover,union_assoc]]
    exact hbaseP.union hneg hnsep
  · have hbP := decompositionParity_biUnion mark A₀ DP₀ hP₀ hA
    have hbQ := decompositionParity_biUnion mark B₀ DQ₀ hQ₀ hB
    have hDp : decompositionParity mark Dp =
        decompositionParity mark (univ.biUnion DP₁)+decompositionParity mark (univ.biUnion DQ₀) :=
      sum_union (disjoint_modes_of_disjoint_graphs hpos hbaseQ hpsep)
    have hDn : decompositionParity mark Dn =
        decompositionParity mark (univ.biUnion DP₀)+decompositionParity mark (univ.biUnion DQ₁) :=
      sum_union (disjoint_modes_of_disjoint_graphs hbaseP hneg hnsep)
    have hi : (∑ i, (decompositionParity mark (DP₁ i)-decompositionParity mark (DP₀ i))) =
        (∑ i, decompositionParity mark (DP₁ i))-(∑ i, decompositionParity mark (DP₀ i)) :=
      Finset.sum_sub_distrib (fun i : I => decompositionParity mark (DP₁ i))
        (fun i : I => decompositionParity mark (DP₀ i))
    have hj : (∑ j, (decompositionParity mark (DQ₁ j)-decompositionParity mark (DQ₀ j))) =
        (∑ j, decompositionParity mark (DQ₁ j))-(∑ j, decompositionParity mark (DQ₀ j)) :=
      Finset.sum_sub_distrib (fun j : J => decompositionParity mark (DQ₁ j))
        (fun j : J => decompositionParity mark (DQ₀ j))
    rw [hDp,hDn,hposBit,hnegBit,hbP,hbQ,hi,hj]
    abel

omit [Fintype V] in
/-- One occurrence has two ordinary decompositions of the same graph.
The parity comparison retains the root, subdivision and absorber terms. -/
theorem switch_local_comparison {H : Host V A} {F : Set (Multiset A)}
    (mark : Finset V → ZMod 2) {R W P B : Finset (Sym2 V)}
    {root wedge route off on : Finset (Finset V)}
    (hRoot : IsDecomposition H F R root)
    (hWedge : IsDecomposition H F (R ∪ W) wedge)
    (hRoute : IsDecomposition H F (W ∪ P) route)
    (hOff : IsDecomposition H F B off)
    (hOn : IsDecomposition H F (B ∪ P) on)
    (hR : Disjoint R (W ∪ P)) (hWP : Disjoint W P) (hB : Disjoint B ((R ∪ W) ∪ P)) :
    let G := ((R ∪ W) ∪ P) ∪ B
    IsDecomposition H F G ((root ∪ route) ∪ off) ∧
      IsDecomposition H F G (wedge ∪ on) ∧
      decompositionParity mark ((root ∪ route) ∪ off) - decompositionParity mark (wedge ∪ on) =
        decompositionParity mark root + (decompositionParity mark route - decompositionParity mark wedge) +
        (decompositionParity mark off - decompositionParity mark on) := by
  intro G
  have hBase : Disjoint (R ∪ (W ∪ P)) B := by
    rw [← union_assoc]
    exact hB.symm
  have hOther : Disjoint (R ∪ W) (B ∪ P) := disjoint_union_right.mpr
    ⟨(disjoint_union_right.mp hB).1.symm,disjoint_union_left.mpr
      ⟨(disjoint_union_right.mp hR).2,hWP⟩⟩
  have hFirst := (hRoot.union hRoute hR).union hOff hBase
  have hSecond := hWedge.union hOn hOther
  have h₁ : decompositionParity mark ((root ∪ route) ∪ off) =
      decompositionParity mark root + decompositionParity mark route + decompositionParity mark off := by
    unfold decompositionParity
    rw [sum_union (disjoint_modes_of_disjoint_graphs (hRoot.union hRoute hR) hOff hBase),
      sum_union (disjoint_modes_of_disjoint_graphs hRoot hRoute hR)]
  have h₂ : decompositionParity mark (wedge ∪ on) =
      decompositionParity mark wedge + decompositionParity mark on :=
    sum_union (disjoint_modes_of_disjoint_graphs hWedge hOn hOther)
  refine ⟨?_,?_,?_⟩
  · convert hFirst using 1 <;> dsimp only [G] <;> ac_rfl
  · convert hSecond using 1 <;> dsimp only [G] <;> ac_rfl
  · rw [h₁,h₂]
    abel

end
end DLP.Round14

#print axioms DLP.Round14.switch_global_modes
#print axioms DLP.Round14.switch_local_comparison
