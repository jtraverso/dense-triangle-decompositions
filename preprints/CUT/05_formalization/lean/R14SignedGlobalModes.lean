module

public import R14SignedCycleRouting
public import R14SwitchModes
public import R14SwitchParityTransport

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle Round15 Round11

noncomputable section
open Classical

variable {V : Type} [Fintype V]

private theorem occurs_local_switch (C : Complex V) {T W W' : Finset V}
    {P B : Finset (Sym2 V)} {off on : Finset (Finset V)}
    (U : OccurrenceSubdivision C T P W) (hT : C.graph.IsNClique 3 T) (hWW' : W ⊆ W')
    (hOff : IsDecomposition (TypedEncoding.host (ordinaryComplex C))
      (TypedEncoding.types (ordinaryComplex C)) B off)
    (hOn : IsDecomposition (TypedEncoding.host (ordinaryComplex C))
      (TypedEncoding.types (ordinaryComplex C)) (B ∪ P) on)
    (hFresh : ∀ e ∈ B, ∃ z ∈ e, z ∉ W) (hSupport : ∀ e ∈ B, ∀ z ∈ e, z ∈ W')
    (mark : Finset V → ZMod 2)
    (hOdd : mark T + (decompositionParity mark U.after - decompositionParity mark U.before) +
      (decompositionParity mark off - decompositionParity mark on) = 1) :
    ∃ (G : Finset (Sym2 V)) (D₀ D₁ : Finset (Finset V)),
      IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) G D₀ ∧
      IsDecomposition (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) G D₁ ∧
      decompositionParity mark D₀ - decompositionParity mark D₁ = 1 ∧
      ∀ e ∈ G, ∀ v ∈ e, v ∈ W' := by
  have hdis : Disjoint B ((triEdges T ∪ U.wedge) ∪ P) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨z,hze,hz⟩ := hFresh e he
    exact hz (U.vertex_mem e hf z hze)
  obtain ⟨h₀,h₁,hmark⟩ := switch_local_comparison mark (ordinary_singleton_mode C T hT)
    U.before_mode U.after_mode hOff hOn U.root_disjoint U.wedge_disjoint hdis
  refine ⟨_,_,_,h₀,h₁,?_,?_⟩
  · rw [hmark]
    simpa only [decompositionParity,sum_singleton] using hOdd
  · intro e he z hz
    exact (mem_union.mp he).elim (fun hh => hWW' (U.vertex_mem e hh z hz)) (fun hh => hSupport e hh z hz)

set_option maxHeartbeats 3800000 in
/-- Realize the two global modes of an ordinary signed relation. Each
occurrence has its own private absorber. The sign determines which of
its modes is used and hence which side covers the common routes. -/
theorem signed_global_modes (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (r : Finset V → ℤ) (hr : r ∈ ordinaryCoefficientSubmodule C.graph)
    (hzero : signedTriangleIncidence r = 0) (S : Finset V)
    (hS : ∀ T : Finset V, r T ≠ 0 → T ⊆ S)
    (hspace : (S.card : ℝ)+54*(coefficientL1 r : ℝ)+4 < (1-4*d₁)*C.order) :
    let I := TriangleOccurrence (positiveCopies r)
    let J := TriangleOccurrence (negativeCopies r)
    let H := TypedEncoding.host (ordinaryComplex C)
    let F := TypedEncoding.types (ordinaryComplex C)
    ∃ (L : I → Fin 12 ↪ V) (R : J → Fin 12 ↪ V)
      (A₀ : I → Finset (Sym2 V)) (B₀ : J → Finset (Sym2 V))
      (DP₀ DP₁ : I → Finset (Finset V)) (DQ₀ DQ₁ : J → Finset (Finset V)),
      (∀ i, IsDecomposition H F (A₀ i) (DP₀ i) ∧
        IsDecomposition H F (A₀ i ∪ twelveCycleEdges (L i)) (DP₁ i)) ∧
      (∀ j, IsDecomposition H F (B₀ j) (DQ₀ j) ∧
        IsDecomposition H F (B₀ j ∪ twelveCycleEdges (R j)) (DQ₁ j)) ∧
      let W := (univ.biUnion A₀) ∪ (univ.biUnion B₀) ∪ (univ.biUnion (fun i => twelveCycleEdges (L i)))
      let Dplus := (univ.biUnion DP₁) ∪ (univ.biUnion DQ₀)
      let Dminus := (univ.biUnion DP₀) ∪ (univ.biUnion DQ₁)
      IsDecomposition H F W Dplus ∧ IsDecomposition H F W Dminus ∧
      (∀ mark : Finset V → ZMod 2, decompositionParity mark Dplus-decompositionParity mark Dminus =
        (∑ i, (decompositionParity mark (DP₁ i)-decompositionParity mark (DP₀ i))) -
        (∑ j, (decompositionParity mark (DQ₁ j)-decompositionParity mark (DQ₀ j)))) ∧
      ∃ U : Finset V, (U.card : ℤ) ≤ S.card+54*coefficientL1 r ∧
        ∀ mark : Finset V → ZMod 2, (∑ i : I, mark i.1)+(∑ j : J, mark j.1) = 1 →
        ∃ (G : Finset (Sym2 V)) (D₀ D₁ : Finset (Finset V)),
          IsDecomposition H F G D₀ ∧ IsDecomposition H F G D₁ ∧
          decompositionParity mark D₀-decompositionParity mark D₁ = 1 ∧
          ∀ e ∈ G, ∀ v ∈ e, v ∈ U := by
  intro I J H F
  have hn : 0 ≤ coefficientL1 r := sum_nonneg (fun _ _ => abs_nonneg _)
  have hn' : (0 : ℝ) ≤ coefficientL1 r := by exact_mod_cast hn
  obtain ⟨L,R,W,hSW,hW,hL,hR,hLd,hRd,hcover,U,Z,hSub⟩ :=
    route_signed_ordinary_relation C hd r hr hzero S hS (by linarith)
  let t : Sum I J → (Fin 12 ↪ V) := Sum.elim L R
  have hcountZ := (signedOccurrenceCounts C r hr).1
  change (Fintype.card I : ℤ)+(Fintype.card J : ℤ) = coefficientL1 r at hcountZ
  have hcount : (Fintype.card (Sum I J) : ℝ) = (coefficientL1 r : ℝ) := by
    rw [Fintype.card_sum,Nat.cast_add]
    exact_mod_cast hcountZ
  have hW' : (W.card : ℝ) ≤ (S.card : ℝ)+9*(coefficientL1 r : ℝ) := by exact_mod_cast hW
  obtain ⟨J₀,W',hWW',hW'card,hJ,hJdis,hJsep⟩ := switch_cycle_absorber_family C hd W univ t
    (fun a _ i => by cases a with
      | inl j => exact (hL j i).1
      | inr j => exact (hR j i).1)
    (fun a _ i => by cases a with
      | inl j => exact (hL j i).2
      | inr j => exact (hR j i).2)
    (by rw [card_univ,hcount]; linarith)
  let A₀ i := J₀ (Sum.inl i)
  let B₀ j := J₀ (Sum.inr j)
  have hp (i : I) : IsAbsorber H F (A₀ i) (twelveCycleEdges (L i)) :=
    (hJ (Sum.inl i) (mem_univ _)).2.1
  have hq (j : J) : IsAbsorber H F (B₀ j) (twelveCycleEdges (R j)) :=
    (hJ (Sum.inr j) (mem_univ _)).2.1
  choose DP₀ hP₀ using fun i => (hp i).2.1
  choose DP₁ hP₁ using fun i => (hp i).2.2
  choose DQ₀ hQ₀ using fun j => (hq j).2.1
  choose DQ₁ hQ₁ using fun j => (hq j).2.2
  have hmode (mark : Finset V → ZMod 2) := switch_global_modes H F mark
    (fun i => twelveCycleEdges (L i)) A₀ (fun j => twelveCycleEdges (R j)) B₀
    DP₀ DP₁ DQ₀ DQ₁ hP₀ hP₁ hQ₀ hQ₁ hLd hRd
    (fun i i' hn => hJdis (Sum.inl i) (mem_univ _) (Sum.inl i') (mem_univ _) (by simpa using hn))
    (fun j j' hn => hJdis (Sum.inr j) (mem_univ _) (Sum.inr j') (mem_univ _) (by simpa using hn))
    (fun i j => hJdis (Sum.inl i) (mem_univ _) (Sum.inr j) (mem_univ _) (by simp))
    (fun i i' => hJsep (Sum.inl i) (mem_univ _) (Sum.inl i') (mem_univ _))
    (fun j j' => hJsep (Sum.inr j) (mem_univ _) (Sum.inr j') (mem_univ _))
    hcover
  refine ⟨L,R,A₀,B₀,DP₀,DP₁,DQ₀,DQ₁,fun i => ⟨hP₀ i,hP₁ i⟩,fun j => ⟨hQ₀ j,hQ₁ j⟩,
    (hmode (fun _ => 0)).1,(hmode (fun _ => 0)).2.1,fun mark => (hmode mark).2.2,W',?_,?_⟩
  · have hcount' : (Fintype.card (Sum I J) : ℤ) = coefficientL1 r := by
      rw [Fintype.card_sum,Nat.cast_add,hcountZ]
    rw [card_univ] at hW'card
    have hh : (W'.card : ℤ) ≤ (W.card : ℤ)+45*(Fintype.card (Sum I J) : ℤ) := by exact_mod_cast hW'card
    omega
  intro mark hOld
  let old : Sum I J → ZMod 2 := Sum.elim (fun i => mark i.1) (fun j => mark j.1)
  let sub : Sum I J → ZMod 2 := Sum.elim
    (fun i => decompositionParity mark (U i).after - decompositionParity mark (U i).before)
    (fun j => decompositionParity mark (Z j).after - decompositionParity mark (Z j).before)
  let shift : Sum I J → ZMod 2 := Sum.elim
    (fun i => decompositionParity mark (DP₀ i) - decompositionParity mark (DP₁ i))
    (fun j => decompositionParity mark (DQ₀ j) - decompositionParity mark (DQ₁ j))
  have hs : (∑ a, sub a) = 0 := by rw [Fintype.sum_sum_type]; exact hSub mark
  have ho : (∑ a, old a) = 1 := by rw [Fintype.sum_sum_type]; exact hOld
  rcases switch_local_or_global_odd old sub shift hs ho with ⟨b,hb⟩ | hg
  · cases b with
    | inl i =>
      have hn : r i.1 ≠ 0 := by
        have h := i.2.isLt
        change i.2.val < (r i.1).toNat at h
        omega
      have hc : C.graph.IsNClique 3 i.1 := by by_contra h; exact hn (hr _ h)
      exact occurs_local_switch C (U i) hc hWW' (hP₀ i) (hP₁ i) (hJ _ (mem_univ _)).2.2.2
        (hJ _ (mem_univ _)).2.2.1 mark hb
    | inr j =>
      have hn : r j.1 ≠ 0 := by
        have h := j.2.isLt
        change j.2.val < (-r j.1).toNat at h
        omega
      have hc : C.graph.IsNClique 3 j.1 := by by_contra h; exact hn (hr _ h)
      exact occurs_local_switch C (Z j) hc hWW' (hQ₀ j) (hQ₁ j) (hJ _ (mem_univ _)).2.2.2
        (hJ _ (mem_univ _)).2.2.1 mark hb
  · obtain ⟨hm₀,hm₁,hm⟩ := hmode mark
    refine ⟨_,_,_,hm₀,hm₁,?_,?_⟩
    · rw [hm]
      have hrw : ∀ a b : ZMod 2, a-b = a+b := by decide
      rw [Fintype.sum_sum_type] at hg
      simpa only [shift,Sum.elim_inl,Sum.elim_inr,hrw,add_comm] using hg
    · intro e he v hv
      simp only [mem_union,mem_biUnion,mem_univ,true_and] at he
      rcases he with (⟨i,hi⟩ | ⟨j,hj⟩) | ⟨i,hi⟩
      · exact (hJ (Sum.inl i) (mem_univ _)).2.2.1 e hi v hv
      · exact (hJ (Sum.inr j) (mem_univ _)).2.2.1 e hj v hv
      · exact hWW' ((U i).vertex_mem e (mem_union_right _ hi) v hv)

end
end DLP.Round14

#print axioms DLP.Round14.signed_global_modes
