module

public import R14SwitchRoutedSides
public import R14SwitchTriangleSlots
public import R14OccurrenceSubdivision

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round15

noncomputable section
open Classical

variable {V : Type} [Fintype V]

private theorem triangle_slots_of_labels (T : Finset V) (h : T.card = 3) (f : Fin 3 → Sym2 V)
    (hf : ∀ i, f i = (triangleEdgeSlots T h i).val) :
    univ.biUnion (fun i => ({f i} : Finset (Sym2 V))) = triEdges T ∧ Function.Injective f := by
  constructor
  · ext e
    simp only [mem_biUnion,mem_univ,true_and,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      rw [hf]
      exact (triangleEdgeSlots T h i).property
    · intro he
      obtain ⟨i,hi⟩ := (triangleEdgeSlots T h).surjective ⟨e,he⟩
      exact ⟨i,(congrArg Subtype.val hi).symm.trans (hf i).symm⟩
  · intro i j hij
    apply (triangleEdgeSlots T h).injective
    exact Subtype.ext ((hf i).symm.trans (hij.trans (hf j)))

set_option maxHeartbeats 2800000 in
/-- Route a signed ordinary relation on the physical host using the
canonical occurrence matching. The positive and negative expanded
cycles partition the same edge set, and the placement budget is linear
in the certificate norm. -/
theorem route_signed_ordinary_relation (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (r : Finset V → ℤ) (hr : r ∈ ordinaryCoefficientSubmodule C.graph)
    (hzero : signedTriangleIncidence r = 0) (S : Finset V)
    (hS : ∀ T : Finset V, r T ≠ 0 → T ⊆ S)
    (hspace : (S.card : ℝ)+9*(coefficientL1 r : ℝ)+4 < (1-4*d₁)*C.order) :
    let I := TriangleOccurrence (positiveCopies r)
    let J := TriangleOccurrence (negativeCopies r)
    ∃ L : I → Fin 12 ↪ V, ∃ R : J → Fin 12 ↪ V, ∃ W : Finset V,
      S ⊆ W ∧ (W.card : ℤ) ≤ S.card+9*coefficientL1 r ∧
      (∀ i t, L i t ∈ W ∧ C.graph.Adj (L i t) (L i (finRotate 12 t))) ∧
      (∀ j t, R j t ∈ W ∧ C.graph.Adj (R j t) (R j (finRotate 12 t))) ∧
      (∀ i i', i ≠ i' → Disjoint (twelveCycleEdges (L i)) (twelveCycleEdges (L i'))) ∧
      (∀ j j', j ≠ j' → Disjoint (twelveCycleEdges (R j)) (twelveCycleEdges (R j'))) ∧
      univ.biUnion (fun i => twelveCycleEdges (L i)) = univ.biUnion (fun j => twelveCycleEdges (R j)) ∧
      ∃ (U : ∀ i, OccurrenceSubdivision C i.1 (twelveCycleEdges (L i)) W)
        (Z : ∀ j, OccurrenceSubdivision C j.1 (twelveCycleEdges (R j)) W),
        ∀ mark, (∑ i, (decompositionParity mark (U i).after - decompositionParity mark (U i).before)) +
          (∑ j, (decompositionParity mark (Z j).after - decompositionParity mark (Z j).before)) = 0 := by
  intro I J
  have hPos (i : I) : r i.1 ≠ 0 := by
    have h := i.2.isLt
    change i.2.val < (r i.1).toNat at h
    omega
  have hNeg (j : J) : r j.1 ≠ 0 := by
    have h := j.2.isLt
    change j.2.val < (-r j.1).toNat at h
    omega
  have hP (i : I) : C.graph.IsNClique 3 i.1 := by by_contra h; exact hPos i (hr _ h)
  have hQ (j : J) : C.graph.IsNClique 3 j.1 := by by_contra h; exact hNeg j (hr _ h)
  let x (i : I) := triangleVertexSlots i.1 (hP i).card_eq
  let y (j : J) := triangleVertexSlots j.1 (hQ j).card_eq
  let sp := occurrenceSlots (positiveCopies r) (fun i => (hP i).card_eq)
  let sn := occurrenceSlots (negativeCopies r) (fun j => (hQ j).card_eq)
  let q := signedOccurrenceMatching r hzero
  let pair := sp.trans (q.trans sn.symm)
  have hmatch (b : I × Fin 3) : let a := pair b
      s(y a.1 a.2,y a.1 (finRotate 3 a.2)) = s(x b.1 b.2,x b.1 (finRotate 3 b.2)) := by
    intro a
    have h : sn a = q (sp b) := sn.apply_symm_apply _
    change (sn a).2.val = (sp b).2.val
    rw [h]
    exact signedOccurrenceMatching_edge r hzero (sp b)
  have hcounts := (signedOccurrenceCounts C r hr).1
  change (Fintype.card I : ℤ)+(Fintype.card J : ℤ) = coefficientL1 r at hcounts
  have hI : (Fintype.card I : ℤ) ≤ coefficientL1 r := by omega
  have hI' : (Fintype.card I : ℝ) ≤ (coefficientL1 r : ℝ) := by exact_mod_cast hI
  have hbudget : (S.card : ℝ)+3*Fintype.card (I × Fin 3)+4 < (1-4*d₁)*C.order := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  obtain ⟨L,R,W,hSW,hW,hL,hR,hLd,hRd,hcover,p,hparts,hfresh,hLe,hRe⟩ :=
    switch_routed_sides C hd S x y
      (fun i t => hS i.1 (hPos i) (triangleVertexSlots_mem _ _ t))
      (fun j t => hS j.1 (hNeg j) (triangleVertexSlots_mem _ _ t))
      (fun i t => (hP i).isClique (triangleVertexSlots_mem _ _ t)
        (triangleVertexSlots_mem _ _ _) ((x i).injective.ne (rotate_three_ne t)))
      pair hmatch hbudget
  refine ⟨L,R,W,hSW,?_,hL,hR,hLd,hRd,hcover,?_⟩
  · have hh : (W.card : ℤ) ≤ (S.card : ℤ)+3*(Fintype.card (I × Fin 3) : ℤ) := by exact_mod_cast hW
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hh
    linarith
  let u (b : I × Fin 3) := x b.1 b.2
  let v (b : I × Fin 3) := x b.1 (finRotate 3 b.2)
  let δ (mark : Finset V → ZMod 2) (b : I × Fin 3) :=
    decompositionParity mark (switchRouteFaces (u b) (v b) (p b)) -
      decompositionParity mark (switchWedgeFaces (u b) (v b) (p b))
  have hm (T : Finset V) (hT : T.card = 3) (q : Fin 3 ↪ (I × Fin 3))
      (hq : ∀ t, s(u (q t),v (q t)) = (triangleEdgeSlots T hT t).val) :
      ∃ U : OccurrenceSubdivision C T (univ.biUnion (fun t => switchRouteEdges (u (q t)) (v (q t)) (p (q t)))) W,
        ∀ mark, decompositionParity mark U.after - decompositionParity mark U.before = ∑ t, δ mark (q t) := by
    obtain ⟨he,hinj⟩ := triangle_slots_of_labels T hT _ hq
    exact occurrence_subdivision_on_support C S W hSW T (u ∘ q) (v ∘ q) (p ∘ q)
      (fun t => ⟨hS _ (hPos (q t).1) (triangleVertexSlots_mem _ _ _),
        hS _ (hPos (q t).1) (triangleVertexSlots_mem _ _ _)⟩) he hinj
      (fun t => ⟨(hparts (q t)).1,(hparts (q t)).2.1⟩)
      (fun t t' h => hfresh _ _ (q.injective.ne h)) (fun t => (hparts (q t)).2.2)
  have hMu (i : I) : ∃ U : OccurrenceSubdivision C i.1 (twelveCycleEdges (L i)) W,
      ∀ mark, decompositionParity mark U.after - decompositionParity mark U.before = ∑ t, δ mark (i,t) := by
    rw [hLe]
    exact hm i.1 (hP i).card_eq ⟨fun t => (i,t),fun _ _ h => congrArg Prod.snd h⟩ (fun _ => rfl)
  have hMz (j : J) : ∃ U : OccurrenceSubdivision C j.1 (twelveCycleEdges (R j)) W,
      ∀ mark, decompositionParity mark U.after - decompositionParity mark U.before =
        ∑ t, δ mark (pair.symm (j,t)) := by
    rw [hRe]
    refine hm j.1 (hQ j).card_eq
      ((⟨fun t => (j,t),fun _ _ h => congrArg Prod.snd h⟩ : Fin 3 ↪ (J × Fin 3)).trans pair.symm.toEmbedding) ?_
    intro t
    change s(u (pair.symm (j,t)),v (pair.symm (j,t))) = s(y j t,y j (finRotate 3 t))
    have hh := hmatch (pair.symm (j,t))
    simpa only [Equiv.apply_symm_apply,u,v] using hh.symm
  choose U hu using hMu
  choose Z hz using hMz
  refine ⟨U,Z,fun mark => ?_⟩
  simp only [hu,hz]
  rw [← Fintype.sum_prod_type (δ mark),
    ← Fintype.sum_prod_type (fun a : J × Fin 3 => δ mark (pair.symm a)),Equiv.sum_comp pair.symm (δ mark)]
  exact (by decide : ∀ b : ZMod 2, b+b = 0) _

end
end DLP.Round14

#print axioms DLP.Round14.route_signed_ordinary_relation
