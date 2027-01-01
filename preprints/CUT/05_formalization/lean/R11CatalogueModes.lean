module

public import R11CatalogueTransport
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.Round11
open Finset TypedTriangle

noncomputable section
open Classical

set_option maxHeartbeats 1800000 in
/-- Install ON modes for the selected ordinary decomposition and OFF
modes for the other entries. Only the selected expanded roots need to
partition the demand, while all private edges are always covered. -/
theorem routed_catalogue_on_off {I E V A : Type*} [DecidableEq E]
    {H : Host V A} {types : Set (Multiset A)} (G : Finset E) (W Q : Finset I)
    (boundary : I → Finset E) (f : E → Finset (Sym2 V)) (J : I → Finset (Sym2 V))
    (D₀ D₁ : I → Finset (Finset V))
    (hQW : Q ⊆ W) (hun : Q.biUnion boundary = G) (hQ : (↑Q : Set I).PairwiseDisjoint boundary)
    (hf : (↑G : Set E).PairwiseDisjoint f)
    (hJ : (↑W : Set I).PairwiseDisjoint J)
    (hsep : ∀ T ∈ W, ∀ U ∈ W, Disjoint (J T) ((boundary U).biUnion f))
    (h₀ : ∀ T ∈ W, IsDecomposition H types (J T) (D₀ T))
    (h₁ : ∀ T ∈ W, IsDecomposition H types (J T ∪ (boundary T).biUnion f) (D₁ T)) :
    IsDecomposition H types (W.biUnion J ∪ G.biUnion f)
      (W.biUnion (fun T => if T ∈ Q then D₁ T else D₀ T)) := by
  obtain ⟨heq,hroot⟩ := expand_catalogue_partition G Q boundary f hun hQ hf
  let R (T : I) := if T ∈ Q then (boundary T).biUnion f else ∅
  let D (T : I) := if T ∈ Q then D₁ T else D₀ T
  have hmode (T : I) (hT : T ∈ W) : IsDecomposition H types (J T ∪ R T) (D T) := by
    by_cases h : T ∈ Q
    · simpa only [R,D,ite_eq_left h] using h₁ T hT
    · simpa only [R,D,ite_eq_right h,union_empty] using h₀ T hT
  have hsep' (T U : I) (hT : T ∈ W) (hU : U ∈ W) : Disjoint (J T) (R U) := by
    by_cases h : U ∈ Q
    · simpa only [R,ite_eq_left h] using hsep T hT U hU
    · simp [R,h]
  have hr (T U : I) (hne : T ≠ U) : Disjoint (R T) (R U) := by
    by_cases hT : T ∈ Q <;> by_cases hU : U ∈ Q
    · simpa only [R,ite_eq_left hT,ite_eq_left hU] using hroot hT hU hne
    all_goals simp [R,hT,hU]
  have hdis (T : I) (hT : T ∈ W) (U : I) (hU : U ∈ W) (hne : T ≠ U) :
      Disjoint (J T ∪ R T) (J U ∪ R U) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hJ hT hU hne,hsep' T U hT hU⟩,
      disjoint_union_right.mpr ⟨(hsep' U T hU hT).symm,hr T U hne⟩⟩
  have hexact : W.biUnion (fun T => J T ∪ R T) = W.biUnion J ∪ Q.biUnion (fun T => (boundary T).biUnion f) := by
    ext e
    constructor
    · intro h
      obtain ⟨T,hT,h⟩ := mem_biUnion.mp h
      rcases mem_union.mp h with h | h
      · exact mem_union_left _ (mem_biUnion.mpr ⟨T,hT,h⟩)
      · by_cases hq : T ∈ Q
        · exact mem_union_right _ (mem_biUnion.mpr ⟨T,hq,by simpa [R,hq] using h⟩)
        · simp [R,hq] at h
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨T,hT,h⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨T,hT,mem_union_left _ h⟩
      · obtain ⟨T,hT,h⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨T,hQW hT,mem_union_right _ (by simpa [R,hT] using h)⟩
  rw [← heq,← hexact]
  exact isDecomposition_biUnion W _ D hmode hdis

/-- Fix the union of both modes of each installed absorber before
selecting the ordinary decomposition. Every later assembly uses only
triangles in that common catalogue. -/
theorem routed_catalogue_fixed_modes {I E V A : Type*} [DecidableEq E]
    {H : Host V A} {types : Set (Multiset A)} (W : Finset I) (boundary : I → Finset E)
    (f : E → Finset (Sym2 V)) (J : I → Finset (Sym2 V))
    (hJ : (↑W : Set I).PairwiseDisjoint J)
    (hsep : ∀ T ∈ W, ∀ U ∈ W, Disjoint (J T) ((boundary U).biUnion f))
    (hAbs : ∀ T ∈ W, IsAbsorber H types (J T) ((boundary T).biUnion f)) :
    ∃ catalogue : Finset (Finset V),
      (∀ T ∈ catalogue, T.card = 3 ∧ triEdges T ⊆ W.biUnion (fun U => J U ∪ (boundary U).biUnion f)) ∧
      (∀ e, (catalogue.filter (fun T => e ∈ triEdges T)).card ≤
        2*(W.filter (fun U => e ∈ J U)).card +
          (W.filter (fun U => e ∈ (boundary U).biUnion f)).card) ∧
      ∀ G (Q : Finset I), Q ⊆ W → Q.biUnion boundary = G →
        (↑Q : Set I).PairwiseDisjoint boundary → (↑G : Set E).PairwiseDisjoint f →
        ∃ D ⊆ catalogue, IsDecomposition H types (W.biUnion J ∪ G.biUnion f) D := by
  choose! D₀ h₀ using fun T hT => (hAbs T hT).2.1
  choose! D₁ h₁ using fun T hT => (hAbs T hT).2.2
  have hcount (e : Sym2 V) (P : Finset (Sym2 V)) (D : Finset (Finset V))
      (hD : IsDecomposition H types P D) :
      (D.filter (fun T => e ∈ triEdges T)).card ≤ if e ∈ P then 1 else 0 := by
    by_cases he : e ∈ P
    · rw [ite_eq_left he,card_le_one]
      intro T hT U hU
      obtain ⟨hT,heT⟩ := mem_filter.mp hT
      obtain ⟨hU,heU⟩ := mem_filter.mp hU
      by_contra hne
      exact (Finset.disjoint_left.mp (hD.2.1 hT hU hne)) heT heU
    · rw [ite_eq_right he,Nat.le_zero,card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro T hT
      obtain ⟨hT,heT⟩ := mem_filter.mp hT
      exact he (hD.2.2 ▸ mem_biUnion.mpr ⟨T,hT,heT⟩)
  refine ⟨W.biUnion (fun T => D₀ T ∪ D₁ T),?_,?_,?_⟩
  · intro T hT
    obtain ⟨U,hU,hT⟩ := mem_biUnion.mp hT
    rcases mem_union.mp hT with hz | hz
    · exact ⟨((h₀ U hU).1 T hz).1, fun e he => mem_biUnion.mpr
        ⟨U,hU,mem_union_left _ ((h₀ U hU).2.2 ▸ mem_biUnion.mpr ⟨T,hz,he⟩)⟩⟩
    · exact ⟨((h₁ U hU).1 T hz).1, fun e he => mem_biUnion.mpr
        ⟨U,hU,(h₁ U hU).2.2 ▸ mem_biUnion.mpr ⟨T,hz,he⟩⟩⟩
  · intro e
    have hsplit : (W.biUnion (fun T => D₀ T ∪ D₁ T)).filter (fun T => e ∈ triEdges T) =
        W.biUnion (fun U => (D₀ U).filter (fun T => e ∈ triEdges T) ∪
          (D₁ U).filter (fun T => e ∈ triEdges T)) := by
      ext T
      simp only [mem_biUnion,mem_filter,mem_union]
      aesop
    rw [hsplit]
    refine card_biUnion_le.trans (le_trans (sum_le_sum fun U _ => card_union_le _ _) ?_)
    rw [sum_add_distrib]
    have hlocal (U : I) (hU : U ∈ W) :
        (if e ∈ J U ∪ (boundary U).biUnion f then (1 : ℕ) else 0) ≤
          (if e ∈ J U then 1 else 0)+(if e ∈ (boundary U).biUnion f then 1 else 0) := by
      by_cases hj : e ∈ J U <;> by_cases hb : e ∈ (boundary U).biUnion f <;> simp [hj,hb]
    have hbase := sum_le_sum (fun U hU => hcount e (J U) (D₀ U) (h₀ U hU))
    have hmode := sum_le_sum (fun U hU => (hcount e _ (D₁ U) (h₁ U hU)).trans (hlocal U hU))
    rw [sum_add_distrib] at hmode
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one] at hbase hmode
    omega
  · intro G Q hQW hun hQ hf
    refine ⟨W.biUnion (fun T => if T ∈ Q then D₁ T else D₀ T),?_,
      routed_catalogue_on_off G W Q boundary f J D₀ D₁ hQW hun hQ hf hJ hsep h₀ h₁⟩
    intro T hT
    obtain ⟨U,hU,hT⟩ := mem_biUnion.mp hT
    refine mem_biUnion.mpr ⟨U,hU,?_⟩
    by_cases h : U ∈ Q
    · exact mem_union_right _ (by simpa only [ite_eq_left h] using hT)
    · exact mem_union_left _ (by simpa only [ite_eq_right h] using hT)

end
end DLP.Round11

#print axioms DLP.Round11.routed_catalogue_on_off
#print axioms DLP.Round11.routed_catalogue_fixed_modes
