module

public import R11OrdinaryCatalogueInput
public import RequestProject.TypedTriangle.Packing
public import R14ModFourIndex

@[expose] public section

namespace DLP.Round11
open Finset TypedTriangle RefinedAbsorption RefinedAbsorption.Original2024

noncomputable section
open Classical

variable {V : Type*} [DecidableEq V]

private theorem toFinset_injective : Function.Injective (Sym2.toFinset : Sym2 V → Finset V) := by
  intro x y h
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      have hc : c ∈ s(a,b) := Sym2.mem_toFinset.mp (h.symm ▸ Sym2.mem_toFinset.mpr (by simp))
      have hd : d ∈ s(a,b) := Sym2.mem_toFinset.mp (h.symm ▸ Sym2.mem_toFinset.mpr (by simp))
      have ha : a ∈ s(c,d) := Sym2.mem_toFinset.mp (h ▸ Sym2.mem_toFinset.mpr (by simp))
      have hb : b ∈ s(c,d) := Sym2.mem_toFinset.mp (h ▸ Sym2.mem_toFinset.mpr (by simp))
      simp only [Sym2.mem_iff,Sym2.eq_iff] at hc hd ha hb ⊢
      aesop

private theorem mem_boundary_iff {e : Sym2 V} (he : ¬e.IsDiag) (T : Finset V) :
    e ∈ triEdges T ↔ e.toFinset ⊆ T := by
  induction e using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := by simpa using he
    simp only [mem_triEdges,Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff]
    tauto

private theorem singleton_degree_set {L : Finset (Sym2 V)} (v : V) :
    RefinedAbsorption.deg (L.image Sym2.toFinset) {v} = (L.filter (fun e => v ∈ e)).card := by
  unfold RefinedAbsorption.deg
  have h : ((L.image Sym2.toFinset).filter (fun e => {v} ⊆ e)) =
      (L.filter (fun e => v ∈ e)).image Sym2.toFinset := by
    ext e
    simp only [mem_filter,mem_image,singleton_subset_iff]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hv⟩
      exact ⟨x,⟨hx,Sym2.mem_toFinset.mp hv⟩,rfl⟩
    · rintro ⟨x,⟨hx,hv⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,Sym2.mem_toFinset.mpr hv⟩
  rw [h,card_image_of_injective _ toFinset_injective]

private theorem mem_vertex_edge_image (L : Finset (Sym2 V)) (e : Sym2 V) :
    e.toFinset ∈ L.image Sym2.toFinset ↔ e ∈ L := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := mem_image.mp h
    exact toFinset_injective he ▸ hf
  · intro h
    exact mem_image.mpr ⟨e,h,rfl⟩

/-- The inputs of the complete-skeleton refined theorem in physical
edge coordinates, including its degree bound. -/
theorem refined_reserve_input {n : ℕ} (X : Finset (Sym2 (Fin n))) (D : ℝ)
    (hX : ∀ e ∈ X, ¬e.IsDiag) (hD : ∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ D) :
    X.image Sym2.toFinset ⊆ completeRGraph (Fin n) 2 ∧ MaxDegLE 2 (X.image Sym2.toFinset) D := by
  constructor
  · intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    exact mem_powersetCard.mpr ⟨subset_univ _,Sym2.card_toFinset_of_not_isDiag e (hX e he)⟩
  · intro S hS
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    calc
      (RefinedAbsorption.deg (X.image Sym2.toFinset) {v} : ℝ) =
          ((X.filter (fun e => v ∈ e)).card : ℝ) :=
        congrArg (fun k : ℕ => (k : ℝ)) (singleton_degree_set (L := X) v)
      _ ≤ D := hD v

/-- Translate the two-set edge representation of the imported
refined theorem to physical unordered edges. The selector preserves
both exact coverage and edge multiplicities. -/
theorem refined_catalogue_physical {V : Type*} [Fintype V] [DecidableEq V]
    (X : Finset (Sym2 V)) (hX : ∀ e ∈ X, ¬e.IsDiag)
    (A W : Finset (Finset V)) (Q : Finset (Finset V) → Finset (Finset V)) (M : ℕ)
    (hO : IsOmniAbsorberOn 3 2 univ (X.image Sym2.toFinset) A W Q)
    (hM : IsRefinedOmni M (X.image Sym2.toFinset) A W) :
    ∃ G : Finset (Sym2 V), G.image Sym2.toFinset = A ∧ Disjoint G X ∧
      (∀ e ∈ G, ¬e.IsDiag) ∧
      (∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ G ∪ X) ∧
      (∀ e ∈ G ∪ X, (W.filter (fun T => e ∈ triEdges T)).card ≤ M) ∧
      (∀ v, (G.filter (fun e => v ∈ e)).card = RefinedAbsorption.deg A {v}) ∧
      ∀ L ⊆ X, 3 ∣ L.card → (∀ v, 2 ∣ (L.filter (fun e => v ∈ e)).card) →
        ∃ W' ⊆ W, W'.biUnion triEdges = G ∪ L ∧ (W' : Set (Finset V)).PairwiseDisjoint triEdges := by
  let G := (univ : Finset (Sym2 V)).filter (fun e => e.toFinset ∈ A)
  have hG (e : Sym2 V) : e ∈ G ↔ e.toFinset ∈ A := by simp [G]
  have hGneq (e : Sym2 V) (he : e ∈ G) : ¬e.IsDiag := by
    intro h
    have ha := (hO.graphA _ ((hG e).mp he)).1
    rw [Sym2.card_toFinset_of_isDiag e h] at ha
    omega
  have hGA : G.image Sym2.toFinset = A := by
    ext T
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact (hG e).mp he
    · intro h
      obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (hO.graphA T h).1
      exact mem_image.mpr ⟨s(u,v),(hG _).mpr (by simpa [Sym2.toFinset_mk_eq] using h),Sym2.toFinset_mk_eq⟩
  have hx (e : Sym2 V) : e.toFinset ∈ X.image Sym2.toFinset ↔ e ∈ X := mem_vertex_edge_image X e
  have hmult (W' : Finset (Finset V)) (e : Sym2 V) (he : ¬e.IsDiag) :
      (W'.filter (fun T => e ∈ triEdges T)).card = cliqueMult W' e.toFinset := by
    unfold cliqueMult
    rw [filter_congr (fun T _ => mem_boundary_iff he T)]
  refine ⟨G,hGA,?_,hGneq,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun e heG heX => Finset.disjoint_left.mp hO.disjoint
      ((hx e).mpr heX) ((hG e).mp heG)
  · intro T hT
    refine ⟨(hO.family T hT).1,?_⟩
    intro e he
    have hn : ¬e.IsDiag := by
      induction e using Sym2.ind
      simpa using (mem_triEdges.mp he).2.2
    have h : e.toFinset ∈ cliqueEdges 2 T := mem_powersetCard.mpr
      ⟨(mem_boundary_iff hn T).mp he, Sym2.card_toFinset_of_not_isDiag e hn⟩
    exact mem_union.mpr ((mem_union.mp ((hO.family T hT).2 h)).elim
      (fun h => Or.inr ((hx e).mp h)) (fun h => Or.inl ((hG e).mpr h)))
  · intro e he
    have hn := (mem_union.mp he).elim (hGneq e) (hX e)
    rw [hmult W e hn]
    exact hM _ (mem_union.mpr ((mem_union.mp he).elim (fun h => Or.inr ((hG e).mp h))
      (fun h => Or.inl ((hx e).mpr h))))
  · intro v
    rw [← hGA,singleton_degree_set]
  · intro L hL hmass hver
    have hdiv : IsDivisible 3 2 (L.image Sym2.toFinset) := by
      intro S hS
      by_cases h : S.card = 0
      · obtain rfl := card_eq_zero.mp h
        simpa [RefinedAbsorption.deg,card_image_of_injective _ toFinset_injective] using hmass
      · obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
        simpa [singleton_degree_set] using hver v
    have hsub : L.image Sym2.toFinset ⊆ X.image Sym2.toFinset := image_subset_image hL
    let W' := Q (L.image Sym2.toFinset)
    have hD := hO.decomp _ hsub hdiv
    have hcount (e : Sym2 V) (he : ¬e.IsDiag) :
        (W'.filter (fun T => e ∈ triEdges T)).card = if e ∈ G ∪ L then 1 else 0 := by
      rw [hmult W' e he,hD.mult_eq _ (Sym2.card_toFinset_of_not_isDiag e he)]
      simp only [mem_union,← hG e,mem_vertex_edge_image]
    refine ⟨W',hO.subset_family _ hsub hdiv,?_,?_⟩
    · ext e
      constructor
      · intro h
        obtain ⟨T,hT,he⟩ := mem_biUnion.mp h
        have hn : ¬e.IsDiag := by
          induction e using Sym2.ind
          simpa using (mem_triEdges.mp he).2.2
        have hp : 0 < (W'.filter (fun T => e ∈ triEdges T)).card :=
          card_pos.mpr ⟨T,mem_filter.mpr ⟨hT,he⟩⟩
        by_contra he'
        rw [hcount e hn,ite_eq_right he'] at hp
        omega
      · intro he
        have hn := (mem_union.mp he).elim (hGneq e) (fun h => hX e (hL h))
        have hc := hcount e hn
        rw [ite_eq_left he] at hc
        obtain ⟨T,hT⟩ := card_pos.mp (by omega : 0 < (W'.filter (fun T => e ∈ triEdges T)).card)
        exact mem_biUnion.mpr ⟨T,(mem_filter.mp hT).1,(mem_filter.mp hT).2⟩
    · intro T hT U hU hne
      apply Finset.disjoint_left.mpr
      intro e heT heU
      have hn : ¬e.IsDiag := by
        induction e using Sym2.ind
        simpa using (mem_triEdges.mp heT).2.2
      have hc := hcount e hn
      have hle : (W'.filter (fun T => e ∈ triEdges T)).card ≤ 1 := by split_ifs at hc <;> omega
      exact hne (card_le_one.mp hle T (mem_filter.mpr ⟨hT,heT⟩) U (mem_filter.mpr ⟨hU,heU⟩))

/-- A compatible physical residual satisfies both divisibility
premises of the ordinary refined catalogue selector. -/
theorem compatible_residual_divisible {V : Type} [Fintype V] (C : Complex V)
    (L : Finset (Sym2 V)) (hL : IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) L) :
    3 ∣ L.card ∧ ∀ v, 2 ∣ (L.filter (fun e => v ∈ e)).card := by
  have ho := Round14.ordinary_span_arithmetic C (Round14.permitted_lattice_le_ordinary C hL)
  have hm := ho.2.2
  rw [Round15.edge_indicator_mass] at hm
  refine ⟨by exact_mod_cast hm,?_⟩
  intro v
  have hv := ho.2.1 v
  have he : Round15.signedEdgeDegree (ind L) v = ((L.filter (fun e => v ∈ e)).card : ℤ) := by
    unfold Round15.signedEdgeDegree
    have hx : (univ : Finset (Sym2 V)).filter (fun e => e ∈ L ∧ v ∈ e) =
        L.filter (fun e => v ∈ e) := by ext e; simp
    rw [← hx, card_eq_sum_ones]
    push_cast
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : e ∈ L <;> by_cases h' : v ∈ e <;> simp [ind,h,h']
  rw [he,even_iff_two_dvd] at hv
  exact_mod_cast hv

end
end DLP.Round11

#print axioms DLP.Round11.refined_reserve_input
#print axioms DLP.Round11.refined_catalogue_physical
#print axioms DLP.Round11.compatible_residual_divisible
