module

public import R14HardCatalogueNumbering
public import R14BankActivationBridge
public import R11CatalogueModes

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle Round11 IntegralAudit

noncomputable section
open Classical

/-- Combine the installed soft and hard pieces of R14 §7 for every
compatible residual. The ordinary selector and the fixed bank are
supplied by their respective installation stages. -/
theorem mixed_catalogue_reserve_modes {V : Type} [Fintype V] (C : Complex V)
    (W : Finset (Finset V)) (X O P : Finset (Sym2 V))
    (m h : ℕ) (f : ℕ → Finset V)
    (hf : (range m).image f = W.filter (fun T => T ∈ hardLayer C 4))
    (hinj : Set.InjOn f (range m : Set ℕ))
    (S : Finset V → Finset (Sym2 V)) (J terminal : ℕ → Finset (Sym2 V))
    (hselect : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
        (TypedEncoding.types (ordinaryComplex C)) (O ∪ R) Q ∧
          decompositionParity (hardMark C) Q = (h : ZMod 2))
    (hbank : ∀ A ⊆ range m, A.card % 2 = h % 2 →
      ∃ D, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (P ∪ (bankRequests m h A).biUnion terminal) D) :
    let Soft := W.filter (fun T => T ∉ hardLayer C 4)
    let B := P ∪ (if (m-h)%2 = 1 then terminal m else ∅)
    let Hard := B ∪ (range m).biUnion (fun i => J i ∪ terminal i)
    (Soft : Set (Finset V)).PairwiseDisjoint S →
    (∀ T ∈ Soft, IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (S T) (triEdges T)) →
    (range m : Set ℕ).PairwiseDisjoint (fun i => J i ∪ terminal i) →
    (∀ i ∈ range m, IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C)
      (J i) (triEdges (f i) ∪ terminal i)) →
    Disjoint B ((range m).biUnion (fun i => J i ∪ terminal i)) →
    Disjoint (Soft.biUnion S) Hard →
    Disjoint (Soft.biUnion S ∪ Hard) (W.biUnion triEdges) →
    ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ D, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        ((O ∪ Soft.biUnion S ∪ Hard) ∪ R) D := by
  intro Soft B Hard hS hSa hJ hJa hB hSH hroot R hR hRc
  obtain ⟨Q,hQ,hOrd,hpar⟩ := hselect R hR hRc
  obtain ⟨A,hAm,hAp,_,hAE,hAd⟩ := number_hard_selector C W Q hQ h hpar m f hf hinj
  let Qs := Q.filter (fun T => T ∉ hardLayer C 4)
  let Qh := Q.filter (fun T => T ∈ hardLayer C 4)
  have hQs : Qs ⊆ Soft := fun T hT =>
    mem_filter.mpr ⟨hQ (mem_filter.mp hT).1,(mem_filter.mp hT).2⟩
  have hqcover : Qs ∪ Qh = Q := by
    ext T
    simp only [Qs,Qh,mem_filter,mem_union]
    by_cases hT : T ∈ hardLayer C 4 <;> simp [hT]
  have hqpart : Qs.biUnion triEdges ∪ Qh.biUnion triEdges = O ∪ R := by
    rw [← union_biUnion,hqcover,hOrd.2.2]
  have hqdis : Disjoint (Qs.biUnion triEdges) (Qh.biUnion triEdges) := by
    apply (disjoint_biUnion_left _ _ _).mpr
    intro T hT
    apply (disjoint_biUnion_right _ _ _).mpr
    intro U hU
    obtain ⟨hT,hT'⟩ := mem_filter.mp hT
    obtain ⟨hU,hU'⟩ := mem_filter.mp hU
    exact hOrd.2.1 hT hU (fun e => hT' (e.symm ▸ hU'))
  have hSoftW : Soft ⊆ W := filter_subset _ _
  have hfW (i : ℕ) (hi : i ∈ range m) : f i ∈ W :=
    (mem_filter.mp (hf ▸ mem_image_of_mem f hi)).1
  have hW (T : Finset V) (hT : T ∈ W) : triEdges T ⊆ W.biUnion triEdges :=
    fun _ he => mem_biUnion.mpr ⟨T,hT,he⟩
  have hSSub (T : Finset V) (hT : T ∈ Soft) : S T ⊆ Soft.biUnion S :=
    fun _ he => mem_biUnion.mpr ⟨T,hT,he⟩
  have hJSub (i : ℕ) (hi : i ∈ range m) : J i ∪ terminal i ⊆ Hard :=
    fun _ he => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,he⟩)
  have hsSep (T : Finset V) (hT : T ∈ Soft) (U : Finset V) (hU : U ∈ Soft) :
      Disjoint (S T) ((triEdges U).biUnion (fun e => {e})) := by
    rw [biUnion_singleton_eq_self]
    exact hroot.mono (fun e he => mem_union_left _ (hSSub T hT he)) (hW U (hSoftW hU))
  obtain ⟨_,_,_,hSoft⟩ := routed_catalogue_fixed_modes Soft triEdges (fun e => {e}) S hS hsSep
    (fun T hT => by simpa only [biUnion_singleton_eq_self] using hSa T hT)
  have hSingle (E : Finset (Sym2 V)) :
      (E : Set (Sym2 V)).PairwiseDisjoint (fun e => ({e} : Finset (Sym2 V))) := by
    intro a _ b _ hab
    simpa using hab
  obtain ⟨Ds,_,hDs⟩ := hSoft (Qs.biUnion triEdges) Qs hQs rfl
    (fun T hT U hU hne => hOrd.2.1 (mem_filter.mp hT).1 (mem_filter.mp hU).1 hne) (hSingle _)
  rw [biUnion_singleton_eq_self] at hDs
  have hJSep (i : ℕ) (hi : i ∈ range m) (j : ℕ) (hj : j ∈ range m) :
      Disjoint (J i ∪ terminal i) (triEdges (f j)) :=
    hroot.mono (fun e he => mem_union_right _ (hJSub i hi he)) (hW (f j) (hfW j hj))
  have hBSep : Disjoint B ((range m).biUnion (fun i => J i ∪ terminal i ∪ triEdges (f i))) := by
    apply (disjoint_biUnion_right _ _ _).mpr
    intro i hi
    apply disjoint_union_right.mpr
    exact ⟨hB.mono_right (fun e he => mem_biUnion.mpr ⟨i,hi,he⟩),
      hroot.mono (fun e he => mem_union_right _ (mem_union_left _ he)) (hW (f i) (hfW i hi))⟩
  obtain ⟨Db,hDb⟩ := hbank A hAm hAp
  obtain ⟨Dh,hDh⟩ := activate_hard_catalogue_with_bank m h A hAm J (triEdges ∘ f) terminal
    P (Qh.biUnion triEdges) hAE (hAd hOrd.2.1) hJ hJSep hJa hDb hBSep
  change IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (Hard ∪ Qh.biUnion triEdges) Dh at hDh
  have hQsW := biUnion_subset_biUnion_of_subset_left triEdges (hQs.trans hSoftW)
  have hQhW := biUnion_subset_biUnion_of_subset_left triEdges (show Qh ⊆ W from (filter_subset _ _).trans hQ)
  have hsplit : Disjoint (Soft.biUnion S ∪ Qs.biUnion triEdges) (Hard ∪ Qh.biUnion triEdges) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hSH,
      hroot.mono (fun _ he => mem_union_left _ he) hQhW⟩,
      disjoint_union_right.mpr ⟨(hroot.mono (fun _ he => mem_union_right _ he) hQsW).symm,hqdis⟩⟩
  refine ⟨Ds ∪ Dh,?_⟩
  have hlump : (Soft.biUnion S ∪ Qs.biUnion triEdges) ∪ (Hard ∪ Qh.biUnion triEdges) =
      (O ∪ Soft.biUnion S ∪ Hard) ∪ R := by
    calc
      _ = (Qs.biUnion triEdges ∪ Qh.biUnion triEdges) ∪ (Soft.biUnion S ∪ Hard) := by ac_rfl
      _ = _ := by rw [hqpart]; ac_rfl
  exact hlump ▸ hDs.union hDh hsplit

end
end DLP.Round14

#print axioms DLP.Round14.mixed_catalogue_reserve_modes
