module

public import R14SequentialCataloguePlacement
public import R14SequentialBankPlacement
public import R14MixedCatalogueModes

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round11 IntegralAudit

noncomputable section
open Classical

/-- Assemble R14 §7 from a fixed ordinary selector and the placement
budgets. Every residue uses the same reserve edges. -/
theorem installed_reserve_of_fixed_catalogue {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 100000 ≤ C.order) (hhard : (hardLayer C 4).Nonempty)
    (W : Finset (Finset V)) (hW : W ⊆ C.graph.cliqueFinset 3)
    (X O : Finset (Sym2 V)) (hOX : Disjoint O X)
    (h : ℕ) (hh : h ≤ (W.filter (fun T => T ∈ hardLayer C 4)).card)
    (hselect : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
        (TypedEncoding.types (ordinaryComplex C)) (O ∪ R) Q ∧
          decompositionParity (hardMark C) Q = (h : ZMod 2))
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hXD : X ⊆ D.edgeFinset) (hOD : O ⊆ D.edgeFinset) (hWD : W.biUnion triEdges ⊆ D.edgeFinset)
    (hR : ∀ w, (W.filter (fun T => w ∈ T)).card ≤ R)
    (hcap : 72*W.card ≤ K*B)
    (hcapBank : 360*bankLength (W.filter (fun T => T ∈ hardLayer C 4)).card h ≤ K*B)
    (hsmall : (B : ℝ)+d+45*(R+K)+36 ≤ C.order/10^9) :
    let dc := d+45*(R+K)
    let df := dc+3*K
    (B : ℝ)+df+60*(3*df+6*df+K)+54 ≤ C.order/10^9 →
    ∃ A : Finset (Sym2 V), Disjoint A X ∧ A ⊆ edges (TypedEncoding.host C) ∧
      (∀ w, ((X ∪ A).filter (fun e => w ∈ e)).card ≤ df+60*(3*df+6*df+K)) ∧
      ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
        ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F := by
  intro dc df hsmallBank
  let Soft := W.filter (fun T => T ∉ hardLayer C 4)
  let Hard := W.filter (fun T => T ∈ hardLayer C 4)
  let m := Hard.card
  obtain ⟨f,hf,hfinj⟩ := hard_catalogue_numbering Hard ∅
  have hfi : (range m).image f = W.filter (fun T => T ∈ hardLayer C 4) := by
    have hinst : (fun a b : Finset V => Classical.propDecidable (a = b)) =
        (fun a b : Finset V => a.decidableEq b) := Subsingleton.elim _ _
    change @Finset.image ℕ (Finset V) (fun a b => Classical.propDecidable (a = b)) f (range m) = Hard at hf
    rw [hinst] at hf
    exact hf
  obtain ⟨S,J,old,hS,hSa,hJ,hJa,hPsPh,hcatAvoid,hcatLoop,hcatDegree⟩ :=
    place_catalogue_in_protected_graph C hd h₂ hreg (by linarith) W hW m f hfi hfinj D d R K B hK hD hR hcap hsmall
  let Ps := Soft.biUnion S
  let Ph := (range m).biUnion (fun i => J i ∪ triEdges (old i))
  let Dc := protectEdges D (Ps ∪ Ph)
  have hDc := protectEdges_edgeFinset_eq D (Ps ∪ Ph) hcatLoop
  have hPreserve (e : Sym2 V) (he : e ∈ D.edgeSet) : e ∈ Dc.edgeFinset := by
    change e ∈ (protectEdges D (Ps ∪ Ph)).edgeFinset
    rw [hDc]
    apply mem_union_left
    letI : DecidableRel D.Adj := fun a b => Classical.propDecidable (D.Adj a b)
    exact mem_edgeFinset.mpr he
  have hPhSub (i : ℕ) (hi : i ∈ range m) : J i ∪ triEdges (old i) ⊆ Ph :=
    fun _ he => mem_biUnion.mpr ⟨i,hi,he⟩
  have hold (i : ℕ) (hi : i ∈ range m) : old i ∈ hardLayer C 2 ∧ triEdges (old i) ⊆ Dc.edgeFinset := by
    refine ⟨(hJa i hi).1,?_⟩
    intro e he
    change e ∈ (protectEdges D (Ps ∪ Ph)).edgeFinset
    rw [hDc]
    exact mem_union_right _ (mem_union_right _ (hPhSub i hi (mem_union_right _ he)))
  have holdDis : (range m : Set ℕ).PairwiseDisjoint (triEdges ∘ old) := by
    intro i hi j hj hij
    exact (hJ hi hj hij).mono (subset_union_right) (subset_union_right)
  obtain ⟨t,P,ht,htAvoid,htLoop,htDegree,htModes⟩ := place_bank_after_catalogue C hd h₁ h₂ hreg hn hhard
    m h hh old Dc dc K B hK hcatDegree hold holdDis hcapBank (by dsimp only [df] at hsmallBank; push_cast at hsmallBank; exact hsmallBank)
  let B₀ := P ∪ (if (m-h)%2 = 1 then triEdges (t m) else ∅)
  have hB := protectEdges_disjoint D (Ps ∪ Ph) B₀ hcatLoop htAvoid
  have hPh : (range m).biUnion (fun i => J i ∪ triEdges (t i)) = Ph :=
    biUnion_congr rfl (fun i hi => by simp only [ht i hi])
  have htJ : (range m : Set ℕ).PairwiseDisjoint (fun i => J i ∪ triEdges (t i)) := by
    intro i hi j hj hij
    change Disjoint (J i ∪ triEdges (t i)) (J j ∪ triEdges (t j))
    rw [ht i hi,ht j hj]
    exact hJ hi hj hij
  have hSoftHard : Disjoint Ps (B₀ ∪ Ph) :=
    disjoint_union_right.mpr ⟨(hB.2.mono_right subset_union_left).symm,hPsPh⟩
  have hAllAvoid : Disjoint (Ps ∪ (B₀ ∪ Ph)) D.edgeFinset := by
    rw [show Ps ∪ (B₀ ∪ Ph) = (Ps ∪ Ph) ∪ B₀ by ac_rfl]
    exact disjoint_union_left.mpr ⟨hcatAvoid,hB.1⟩
  let A := O ∪ Ps ∪ (B₀ ∪ Ph)
  have hmode : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F := by
    have h := mixed_catalogue_reserve_modes C W X O P m h f hfi hfinj S J (triEdges ∘ t) hselect htModes
    have hout := h hS hSa htJ (fun i hi => by simpa only [Function.comp_apply,ht i hi] using (hJa i hi).2)
      (by
        change Disjoint B₀ ((range m).biUnion (fun i => J i ∪ triEdges (t i)))
        rw [hPh]
        exact hB.2.mono_right subset_union_right)
      (by simpa only [Function.comp_apply,hPh] using hSoftHard)
      (by simpa only [Function.comp_apply,hPh] using hAllAvoid.mono_right hWD)
    simpa only [Function.comp_apply,hPh,A] using hout
  have hAX : Disjoint A X := by
    change Disjoint (O ∪ Ps ∪ (B₀ ∪ Ph)) X
    rw [union_assoc]
    exact disjoint_union_left.mpr ⟨hOX,hAllAvoid.mono_right hXD⟩
  have hA : A ⊆ edges (TypedEncoding.host C) := by
    obtain ⟨F,hF⟩ := hmode ∅ (empty_subset _) (isPhysical_empty _ _)
    intro e he
    obtain ⟨T,hT,heT⟩ := hF.exists_mem (mem_union_left _ he)
    exact triEdges_subset_edges (hF.1 T hT) heT
  let Df := protectEdges Dc B₀
  have hFinalEdges := protectEdges_edgeFinset_eq Dc B₀ htLoop
  have hFinal : X ∪ A ⊆ Df.edgeFinset := by
    intro e he
    change e ∈ (protectEdges Dc B₀).edgeFinset
    rw [hFinalEdges]
    have hmem : e ∈ D.edgeSet ∨ e ∈ Ps ∪ Ph ∨ e ∈ B₀ := by
      simp only [A,mem_union] at he
      rcases he with he | ((he | he) | he | he)
      · exact Or.inl (mem_edgeFinset.mp (hXD he))
      · exact Or.inl (mem_edgeFinset.mp (hOD he))
      · exact Or.inr (Or.inl (mem_union_left _ he))
      · exact Or.inr (Or.inr he)
      · exact Or.inr (Or.inl (mem_union_right _ he))
    rcases hmem with he | he | he
    · exact mem_union_left _ (hPreserve e he)
    · apply mem_union_left
      change e ∈ (protectEdges D (Ps ∪ Ph)).edgeFinset
      rw [hDc]
      exact mem_union_right _ he
    · exact mem_union_right _ he
  refine ⟨A,hAX,hA,?_,hmode⟩
  intro w
  exact (card_le_card (filter_subset_filter _ hFinal)).trans
    ((protected_incidence_count Df w).le.trans (htDegree w))

end
end DLP.Round14

#print axioms DLP.Round14.installed_reserve_of_fixed_catalogue
