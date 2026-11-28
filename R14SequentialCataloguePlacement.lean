module

public import R14ProtectedPlacementLedger
public import R14HardCatalogueNumbering

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

/-- Install the two catalogue families in the order of R14 §7. Each
hard terminal has the fixed numbering that the bank will use. -/
theorem place_catalogue_in_protected_graph {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (W : Finset (Finset V)) (hW : W ⊆ C.graph.cliqueFinset 3)
    (m : ℕ) (f : ℕ → Finset V)
    (hf : (range m).image f = W.filter (fun T => T ∈ hardLayer C 4))
    (hinj : Set.InjOn f (range m : Set ℕ))
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (W.filter (fun T => w ∈ T)).card ≤ R)
    (hcap : 72*W.card ≤ K*B) (hsmall : (B : ℝ)+d+45*(R+K)+36 ≤ C.order/10^9) :
    let Soft := W.filter (fun T => T ∉ hardLayer C 4)
    ∃ (S : Finset V → Finset (Sym2 V)) (J : ℕ → Finset (Sym2 V)) (terminal : ℕ → Finset V),
      let Ps := Soft.biUnion S
      let Ph := (range m).biUnion (fun i => J i ∪ triEdges (terminal i))
      (Soft : Set (Finset V)).PairwiseDisjoint S ∧
      (∀ T ∈ Soft, IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (S T) (triEdges T)) ∧
      (range m : Set ℕ).PairwiseDisjoint (fun i => J i ∪ triEdges (terminal i)) ∧
      (∀ i ∈ range m, terminal i ∈ hardLayer C 2 ∧
        IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (J i) (triEdges (f i) ∪ triEdges (terminal i))) ∧
      Disjoint Ps Ph ∧ Disjoint (Ps ∪ Ph) D.edgeFinset ∧
      (∀ e ∈ Ps ∪ Ph, ¬e.IsDiag) ∧
      ∀ w, ((protectEdges D (Ps ∪ Ph)).neighborFinset w).card ≤ d+45*(R+K) := by
  let Soft := W.filter (fun T => T ∉ hardLayer C 4)
  let Hard := W.filter (fun T => T ∈ hardLayer C 4)
  have hSoft : Soft ⊆ absorbableLayer C 4 := by
    intro T hT
    obtain ⟨hT,hNot⟩ := mem_filter.mp hT
    by_contra hS
    exact hNot (mem_sdiff.mpr ⟨hW hT,hS⟩)
  have hHard : Hard ⊆ hardLayer C 4 := fun _ hT => (mem_filter.mp hT).2
  have hfilter (U : Finset (Finset V)) (hU : U ⊆ W) (w : V) :
      (U.filter (fun T => w ∈ T)).card ≤ R :=
    (card_le_card (filter_subset_filter _ hU)).trans (hR w)
  have hcapS : 72*Soft.card ≤ K*B :=
    (Nat.mul_le_mul_left 72 (card_le_card (filter_subset _ _))).trans hcap
  have hcapH : 18*Hard.card ≤ K*B := by
    have hc : Hard.card ≤ W.card := card_le_card (filter_subset _ _)
    omega
  obtain ⟨S,hS,hSdis,hSdeg⟩ := place_soft_catalogue C (by linarith) Soft hSoft D d R K B hK hD
    (hfilter Soft (filter_subset _ _)) hcapS (by linarith)
  let Ps := Soft.biUnion S
  let Ds := protectEdges D Ps
  have hPsAvoid : Disjoint Ps D.edgeFinset :=
    (disjoint_biUnion_left _ _ _).mpr (fun i hi => (hS i hi).2.1)
  have hPsLoop (e : Sym2 V) (he : e ∈ Ps) : ¬e.IsDiag := by
    obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
    exact absorber_edges_no_loops (hS T hT).2.2 e he
  obtain ⟨P,hP,hPdis,hPdeg⟩ := place_hard_catalogue C hd h₂ hreg hn Hard hHard Ds
    (d+36*(R+K)) R K B hK hSdeg (hfilter Hard (filter_subset _ _)) hcapH (by push_cast; linarith)
  have hfH (i : ℕ) (hi : i ∈ range m) : f i ∈ Hard := by
    change f i ∈ W.filter (fun T => T ∈ hardLayer C 4)
    rw [← hf]
    exact mem_image_of_mem f hi
  have hPiece (i : ℕ) (hi : i ∈ range m) := (hP (f i) (hfH i hi)).2.2
  choose! terminal hterm J hEq hAbs using hPiece
  let Ph := (range m).biUnion (fun i => J i ∪ triEdges (terminal i))
  have heq : Ph = Hard.biUnion P := by
    calc
      _ = (range m).biUnion (fun i => P (f i)) := biUnion_congr rfl (fun i hi => (hEq i hi).symm)
      _ = ((range m).image f).biUnion P := image_biUnion.symm
      _ = _ := by rw [hf]
  have hPhAvoid : Disjoint Ph Ds.edgeFinset := by
    rw [heq]
    exact (disjoint_biUnion_left _ _ _).mpr (fun T hT => (hP T hT).2.1)
  have hsep := protectEdges_disjoint D Ps Ph hPsLoop hPhAvoid
  refine ⟨S,J,terminal,hSdis,fun T hT => (hS T hT).2.2,?_,
    fun i hi => ⟨hterm i hi,hAbs i hi⟩,hsep.2.symm,
    disjoint_union_left.mpr ⟨hPsAvoid,hsep.1⟩,?_,?_⟩
  · intro i hi j hj hij
    have hd := hPdis (hfH i hi) (hfH j hj) (fun hh => hij (hinj hi hj hh))
    change Disjoint (P (f i)) (P (f j)) at hd
    simpa only [hEq i hi,hEq j hj] using hd
  · intro e he
    rcases mem_union.mp he with he | he
    · exact hPsLoop e he
    · obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      exact (mem_union.mp he).elim (absorber_edges_no_loops (hAbs i hi) e) (triEdges_no_loops _ e)
  · intro w
    have hg := hPdeg w
    change ((protectEdges (protectEdges D Ps) (Hard.biUnion P)).neighborFinset w).card ≤ _ at hg
    rw [← heq,protectEdges_protectEdges] at hg
    exact hg.trans (by omega)

end
end DLP.Round14

#print axioms DLP.Round14.place_catalogue_in_protected_graph
