module

public import R14SequentialBankRoots
public import R14ProtectedBankModes
public import R14IndexedBankPlacement

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle IntegralAudit

noncomputable section
open Classical

/-- Install the whole bank after the hard catalogue terminals have
been protected. Its private edges are fixed for all later selectors. -/
theorem place_bank_after_catalogue {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 100000 ≤ C.order) (hhard : (hardLayer C 4).Nonempty)
    (m h : ℕ) (hh : h ≤ m) (old : ℕ → Finset V)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hold : ∀ i ∈ range m, old i ∈ hardLayer C 2 ∧ triEdges (old i) ⊆ D.edgeFinset)
    (holdDis : (range m : Set ℕ).PairwiseDisjoint (triEdges ∘ old))
    (hcap : 360*bankLength m h ≤ K*B)
    (hsmall : (B : ℝ)+(d+3*K)+60*(3*(d+3*K)+6*(d+3*K)+K)+54 ≤ C.order/10^9) :
    ∃ (t : ℕ → Finset V) (P : Finset (Sym2 V)),
      let B₀ := P ∪ (if (m-h)%2 = 1 then triEdges (t m) else ∅)
      (∀ i ∈ range m, t i = old i) ∧ Disjoint B₀ D.edgeFinset ∧
      (∀ e ∈ B₀, ¬e.IsDiag) ∧
      (∀ w, ((protectEdges D B₀).neighborFinset w).card ≤
        d+3*K+60*(3*(d+3*K)+6*(d+3*K)+K)) ∧
      ∀ Q ⊆ range m, Q.card % 2 = h % 2 →
        ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (P ∪ (bankRequests m h Q).biUnion (triEdges ∘ t)) F := by
  have hcap₀ : 6*bankLength m h ≤ K*B := by omega
  have hsmall₀ : (B : ℝ)+d+3*K ≤ C.order/10^9 := by
    have hK₀ : (0 : ℝ) ≤ K := by positivity
    have hd₀ : (0 : ℝ) ≤ d := by positivity
    linarith only [hsmall,hK₀,hd₀]
  obtain ⟨t,v,htOld,ht,hv,htDis,hvDis,hsep,hfreshDis,hfreshLoop,hfDeg⟩ :=
    place_bank_roots_after_catalogue C hd h₂ hreg (by linarith) hhard m h old D d K B hK hD hold holdDis hcap₀ hsmall₀
  let n := bankLength m h
  let I := Ico 1 n
  let T := bankTerminalSlots m h
  let E := I.biUnion (triEdges ∘ v) ∪ (if (m-h)%2 = 1 then triEdges (t m) else ∅)
  let Df := protectEdges D E
  have hcard (U : Finset V) (hU : U ∈ hardLayer C 2) : U.card = 3 :=
    (mem_cliqueFinset_iff.mp (mem_sdiff.mp hU).1).card_eq
  have htLoad (w : V) : (T.filter (fun i => w ∈ t i)).card ≤ d+3*K :=
    (disjoint_root_load_in_protected_graph Df T t
      (fun i hi => ⟨hcard _ (ht i hi).1,(ht i hi).2⟩) htDis w).trans (hfDeg w)
  have hvLoad (w : V) : (I.filter (fun i => w ∈ v i)).card ≤ d+3*K :=
    (disjoint_root_load_in_protected_graph Df I v
      (fun i hi => ⟨hcard _ (hv i hi).1,(hv i hi).2⟩) hvDis w).trans (hfDeg w)
  let S := bankCellSlots m h
  let R (i : ℕ) : Fin 3 → Finset V := ![t i,v i,v (i+1)]
  have hslot (i : ℕ) (j : Fin 3) (hj : j ∈ S i) :
      (j = 0 ∧ i ∈ T) ∨ (j = 1 ∧ 0 < i) ∨ (j = 2 ∧ i+1 < n) := by
    simpa only [S,T,n,bankCellSlots,mem_filter,mem_univ,true_and] using hj
  have hroot (i : ℕ) (hi : i ∈ range n) (j : Fin 3) (hj : j ∈ S i) :
      R i j ∈ hardLayer C 2 := by
    rcases hslot i j hj with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
    · exact (ht i he).1
    · exact (hv i (mem_Ico.mpr ⟨he,mem_range.mp hi⟩)).1
    · exact (hv (i+1) (mem_Ico.mpr ⟨by omega,he⟩)).1
  have hrootDis (i : ℕ) (hi : i ∈ range n) :
      (S i : Set (Fin 3)).PairwiseDisjoint (triEdges ∘ R i) := by
    intro j hj k hk hne
    have hi' := mem_range.mp hi
    rcases hslot i j hj with ⟨rfl,aj⟩ | ⟨rfl,aj⟩ | ⟨rfl,aj⟩ <;>
      rcases hslot i k hk with ⟨rfl,ak⟩ | ⟨rfl,ak⟩ | ⟨rfl,ak⟩
    · exact (hne rfl).elim
    · exact hsep i aj i (mem_Ico.mpr ⟨ak,hi'⟩)
    · exact hsep i aj (i+1) (mem_Ico.mpr ⟨by omega,ak⟩)
    · exact (hsep i ak i (mem_Ico.mpr ⟨aj,hi'⟩)).symm
    · exact (hne rfl).elim
    · exact hvDis (mem_Ico.mpr ⟨aj,hi'⟩) (mem_Ico.mpr ⟨by omega,ak⟩) (by omega)
    · exact (hsep i ak (i+1) (mem_Ico.mpr ⟨by omega,aj⟩)).symm
    · exact hvDis (mem_Ico.mpr ⟨by omega,aj⟩) (mem_Ico.mpr ⟨ak,hi'⟩) (by omega)
    · exact (hne rfl).elim
  obtain ⟨J,hJ,hJDis,hJdeg⟩ := place_indexed_bank_pairs C hd h₁ h₂ hreg hn m h t v Df
    (d+3*K) (d+3*K) (d+3*K) K B hK hfDeg htLoad hvLoad hcap (by push_cast; exact hsmall) hroot hrootDis
  let PJ := (bankPairIndices m h).biUnion J
  let P := PJ ∪ I.biUnion (triEdges ∘ v)
  have hparts (i : ℕ) (hi : i ∈ range n) (U : Finset (Fin 3)) (hU : U ∈ (S i).powersetCard 2) :
      (i,U) ∈ bankPairIndices m h :=
    mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hU⟩
  have hpairCases (a : ℕ × Finset (Fin 3)) (ha : a ∈ bankPairIndices m h) :
      a.1 ∈ range n ∧ a.2 ∈ (S a.1).powersetCard 2 := by
    obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
    obtain ⟨U,hU,rfl⟩ := mem_image.mp ha
    exact ⟨hi,hU⟩
  have hPJavoid : Disjoint PJ Df.edgeFinset :=
    (disjoint_biUnion_left _ _ _).mpr (fun a ha =>
      (hJ a.1 (hpairCases a ha).1 a.2 (hpairCases a ha).2).2.1)
  have hPJloop (e : Sym2 V) (he : e ∈ PJ) : ¬e.IsDiag := by
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    exact absorber_edges_no_loops (hJ a.1 (hpairCases a ha).1 a.2 (hpairCases a ha).2).2.2 e he
  have hbase : P ∪ (if (m-h)%2 = 1 then triEdges (t m) else ∅) = E ∪ PJ := by
    dsimp only [P,E]
    ac_rfl
  have hJbase : PJ = (range n).biUnion (fun i => ((S i).powersetCard 2).biUnion (fun U => J (i,U))) := by
    ext e
    simp only [PJ,mem_biUnion]
    constructor
    · rintro ⟨a,ha,he⟩
      obtain ⟨hi,hU⟩ := hpairCases a ha
      exact ⟨a.1,hi,a.2,hU,he⟩
    · rintro ⟨i,hi,U,hU,he⟩
      exact ⟨(i,U),hparts i hi U hU,he⟩
  have hmode := uniform_modes_of_protected_bank_pairs (H := TypedEncoding.host C)
    (types := TypedEncoding.types C) m h hh (triEdges ∘ t) (triEdges ∘ v) J Df.edgeFinset
    (fun i hi => (ht i hi).2) (fun i hi => (hv i hi).2) htDis hvDis hsep hJDis
    (fun i hi U hU => (hJ i hi U hU).2.1)
    (fun i hi U hU => by
      have heq : (triEdges ∘ R i) = ![(triEdges ∘ t) i,(triEdges ∘ v) i,(triEdges ∘ v) (i+1)] := by
        funext j
        fin_cases j <;> rfl
      change IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (J (i,U))
        (U.biUnion ![(triEdges ∘ t) i,(triEdges ∘ v) i,(triEdges ∘ v) (i+1)])
      rw [← heq]
      exact (hJ i hi U hU).2.2)
  have hAvoid := (protectEdges_disjoint D E PJ hfreshLoop hPJavoid).1
  refine ⟨t,P,htOld,?_,?_,?_,?_⟩
  · rw [hbase]
    exact disjoint_union_left.mpr ⟨hfreshDis,hAvoid⟩
  · intro e he
    rw [hbase] at he
    exact (mem_union.mp he).elim (hfreshLoop e) (hPJloop e)
  · intro w
    rw [hbase]
    have hdeg := hJdeg w
    change ((protectEdges (protectEdges D E) PJ).neighborFinset w).card ≤ _ at hdeg
    rw [protectEdges_protectEdges] at hdeg
    exact hdeg
  · intro Q hQ hQp
    obtain ⟨U,hU⟩ := hmode Q hQ hQp
    rw [← hJbase] at hU
    exact ⟨U,hU⟩

end
end DLP.Round14

#print axioms DLP.Round14.place_bank_after_catalogue
