module

public import R14CataloguePlacement
public import R14BankPairBudget

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle IntegralAudit

noncomputable section
open Classical

/-- Place all the bank pairs indexed by the fixed cell geometry using
the existing dense pair placement theorem and the R14 degree ledger. -/
theorem place_indexed_bank_pairs {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 100000 ≤ C.order)
    (m h : ℕ) (terminal face : ℕ → Finset V)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d Rt Ri K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hT : ∀ w, ((bankTerminalSlots m h).filter (fun i => w ∈ terminal i)).card ≤ Rt)
    (hI : ∀ w, ((Ico 1 (bankLength m h)).filter (fun i => w ∈ face i)).card ≤ Ri)
    (hcap : 360*bankLength m h ≤ K*B)
    (hsmall : (B : ℝ)+d+60*(3*Rt+6*Ri+K)+54 ≤ C.order/10^9) :
    let root (i : ℕ) : Fin 3 → Finset V := ![terminal i,face i,face (i+1)]
    (∀ i ∈ range (bankLength m h), ∀ j ∈ bankCellSlots m h i, root i j ∈ hardLayer C 2) →
    (∀ i ∈ range (bankLength m h),
      (bankCellSlots m h i : Set (Fin 3)).PairwiseDisjoint (triEdges ∘ root i)) →
    ∃ J : (ℕ × Finset (Fin 3)) → Finset (Sym2 V),
      (∀ i ∈ range (bankLength m h), ∀ U ∈ (bankCellSlots m h i).powersetCard 2,
        (J (i,U)).card ≤ 60 ∧ Disjoint (J (i,U)) D.edgeFinset ∧
          IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (J (i,U)) (U.biUnion (triEdges ∘ root i))) ∧
      (bankPairIndices m h : Set (ℕ × Finset (Fin 3))).PairwiseDisjoint J ∧
      ∀ w, ((protectEdges D ((bankPairIndices m h).biUnion J)).neighborFinset w).card ≤
        d+60*(3*Rt+6*Ri+K) := by
  intro root hroot hdis
  let W := bankPairIndices m h
  have hmem (i : ℕ) (U : Finset (Fin 3)) :
      (i,U) ∈ W ↔ i ∈ range (bankLength m h) ∧ U ∈ (bankCellSlots m h i).powersetCard 2 := by
    change _ ∈ (range (bankLength m h)).biUnion _ ↔ _
    constructor
    · intro hW
      obtain ⟨j,hj,hW⟩ := mem_biUnion.mp hW
      obtain ⟨T,hT,hEq⟩ := mem_image.mp hW
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hEq
      exact ⟨hj,hT⟩
    · rintro ⟨hi,hU⟩
      exact mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hU⟩
  have hp (k : ℕ × Finset (Fin 3)) (hk : k ∈ W) :
      ∃ a b : Fin 3, a ≠ b ∧ k.2 = {a,b} :=
    card_eq_two.mp (mem_powersetCard.mp ((hmem k.1 k.2).mp hk).2).2
  choose! a b hab hpair using hp
  let F (k : ℕ × Finset (Fin 3)) := root k.1 (a k)
  let G (k : ℕ × Finset (Fin 3)) := root k.1 (b k)
  have hFG (k) (hk : k ∈ W) :
      F k ∈ hardLayer C 2 ∧ G k ∈ hardLayer C 2 ∧ Disjoint (triEdges (F k)) (triEdges (G k)) := by
    obtain ⟨hi,hU⟩ := (hmem k.1 k.2).mp hk
    have hsub := (mem_powersetCard.mp hU).1
    have ha : a k ∈ bankCellSlots m h k.1 := hsub (by rw [hpair k hk]; simp)
    have hb : b k ∈ bankCellSlots m h k.1 := hsub (by rw [hpair k hk]; simp)
    exact ⟨hroot _ hi _ ha,hroot _ hi _ hb,hdis _ hi ha hb (hab k hk)⟩
  have hR (w : V) : (W.filter (fun k => w ∈ F k ∪ G k)).card ≤ 3*Rt+6*Ri := by
    have hs : W.filter (fun k => w ∈ F k ∪ G k) ⊆
        W.filter (fun k => ∃ j ∈ k.2, w ∈ root k.1 j) := by
      intro k hk
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      apply mem_filter.mpr
      refine ⟨hk,?_⟩
      rw [hpair k hk]
      rcases mem_union.mp hk' with he | he
      · exact ⟨a k,by simp,he⟩
      · exact ⟨b k,by simp,he⟩
    exact (card_le_card hs).trans ((bank_pair_vertex_budget m h terminal face w).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 3 (hT w)) (Nat.mul_le_mul_left 6 (hI w))))
  have hc : 120*W.card ≤ K*B := by
    have hc := bank_pair_count m h
    change W.card ≤ 3*bankLength m h at hc
    omega
  obtain ⟨J,hJ,hsep,hdeg⟩ := place_bank_pairs C hd h₁ h₂ hreg hn W F G hFG
    D d (3*Rt+6*Ri) K B hK hD hR hc (by push_cast; exact hsmall)
  refine ⟨J,?_,hsep,hdeg⟩
  intro i hi U hU
  have hk := (hmem i U).mpr ⟨hi,hU⟩
  have hLocal := hJ (i,U) hk
  have heq : U.biUnion (triEdges ∘ root i) =
      (triEdges ∘ root i) (a (i,U)) ∪ (triEdges ∘ root i) (b (i,U)) :=
    calc
      _ = ({a (i,U),b (i,U)} : Finset (Fin 3)).biUnion (triEdges ∘ root i) :=
        congrArg (fun T => T.biUnion (triEdges ∘ root i)) (hpair _ hk)
      _ = _ := by rw [biUnion_insert,singleton_biUnion]
  rw [heq]
  exact hLocal

end
end DLP.Round14

#print axioms DLP.Round14.place_indexed_bank_pairs
