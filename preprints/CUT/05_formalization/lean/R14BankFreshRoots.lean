module

public import R14CataloguePlacement
public import R14BankPairBudget

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle IntegralAudit

noncomputable section
open Classical

/-- The internal interfaces use their usual indices. If a dummy
terminal is required, allocate its triangle in the same batch at 0. -/
def bankFreshSlots (m h : ℕ) : Finset ℕ :=
  Ico (if (m-h)%2 = 1 then 0 else 1) (bankLength m h)

theorem bank_interfaces_in_fresh_slots (m h : ℕ) :
    Ico 1 (bankLength m h) ⊆ bankFreshSlots m h := by
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  exact mem_Ico.mpr ⟨by split_ifs <;> omega,hj₂⟩

theorem bank_dummy_in_fresh_slots (m h : ℕ) (hd : (m-h)%2 = 1) :
    0 ∈ bankFreshSlots m h := by
  apply mem_Ico.mpr
  have hp : 0 < bankLength m h := by dsimp [bankLength]; omega
  exact ⟨by simp [hd],hp⟩

/-- Install the bank's interfaces and optional dummy together. Their
roots avoid all already allocated catalogue and terminal edges. -/
theorem place_bank_fresh_roots {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (hhard : (hardLayer C 4).Nonempty)
    (m h : ℕ) (D : SimpleGraph V) [DecidableRel D.Adj] (d K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hcap : 6*bankLength m h ≤ K*B) (hsmall : (B : ℝ)+d+3*K ≤ C.order/10^9) :
    ∃ f : ℕ → Finset V,
      (∀ i ∈ bankFreshSlots m h, f i ∈ hardLayer C 2 ∧ Disjoint (triEdges (f i)) D.edgeFinset) ∧
      (bankFreshSlots m h : Set ℕ).PairwiseDisjoint (triEdges ∘ f) ∧
      ∀ w, ((protectEdges D ((bankFreshSlots m h).biUnion (triEdges ∘ f))).neighborFinset w).card ≤ d+3*K := by
  let W := bankFreshSlots m h
  have hsub : W ⊆ range (bankLength m h) :=
    fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  have hc : 6*W.card ≤ K*B := (Nat.mul_le_mul_left 6 ((card_le_card hsub).trans_eq (card_range _))).trans hcap
  obtain ⟨J,hJ,hJdis,hdeg⟩ := place_bank_interfaces C hd h₂ hreg hn hhard W D d K B hK hD hc hsmall
  choose! f hf he using fun i hi => (hJ i hi).2.2
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    exact ⟨hf i hi,he i hi ▸ (hJ i hi).2.1⟩
  · intro i hi j hj hij
    have hsep := hJdis hi hj hij
    change Disjoint (J i) (J j) at hsep
    rw [he i hi,he j hj] at hsep
    exact hsep
  · have heq : W.biUnion (triEdges ∘ f) = W.biUnion J := by
      apply biUnion_congr rfl
      intro i hi
      exact (he i hi).symm
    rw [heq]
    exact hdeg

end
end DLP.Round14

#print axioms DLP.Round14.bank_interfaces_in_fresh_slots
#print axioms DLP.Round14.bank_dummy_in_fresh_slots
#print axioms DLP.Round14.place_bank_fresh_roots
