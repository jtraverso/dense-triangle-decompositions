module

public import R14BankFreshRoots
public import R14ProtectedPlacementLedger

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle IntegralAudit

noncomputable section
open Classical

theorem bank_terminal_slot_cases {m h i : ℕ} (hi : i ∈ bankTerminalSlots m h) :
    i < m ∨ (i = m ∧ (m-h)%2 = 1) := by
  rcases mem_union.mp hi with hi | hi
  · exact Or.inl (mem_range.mp hi)
  · by_cases hd : (m-h)%2 = 1
    · exact Or.inr ⟨by simpa [hd] using hi,hd⟩
    · simp [hd] at hi

theorem bank_fresh_slots_split (m h : ℕ) :
    bankFreshSlots m h = Ico 1 (bankLength m h) ∪ (if (m-h)%2 = 1 then {0} else ∅) := by
  ext j
  by_cases hd : (m-h)%2 = 1
  · have hn : 0 < bankLength m h :=
      (mem_Ico.mp (bank_dummy_in_fresh_slots m h hd)).2
    simp only [bankFreshSlots,hd,ite_true,mem_Ico,zero_le,true_and,mem_union,mem_singleton]
    omega
  · simp [bankFreshSlots,hd]

/-- Extend the placed hard terminals by the dummy and the interfaces.
All later bank pairs can protect and charge their roots in a single graph. -/
theorem place_bank_roots_after_catalogue {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (hhard : (hardLayer C 4).Nonempty)
    (m h : ℕ) (old : ℕ → Finset V) (D : SimpleGraph V) [DecidableRel D.Adj]
    (d K B : ℕ) (hK : 0 < K) (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hold : ∀ i ∈ range m, old i ∈ hardLayer C 2 ∧ triEdges (old i) ⊆ D.edgeFinset)
    (holdDis : (range m : Set ℕ).PairwiseDisjoint (triEdges ∘ old))
    (hcap : 6*bankLength m h ≤ K*B) (hsmall : (B : ℝ)+d+3*K ≤ C.order/10^9) :
    ∃ t v : ℕ → Finset V,
      let I := Ico 1 (bankLength m h)
      let F := I.biUnion (triEdges ∘ v) ∪ (if (m-h)%2 = 1 then triEdges (t m) else ∅)
      (∀ i ∈ range m, t i = old i) ∧
      (∀ i ∈ bankTerminalSlots m h, t i ∈ hardLayer C 2 ∧ triEdges (t i) ⊆ (protectEdges D F).edgeFinset) ∧
      (∀ i ∈ I, v i ∈ hardLayer C 2 ∧ triEdges (v i) ⊆ (protectEdges D F).edgeFinset) ∧
      (bankTerminalSlots m h : Set ℕ).PairwiseDisjoint (triEdges ∘ t) ∧
      (I : Set ℕ).PairwiseDisjoint (triEdges ∘ v) ∧
      (∀ i ∈ bankTerminalSlots m h, ∀ j ∈ I, Disjoint (triEdges (t i)) (triEdges (v j))) ∧
      Disjoint F D.edgeFinset ∧ (∀ e ∈ F, ¬e.IsDiag) ∧
      ∀ w, ((protectEdges D F).neighborFinset w).card ≤ d+3*K := by
  obtain ⟨v,hv,hvDis,hvDeg⟩ := place_bank_fresh_roots C hd h₂ hreg hn hhard m h D d K B hK hD hcap hsmall
  let t (i : ℕ) := if i < m then old i else v 0
  let I := Ico 1 (bankLength m h)
  let F := I.biUnion (triEdges ∘ v) ∪ (if (m-h)%2 = 1 then triEdges (t m) else ∅)
  have htOld (i : ℕ) (hi : i ∈ range m) : t i = old i := ite_eq_left (mem_range.mp hi)
  have htNew : t m = v 0 := ite_eq_right (Nat.lt_irrefl _)
  have hf : (bankFreshSlots m h).biUnion (triEdges ∘ v) = F := by
    rw [bank_fresh_slots_split,union_biUnion]
    by_cases hd : (m-h)%2 = 1 <;> simp [F,I,hd,htNew]
  have hfDis : Disjoint F D.edgeFinset := hf ▸ (disjoint_biUnion_left _ _ _).mpr (fun i hi => (hv i hi).2)
  have hfLoop (e : Sym2 V) (he : e ∈ F) : ¬e.IsDiag := by
    obtain ⟨i,_,he⟩ := mem_biUnion.mp (hf.symm ▸ he)
    exact triEdges_no_loops _ e he
  have hfEdges := protectEdges_edgeFinset_eq D F hfLoop
  have hfsub (i : ℕ) (hi : i ∈ bankFreshSlots m h) : triEdges (v i) ⊆ (protectEdges D F).edgeFinset := by
    rw [hfEdges,← hf]
    exact fun e he => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,he⟩)
  have hiSub : I ⊆ bankFreshSlots m h := bank_interfaces_in_fresh_slots m h
  have htDis (i : ℕ) (hi : i ∈ range m) (j : ℕ) (hj : j ∈ bankFreshSlots m h) :
      Disjoint (triEdges (old i)) (triEdges (v j)) :=
    ((hv j hj).2.mono_right (hold i hi).2).symm
  have hfDeg (w : V) : ((protectEdges D F).neighborFinset w).card ≤ d+3*K := by
    rw [← hf]
    exact hvDeg w
  refine ⟨t,v,htOld,?_,fun i hi => ⟨(hv i (hiSub hi)).1,hfsub i (hiSub hi)⟩,?_,
    hvDis.subset (fun j hj => hiSub hj),?_,hfDis,hfLoop,hfDeg⟩
  · intro i hi
    change t i ∈ hardLayer C 2 ∧ triEdges (t i) ⊆ (protectEdges D F).edgeFinset
    rcases bank_terminal_slot_cases hi with hi | ⟨eq,hh⟩
    · have hi := mem_range.mpr hi
      refine ⟨by simpa only [htOld i hi] using (hold i hi).1,?_⟩
      intro e he
      have heOld : e ∈ triEdges (old i) := by simpa only [htOld i hi] using he
      have heD : e ∈ D.edgeSet := mem_edgeFinset.mp ((hold i hi).2 heOld)
      rw [hfEdges]
      apply mem_union_left
      letI : DecidableRel D.Adj := fun a b => Classical.propDecidable (D.Adj a b)
      exact mem_edgeFinset.mpr heD
    · subst i
      have h0 := bank_dummy_in_fresh_slots m h hh
      refine ⟨by simpa only [htNew] using (hv 0 h0).1,?_⟩
      intro e he
      exact hfsub 0 h0 (by simpa only [htNew] using he)
  · intro i hi j hj hij
    rcases bank_terminal_slot_cases hi with hi | ⟨hi,hd⟩ <;>
      rcases bank_terminal_slot_cases hj with hj | ⟨hj,hd'⟩
    · have hi := mem_range.mpr hi
      have hj := mem_range.mpr hj
      change Disjoint (triEdges (t i)) (triEdges (t j))
      rw [htOld i hi,htOld j hj]
      exact holdDis hi hj hij
    · subst j
      have hi := mem_range.mpr hi
      change Disjoint (triEdges (t i)) (triEdges (t m))
      rw [htOld i hi,htNew]
      exact htDis i hi 0 (bank_dummy_in_fresh_slots m h hd')
    · subst i
      have hj := mem_range.mpr hj
      change Disjoint (triEdges (t m)) (triEdges (t j))
      rw [htNew,htOld j hj]
      exact (htDis j hj 0 (bank_dummy_in_fresh_slots m h hd)).symm
    · exact (hij (hi.trans hj.symm)).elim
  · intro i hi j hj
    rcases bank_terminal_slot_cases hi with hi | ⟨eq,hd⟩
    · have hi := mem_range.mpr hi
      rw [htOld i hi]
      exact htDis i hi j (hiSub hj)
    · subst i
      rw [htNew]
      have hj₁ := (mem_Ico.mp hj).1
      exact hvDis (bank_dummy_in_fresh_slots m h hd) (hiSub hj) (by omega)

end
end DLP.Round14

#print axioms DLP.Round14.bank_terminal_slot_cases
#print axioms DLP.Round14.bank_fresh_slots_split
#print axioms DLP.Round14.place_bank_roots_after_catalogue
