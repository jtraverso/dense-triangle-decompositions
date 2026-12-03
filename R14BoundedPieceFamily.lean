module

public import R11AbsorberDegreeLedger

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph Round11

noncomputable section
open Classical

set_option maxHeartbeats 2700000 in
/-- Install bounded pieces while protecting all earlier edges. Only
the prescribed roots may use capped vertices. The local piece
predicate can encode either a single mode or several decompositions. -/
theorem place_bounded_piece_family {V I : Type*} [Fintype V]
    (W : Finset I) (root : I → Finset V) (P : I → Finset (Sym2 V) → Prop)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B c : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (W.filter (fun i => w ∈ root i)).card ≤ R)
    (hcap : (2*c)*W.card ≤ K*B)
    (hplace : ∀ i ∈ W, ∀ (used : SimpleGraph V) [DecidableRel used.Adj] (S : Finset V),
      (∀ w, (used.neighborFinset w).card ≤ d+c*(R+K)) → S.card ≤ B →
      ∃ J : Finset (Sym2 V), J.card ≤ c ∧ Disjoint J used.edgeFinset ∧ P i J ∧
        (∀ e ∈ J, ¬e.IsDiag) ∧ (∀ e ∈ J, ∀ w ∈ e, w ∈ root i ∨ w ∉ S)) :
    ∃ A : I → Finset (Sym2 V),
      (∀ i ∈ W, (A i).card ≤ c ∧ Disjoint (A i) D.edgeFinset ∧ P i (A i)) ∧
      (W : Set I).PairwiseDisjoint A ∧
      ∀ w, ((protectEdges D (W.biUnion A)).neighborFinset w).card ≤ d+c*(R+K) := by
  have hmain (s : Finset I) (hs : s ⊆ W) : ∃ A : I → Finset (Sym2 V), ∃ aux : I → Finset V,
      (∀ i ∈ s, (A i).card ≤ c ∧ Disjoint (A i) D.edgeFinset ∧ P i (A i) ∧
        (∀ e ∈ A i, ¬e.IsDiag) ∧ (aux i).card ≤ 2*c ∧ (∀ e ∈ A i, ∀ w ∈ e, w ∈ root i ∪ aux i)) ∧
      (s : Set I).PairwiseDisjoint A ∧ ∀ w, (s.filter (fun i => w ∈ aux i)).card ≤ K := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅,fun _ => ∅,by simp,by simp,by simp⟩
    | @insert i s hi ih =>
      have hs' : s ⊆ W := (subset_insert _ _).trans hs
      obtain ⟨A,aux,hA,hdis,hquota⟩ := ih hs'
      let S := (univ : Finset V).filter (fun w => K ≤ (s.filter fun j => w ∈ aux j).card)
      have hS : S.card ≤ B := by
        refine Nat.le_of_mul_le_mul_left ((absorber_auxiliary_cap s aux K (2*c)
          (fun j hj => (hA j hj).2.2.2.2.1)).trans ?_) hK
        exact (Nat.mul_le_mul_left _ (card_le_card hs')).trans hcap
      let used := protectEdges D (s.biUnion A)
      have hused w : (used.neighborFinset w).card ≤ d+c*(R+K) :=
        (protected_absorber_degree D s A root aux c w (fun j hj => (hA j hj).1)
          (fun j hj => (hA j hj).2.2.2.2.2)).trans (Nat.add_le_add (hD w)
            (Nat.mul_le_mul_left _ (Nat.add_le_add ((card_le_card (filter_subset_filter _ hs')).trans (hR w)) (hquota w))))
      obtain ⟨J,hJ,hsep,hP,hloops,hJV⟩ := hplace i (hs (mem_insert_self _ _)) used S hused hS
      have hloop : ∀ e ∈ s.biUnion A, ¬e.IsDiag := by
        intro e he
        obtain ⟨j,hj,he⟩ := mem_biUnion.mp he
        exact (hA j hj).2.2.2.1 e he
      obtain ⟨hJD,hJA⟩ := protectEdges_disjoint D _ J hloop hsep
      let U := (J.biUnion Sym2.toFinset) \ root i
      have hU : U.card ≤ 2*c := (card_le_card sdiff_subset).trans
        ((card_biUnion_le_card_mul J Sym2.toFinset 2 (fun e _ => by
          induction e using Sym2.ind
          rw [Sym2.toFinset_mk_eq]
          exact (card_insert_le _ _).trans (by simp))).trans (by omega))
      have hUS : Disjoint U S := by
        apply Finset.disjoint_left.mpr
        intro w hw hS
        obtain ⟨e,he,hwe⟩ := mem_biUnion.mp (mem_sdiff.mp hw).1
        exact (hJV e he w (by simpa using hwe)).elim (mem_sdiff.mp hw).2 (fun h => h hS)
      let A' := Function.update A i J
      let aux' := Function.update aux i U
      have hAi : A' i = J := Function.update_self _ _ _
      have hUi : aux' i = U := Function.update_self _ _ _
      have hA' j (hj : j ∈ s) : A' j = A j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
      have hU' j (hj : j ∈ s) : aux' j = aux j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
      refine ⟨A',aux',?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · rw [hAi,hUi]
          refine ⟨hJ,hJD,hP,hloops,hU,?_⟩
          intro e he w hw
          by_cases h : w ∈ root j
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,he,by simpa using hw⟩,h⟩)
        · rw [hA' j hj,hU' j hj]; exact hA j hj
      · intro j hj k hk hne
        change Disjoint (A' j) (A' k)
        have hadd j (hj : j ∈ s) : Disjoint J (A j) := hJA.mono_right (fun e he => mem_biUnion.mpr ⟨j,hj,he⟩)
        rcases mem_insert.mp hj with rfl | hjS
        · have hk := (mem_insert.mp hk).resolve_left hne.symm
          rw [hAi,hA' k hk]; exact hadd k hk
        · rcases mem_insert.mp hk with rfl | hkS
          · rw [hA' j hjS,hAi]; exact (hadd j hjS).symm
          · rw [hA' j hjS,hA' k hkS]; exact hdis hjS hkS hne
      · intro w
        have hf : s.filter (fun j => w ∈ aux' j) = s.filter (fun j => w ∈ aux j) :=
          filter_congr (fun j hj => by rw [hU' j hj])
        rw [filter_insert,hUi,hf]
        by_cases hw : w ∈ U
        · have hnot := Finset.disjoint_left.mp hUS hw
          have hq : (s.filter (fun j => w ∈ aux j)).card < K := by simpa [S,not_le] using hnot
          rw [ite_eq_left hw,card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
          omega
        · rw [ite_eq_right hw]; exact hquota w
  obtain ⟨A,aux,hA,hdis,hquota⟩ := hmain W Subset.rfl
  refine ⟨A,fun i hi => ⟨(hA i hi).1,(hA i hi).2.1,(hA i hi).2.2.1⟩,hdis,?_⟩
  intro w
  exact (protected_absorber_degree D W A root aux c w (fun j hj => (hA j hj).1)
    (fun j hj => (hA j hj).2.2.2.2.2)).trans (Nat.add_le_add (hD w)
      (Nat.mul_le_mul_left _ (Nat.add_le_add (hR w) (hquota w))))

end
end DLP.Round14

#print axioms DLP.Round14.place_bounded_piece_family
