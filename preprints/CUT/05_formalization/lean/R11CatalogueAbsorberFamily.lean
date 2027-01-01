module

public import R11AbsorberDegreeLedger
public import R11CycleAbsorberAvoidance

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type} {I : Type*} [Fintype V]

set_option maxHeartbeats 2700000 in
/-- Jointly place ordinary catalogue absorbers with a cap on new
vertex roles. The fixed protected graph can contain all expanded
roots and every untouched reserve edge. -/
theorem place_catalogue_absorber_family (C : Complex V) {d₁ : ℝ}
    (hN : 0 < C.order) (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (s : Finset I) (n : I → ℕ) (L : ∀ i, Fin (n i) ↪ V)
    (hn : ∀ i ∈ s, n i = 3 ∨ n i = 6 ∨ n i = 9 ∨ n i = 12)
    (hadj : ∀ i ∈ s, ∀ j, C.graph.Adj (L i j) (L i (finRotate (n i) j)))
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (s.filter (fun i => w ∈ univ.image (L i))).card ≤ R)
    (hcap : 45*s.card ≤ K*B)
    (hspace : (B : ℝ)+57+4*(d+144*(R+K)) ≤ (1-4*d₁)*C.order) :
    let root (i : I) := univ.image (L i)
    let P (i : I) := univ.image (fun j => s(L i j,L i (finRotate (n i) j)))
    ∃ A : I → Finset (Sym2 V), ∃ aux : I → Finset V,
      (∀ i ∈ s, (A i).card ≤ 144 ∧ (aux i).card ≤ 45 ∧ Disjoint (A i) D.edgeFinset ∧
        IsAbsorber (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C)) (A i) (P i) ∧
        (∀ e ∈ A i, ∀ v ∈ e, v ∈ root i ∪ aux i)) ∧
      (↑s : Set I).PairwiseDisjoint A ∧
      ∀ w, (s.filter (fun i => w ∈ aux i)).card ≤ K := by
  intro root P
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,fun _ => ∅,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    have hR₀ w : (s.filter (fun i => w ∈ root i)).card ≤ R :=
      (card_le_card (filter_subset_filter _ (subset_insert _ _))).trans (hR w)
    have hcap₀ : 45*s.card ≤ K*B := by rw [card_insert_of_notMem hi] at hcap; omega
    obtain ⟨A,aux,hA,hdis,hquota⟩ := ih (fun j hj => hn j (mem_insert_of_mem hj))
      (fun j hj => hadj j (mem_insert_of_mem hj)) hR₀ hcap₀
    let cap := (univ : Finset V).filter (fun w => K ≤ (s.filter (fun j => w ∈ aux j)).card)
    have hcapB : cap.card ≤ B := by
      exact Nat.le_of_mul_le_mul_left ((absorber_auxiliary_cap s aux K 45 (fun j hj => (hA j hj).2.1)).trans hcap₀) hK
    let S := cap ∪ root i
    have hni := hn i (mem_insert_self _ _)
    have hni' : n i ≤ 12 := by omega
    have hs : S.card ≤ B+12 :=
      (card_union_le _ _).trans (Nat.add_le_add hcapB (card_image_le.trans (by simpa using hni')))
    have hs' : (S.card : ℝ) ≤ B+12 := by exact_mod_cast hs
    let used := Round14.protectEdges D (s.biUnion A)
    have hused w : (used.neighborFinset w).card ≤ d+144*(R+K) :=
      (protected_absorber_degree D s A root aux 144 w (fun j hj => (hA j hj).1)
        (fun j hj => (hA j hj).2.2.2.2)).trans
        (Nat.add_le_add (hD w) (Nat.mul_le_mul_left _ (Nat.add_le_add (hR₀ w) (hquota w))))
    have hN' : 0 < C.order := hN
    obtain ⟨J,hJ,hJsep,hJabs,W,hSW,hW,hWv,_,hroot⟩ := ordinary_catalogue_absorber_avoiding C hN' hd hni (L i)
      (hadj i (mem_insert_self _ _)) S (fun j => mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩))
      used (d+144*(R+K)) hused (by push_cast; linarith)
    have hloops : ∀ e ∈ s.biUnion A, ¬e.IsDiag := by
      intro e he
      obtain ⟨j,hj,he'⟩ := mem_biUnion.mp he
      exact Round14.absorber_edges_no_loops (hA j hj).2.2.2.1 e he'
    obtain ⟨hJD,hJA⟩ := Round14.protectEdges_disjoint D _ J hloops hJsep
    let U := W \ S
    have hU : U.card ≤ 45 := by
      dsimp only [U]
      rw [card_sdiff_of_subset hSW]
      omega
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
        refine ⟨hJ.trans (by omega),hU,hJD,hJabs,?_⟩
        intro e he v hv
        by_cases hvS : v ∈ S
        · obtain ⟨j,rfl⟩ := hroot e he v hv hvS
          exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hWv e he v hv,hvS⟩)
      · rw [hA' j hj,hU' j hj]
        exact hA j hj
    · intro j hj l hl hne
      have hadd j (hj : j ∈ s) : Disjoint J (A j) := hJA.mono_right (fun e he => mem_biUnion.mpr ⟨j,hj,he⟩)
      by_cases hji : j = i
      · subst j
        have hs := (mem_insert.mp hl).resolve_left hne.symm
        change Disjoint (A' i) (A' l)
        rw [hAi,hA' l hs]
        exact hadd l hs
      · have hjS := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l
          change Disjoint (A' j) (A' i)
          rw [hA' j hjS,hAi]
          exact (hadd j hjS).symm
        · have hlS := (mem_insert.mp hl).resolve_left hli
          change Disjoint (A' j) (A' l)
          rw [hA' j hjS,hA' l hlS]
          exact hdis hjS hlS hne
    · intro w
      have hf : s.filter (fun j => w ∈ aux' j) = s.filter (fun j => w ∈ aux j) :=
        filter_congr (fun j hj => by rw [hU' j hj])
      rw [filter_insert,hUi,hf]
      by_cases hw : w ∈ U
      · have hnot : w ∉ cap := fun h => (mem_sdiff.mp hw).2 (mem_union_left _ h)
        have hq : (s.filter (fun j => w ∈ aux j)).card < K := by simpa [cap,not_le] using hnot
        rw [ite_eq_left hw,card_insert_of_notMem (fun h => hi (mem_filter.mp h).1)]
        omega
      · rw [ite_eq_right hw]
        exact hquota w

end
end DLP.Round11

#print axioms DLP.Round11.place_catalogue_absorber_family
