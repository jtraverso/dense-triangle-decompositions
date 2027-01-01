module

public import R14D2Partner
public import R14TransformerChain

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

set_option maxHeartbeats 1600000 in
private theorem d2_pair_absorber_oriented (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 100000 ≤ C.order)
    (D : SimpleGraph V) [DecidableRel D.Adj] (S : Finset V) {d : ℕ}
    (hdeg : ∀ v, (D.neighborFinset v).card ≤ d)
    (hsmall : ((S.card+d+54 : ℕ) : ℝ) ≤ C.order/10^9)
    {a b c a' b' c' : V}
    (hF : ({a,b,c} : Finset V) ∈ hardLayer C 2)
    (hG : ({a',b',c'} : Finset V) ∈ hardLayer C 2)
    (hFG : Disjoint (triEdges {a,b,c}) (triEdges {a',b',c'}))
    (halign : a = a' ∨ Disjoint ({a,b,c} : Finset V) {a',b',c'}) :
    ∃ J : Finset (Sym2 V), J.card ≤ 60 ∧ Disjoint J D.edgeFinset ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J
        (triEdges {a,b,c} ∪ triEdges {a',b',c'}) ∧
      (∀ e ∈ J, ∀ v ∈ e, v ∈ ({a,b,c} : Finset V) ∪ {a',b',c'} ∨ v ∉ S) := by
  let F : Finset V := {a,b,c}
  let G : Finset V := {a',b',c'}
  let W := F ∪ G
  let E := triEdges F ∪ triEdges G
  have hFt := mem_cliqueFinset_iff.mp (mem_sdiff.mp hF).1
  have hGt := mem_cliqueFinset_iff.mp (mem_sdiff.mp hG).1
  have hW : W.card ≤ 19 :=
    (card_union_le F G).trans (by rw [hFt.card_eq,hGt.card_eq]; decide)
  have hE : E.card ≤ 6 :=
    (card_union_le (triEdges F) (triEdges G)).trans
      (by rw [card_triEdges_three hFt.card_eq,card_triEdges_three hGt.card_eq])
  have hEl (e : Sym2 V) (he : e ∈ E) : ¬e.IsDiag :=
    (mem_union.mp he).elim (triEdges_no_loops F e) (triEdges_no_loops G e)
  have hsmall₁ : ((S.card+(d+E.card) : ℕ) : ℝ) ≤ C.order/10^9 := by
    exact le_trans (by exact_mod_cast (show S.card+(d+E.card) ≤ S.card+d+54 by omega)) hsmall
  obtain ⟨y,z,hyW,hzW,hyS,hzS,hU,hUp,J,hJ,hJp,habs,hJv⟩ :=
    d2_choose_d1_partner C hd h₂ hreg (by linarith) (protectEdges D E) S W
      (protectEdges_degree_le D E hdeg) hsmall₁ hW hF subset_union_left
  let U : Finset V := {a,y,z}
  have hUt := mem_cliqueFinset_iff.mp (mem_sdiff.mp hU).1
  obtain ⟨hUD,hUe⟩ := protectEdges_disjoint D E (triEdges U) hEl hUp
  obtain ⟨hUF,hUG⟩ := disjoint_union_right.mp hUe
  obtain ⟨hJD,hJe⟩ := protectEdges_disjoint D E J hEl hJp
  let E' := E ∪ J
  have hE' : E'.card ≤ 12 := (card_union_le E J).trans (by omega)
  have hE'l (e : Sym2 V) (he : e ∈ E') : ¬e.IsDiag :=
    (mem_union.mp he).elim (hEl e) (absorber_edges_no_loops habs e)
  have hsmall₂ : ((S.card+(d+E'.card)+42 : ℕ) : ℝ) ≤ C.order/10^9 := by
    exact le_trans (by exact_mod_cast (show S.card+(d+E'.card)+42 ≤ S.card+d+54 by omega)) hsmall
  have hG₁ : G ∈ hardLayer C 1 :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp hG).1,fun h => (mem_sdiff.mp hG).2 (absorbableLayer_step C 1 h)⟩
  have hkeep (v : V) (hv : v ∈ U ∪ G) : v ∈ W ∨ v ∉ S := by
    rcases mem_union.mp hv with hv | hv
    · simp only [U,mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl (mem_union_left _ (by simp [F]))
      · exact Or.inr hyS
      · exact Or.inr hzS
    · exact Or.inl (mem_union_right _ hv)
  have hK : ∃ K : Finset (Sym2 V), K.card ≤ 51 ∧ Disjoint K (protectEdges D E').edgeFinset ∧
      IsTransformer (TypedEncoding.host C) (TypedEncoding.types C) K (triEdges U) (triEdges G) ∧
      (∀ e ∈ K, ∀ v ∈ e, v ∈ U ∪ G ∨ v ∉ S) := by
    rcases halign with heq | hdis
    · subst a'
      obtain ⟨hay,haz,hyz⟩ := is3Clique_triple_iff.mp hUt
      obtain ⟨hab,hac,hbc⟩ := is3Clique_triple_iff.mp hGt
      have hay' := hay.ne
      have haz' := haz.ne
      have hyz' := hyz.ne
      have hab' := hab.ne
      have hac' := hac.ne
      have hbc' := hbc.ne
      have hzW' : z ∉ W := fun h => hzW (mem_insert_of_mem h)
      have hnodup : [a,y,z,b',c'].Nodup := by
        simp only [W,F,G,mem_union,mem_insert,mem_singleton,not_or,ne_comm] at hyW hzW'
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
          List.nodup_nil,and_true,ne_comm] at hay' haz' hyz' hab' hac' hbc' ⊢
        tauto
      have hsmall' : ((S.card+(d+E'.card) : ℕ) : ℝ) ≤ C.order/10^9 := by
        exact le_trans (by exact_mod_cast (show S.card+(d+E'.card) ≤ S.card+(d+E'.card)+42 by omega)) hsmall₂
      obtain ⟨K,hc,hp,htr,hv⟩ := d1_shared_anchor_transformer C hd h₁ h₂ hreg hn
        (protectEdges D E') S (protectEdges_degree_le D E' hdeg) hsmall' hnodup hUt hGt
        (mem_sdiff.mp hU).2 (mem_sdiff.mp hG₁).2
      refine ⟨K,by omega,hp,htr,fun e he v hv' => (hv e he v hv').elim (fun h => Or.inl ?_) Or.inr⟩
      simp only [U,G,mem_union,mem_insert,mem_singleton] at h ⊢
      tauto
    · have hUV : Disjoint U G := by
        apply Finset.disjoint_left.mpr
        intro v hu hg
        simp only [U,mem_insert,mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdis (by simp) hg
        · exact hyW (mem_union_right _ hg)
        · exact hzW (mem_insert_of_mem (mem_union_right _ hg))
      exact d2_anchored_transport C hd h₁ h₂ hreg hn (protectEdges D E') S
        (protectEdges_degree_le D E' hdeg) hsmall₂ hF hG hU hG₁ hUV
  obtain ⟨K,hKc,hKp,htr,hKv⟩ := hK
  obtain ⟨hKD,hKe⟩ := protectEdges_disjoint D E' K hE'l hKp
  obtain ⟨hKe,hKJ⟩ := disjoint_union_right.mp hKe
  obtain ⟨hKF,_⟩ := disjoint_union_right.mp hKe
  obtain ⟨_,hJG⟩ := disjoint_union_right.mp hJe
  obtain ⟨hresult,hcard⟩ :=
    absorb_pair_via_transformer habs htr hKJ.symm hJG hKF hUF.symm hFG hUG
  refine ⟨J ∪ (K ∪ triEdges U),?_,disjoint_union_left.mpr
    ⟨hJD,disjoint_union_left.mpr ⟨hKD,hUD⟩⟩,hresult,?_⟩
  · rw [hcard,card_triEdges_three hUt.card_eq]
    omega
  · intro e he v hv
    rcases mem_union.mp he with he | he
    · exact (hJv e he v hv).elim (fun h => Or.inl (mem_union_left _ h)) Or.inr
    · rcases mem_union.mp he with he | he
      · exact (hKv e he v hv).elim (hkeep v) Or.inr
      · exact hkeep v (mem_union_left _ (mem_of_mem_triEdges he hv))

/-- R14.4: two edge-disjoint D₂ roots have a common absorber with at
most sixty private edges, respecting both existing protection and capping. -/
theorem d2_pair_absorber (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 100000 ≤ C.order)
    (D : SimpleGraph V) [DecidableRel D.Adj] (S : Finset V) {d : ℕ}
    (hdeg : ∀ v, (D.neighborFinset v).card ≤ d)
    (hsmall : ((S.card+d+54 : ℕ) : ℝ) ≤ C.order/10^9)
    {F G : Finset V} (hF : F ∈ hardLayer C 2) (hG : G ∈ hardLayer C 2)
    (hFG : Disjoint (triEdges F) (triEdges G)) :
    ∃ J : Finset (Sym2 V), J.card ≤ 60 ∧ Disjoint J D.edgeFinset ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J (triEdges F ∪ triEdges G) ∧
      (∀ e ∈ J, ∀ v ∈ e, v ∈ F ∪ G ∨ v ∉ S) := by
  have hFt := mem_cliqueFinset_iff.mp (mem_sdiff.mp hF).1
  have hGt := mem_cliqueFinset_iff.mp (mem_sdiff.mp hG).1
  have horient (T : Finset V) (hT : T.card = 3) (a : V) (ha : a ∈ T) :
      ∃ b c : V, T = {a,b,c} := by
    have hc : (T.erase a).card = 2 := by rw [card_erase_of_mem ha,hT]
    obtain ⟨b,c,_,hb⟩ := card_eq_two.mp hc
    exact ⟨b,c,by rw [← hb,insert_erase ha]⟩
  by_cases h : Disjoint F G
  · obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hFt.card_eq
    obtain ⟨a',b',c',_,_,_,rfl⟩ := card_eq_three.mp hGt.card_eq
    exact d2_pair_absorber_oriented C hd h₁ h₂ hreg hn D S hdeg hsmall hF hG hFG (Or.inr h)
  · obtain ⟨a,haF,haG⟩ := not_disjoint_iff.mp h
    obtain ⟨b,c,rfl⟩ := horient F hFt.card_eq a haF
    obtain ⟨b',c',rfl⟩ := horient G hGt.card_eq a haG
    exact d2_pair_absorber_oriented C hd h₁ h₂ hreg hn D S hdeg hsmall hF hG hFG (Or.inl rfl)

end
end DLP.Round14

#print axioms DLP.Round14.d2_pair_absorber
