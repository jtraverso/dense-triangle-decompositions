module

public import R14ProtectedGraph
public import R14D1Transformer
public import R14D2Connectors
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- The three transformer calls protect all root edges and every
previously chosen private edge. The extras before the last call are
at most twelve root edges plus two fifteen-edge transformers. -/
theorem protected_three_transformers (C : Complex V) (D : SimpleGraph V)
    [DecidableRel D.Adj] (A₀ A₁ A₂ A₃ : Finset V)
    (hcard : ∀ T ∈ [A₀,A₁,A₂,A₃], T.card = 3)
    (hsep : ([A₀,A₁,A₂,A₃].map triEdges).Pairwise Disjoint)
    (hQ : Disjoint (triEdges A₁) D.edgeFinset) (hR : Disjoint (triEdges A₂) D.edgeFinset)
    (good : V → Prop) (hgood : ∀ e ∈ triEdges A₁ ∪ triEdges A₂, ∀ v ∈ e, good v)
    (place : ∀ (i : Fin 3) (E : Finset (Sym2 V)), E.card ≤ 42 →
      ∃ J : Finset (Sym2 V), J.card = 15 ∧
        Disjoint J (protectEdges D E).edgeFinset ∧
        IsTransformer (TypedEncoding.host C) (TypedEncoding.types C) J
          (triEdges ([A₀,A₁,A₂,A₃].get i.castSucc))
          (triEdges ([A₀,A₁,A₂,A₃].get i.succ)) ∧
        (∀ e ∈ J, ∀ v ∈ e, good v)) :
    ∃ J : Finset (Sym2 V), J.card ≤ 51 ∧ Disjoint J D.edgeFinset ∧
      IsTransformer (TypedEncoding.host C) (TypedEncoding.types C) J
        (triEdges A₀) (triEdges A₃) ∧ (∀ e ∈ J, ∀ v ∈ e, good v) := by
  let P := triEdges A₀
  let Q := triEdges A₁
  let R := triEdges A₂
  let T := triEdges A₃
  let E := (P ∪ Q) ∪ (R ∪ T)
  have hP₃ : P.card = 3 := card_triEdges_three (hcard A₀ (by simp))
  have hQ₃ : Q.card = 3 := card_triEdges_three (hcard A₁ (by simp))
  have hR₃ : R.card = 3 := card_triEdges_three (hcard A₂ (by simp))
  have hT₃ : T.card = 3 := card_triEdges_three (hcard A₃ (by simp))
  have hE : E.card ≤ 12 := calc
    _ ≤ (P ∪ Q).card+(R ∪ T).card := card_union_le _ _
    _ ≤ (P.card+Q.card)+(R.card+T.card) :=
      add_le_add (card_union_le _ _) (card_union_le _ _)
    _ = _ := by rw [hP₃,hQ₃,hR₃,hT₃]
  have hEl (e : Sym2 V) (he : e ∈ E) : ¬e.IsDiag := by
    rcases mem_union.mp he with h | h
    · rcases mem_union.mp h with h | h
      · exact triEdges_no_loops _ e h
      · exact triEdges_no_loops _ e h
    · rcases mem_union.mp h with h | h
      · exact triEdges_no_loops _ e h
      · exact triEdges_no_loops _ e h
  obtain ⟨J₁,hc₁,hp₁,ht₁,hv₁⟩ := place 0 E (hE.trans (by decide))
  change IsTransformer _ _ J₁ P Q at ht₁
  obtain ⟨hd₁,he₁⟩ := protectEdges_disjoint D E J₁ hEl hp₁
  let E₂ := E ∪ J₁
  have hc₂' : E₂.card ≤ 27 := (card_union_le _ _).trans (by omega)
  have hE₂l (e : Sym2 V) (he : e ∈ E₂) : ¬e.IsDiag :=
    (mem_union.mp he).elim (hEl e) (transformer_edges_no_loops ht₁ e)
  obtain ⟨J₂,hc₂,hp₂,ht₂,hv₂⟩ := place 1 E₂ (hc₂'.trans (by decide))
  change IsTransformer _ _ J₂ Q R at ht₂
  obtain ⟨hd₂,he₂⟩ := protectEdges_disjoint D E₂ J₂ hE₂l hp₂
  obtain ⟨he₂,h21⟩ := disjoint_union_right.mp he₂
  let E₃ := E₂ ∪ J₂
  have hc₃' : E₃.card ≤ 42 := (card_union_le _ _).trans (by omega)
  have hE₃l (e : Sym2 V) (he : e ∈ E₃) : ¬e.IsDiag :=
    (mem_union.mp he).elim (hE₂l e) (transformer_edges_no_loops ht₂ e)
  obtain ⟨J₃,hc₃,hp₃,ht₃,hv₃⟩ := place 2 E₃ hc₃'
  change IsTransformer _ _ J₃ R T at ht₃
  obtain ⟨hd₃,he₃⟩ := protectEdges_disjoint D E₃ J₃ hE₃l hp₃
  obtain ⟨he₃,h32⟩ := disjoint_union_right.mp he₃
  obtain ⟨he₃,h31⟩ := disjoint_union_right.mp he₃
  obtain ⟨_,h₁RT⟩ := disjoint_union_right.mp he₁
  obtain ⟨h₁R,h₁T⟩ := disjoint_union_right.mp h₁RT
  obtain ⟨h₂PQ,h₂RT⟩ := disjoint_union_right.mp he₂
  obtain ⟨h₂P,_⟩ := disjoint_union_right.mp h₂PQ
  obtain ⟨_,h₂T⟩ := disjoint_union_right.mp h₂RT
  obtain ⟨h₃PQ,_⟩ := disjoint_union_right.mp he₃
  obtain ⟨h₃P,h₃Q⟩ := disjoint_union_right.mp h₃PQ
  have hsep' : [P,Q,R,T].Pairwise Disjoint := hsep
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false] at hsep'
  have hPQ : Disjoint P Q := hsep'.1 Q (by simp)
  have hPR : Disjoint P R := hsep'.1 R (by simp)
  have hQR : Disjoint Q R := hsep'.2.1 R (by simp)
  have hQT : Disjoint Q T := hsep'.2.1 T (by simp)
  have hRT : Disjoint R T := hsep'.2.2.1 T (by simp)
  have h12 := ht₁.compose ht₂ h21.symm h₁R h₂P hPQ hQR
  have h123 := h12.compose ht₃
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h31.symm,h₃Q.symm⟩,h32.symm⟩)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h₁T,hQT⟩,h₂T⟩) h₃P hPR hRT
  let J := ((J₁ ∪ Q ∪ J₂) ∪ R) ∪ J₃
  refine ⟨J,?_,?_,h123,?_⟩
  · have h1 := card_union_le J₁ Q
    have h2 := card_union_le (J₁ ∪ Q) J₂
    have h3 := card_union_le (J₁ ∪ Q ∪ J₂) R
    have h4 := card_union_le ((J₁ ∪ Q ∪ J₂) ∪ R) J₃
    change (((J₁ ∪ Q ∪ J₂) ∪ R) ∪ J₃).card ≤ 51
    omega
  · exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd₁,hQ⟩,hd₂⟩,hR⟩,hd₃⟩
  · intro e he v hv
    rcases mem_union.mp he with he | he
    · rcases mem_union.mp he with he | he
      · rcases mem_union.mp he with he | he
        · rcases mem_union.mp he with he | he
          · exact hv₁ e he v hv
          · exact hgood e (mem_union_left _ he) v hv
        · exact hv₂ e he v hv
      · exact hgood e (mem_union_right _ he) v hv
    · exact hv₃ e he v hv

omit [Fintype V] in
theorem triEdges_disjoint_of_overlap (P Q : Finset V)
    (h : ∀ v ∈ P, ∀ u ∈ P, v ∈ Q → u ∈ Q → v = u) :
    Disjoint (triEdges P) (triEdges Q) := by
  apply Finset.disjoint_left.mpr
  intro e heP heQ
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu,hv,hn⟩ := mem_triEdges.mp heP
    obtain ⟨hu',hv',_⟩ := mem_triEdges.mp heQ
    exact hn (h u hu v hv hu' hv')

set_option maxHeartbeats 1600000 in
/-- Transport two disjoint D₁ endpoints using the anchor supply of the
original D₂ triangles. The endpoints themselves need not be in D₂. -/
theorem d2_anchored_transport (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 100000 ≤ C.order)
    (D : SimpleGraph V) [DecidableRel D.Adj] (S : Finset V) {d : ℕ}
    (hdeg : ∀ v, (D.neighborFinset v).card ≤ d)
    (hsmall : ((S.card+d+42 : ℕ) : ℝ) ≤ C.order/10^9)
    {a b l m l' m' u v u' v' : V}
    (hF : ({a,l,m} : Finset V) ∈ hardLayer C 2)
    (hF' : ({b,l',m'} : Finset V) ∈ hardLayer C 2)
    (hU : ({a,u,v} : Finset V) ∈ hardLayer C 1)
    (hV : ({b,u',v'} : Finset V) ∈ hardLayer C 1)
    (hUV : Disjoint ({a,u,v} : Finset V) {b,u',v'}) :
    ∃ J : Finset (Sym2 V), J.card ≤ 51 ∧ Disjoint J D.edgeFinset ∧
      IsTransformer (TypedEncoding.host C) (TypedEncoding.types C) J
        (triEdges {a,u,v}) (triEdges {b,u',v'}) ∧
      (∀ e ∈ J, ∀ x ∈ e, x ∈ ({a,u,v} : Finset V) ∪ {b,u',v'} ∨ x ∉ S) := by
  let U : Finset V := {a,u,v}
  let V' : Finset V := {b,u',v'}
  let W : Finset V := (U ∪ V') ∪ ({a,l,m} ∪ {b,l',m'})
  have ht (T : Finset V) (j : ℕ) (hT : T ∈ hardLayer C j) :
      C.graph.IsNClique 3 T := mem_cliqueFinset_iff.mp (mem_sdiff.mp hT).1
  have hW : W.card ≤ 18 := calc
    _ ≤ (U ∪ V').card+(({a,l,m} : Finset V) ∪ {b,l',m'}).card :=
      card_union_le _ _
    _ ≤ (U.card+V'.card)+(({a,l,m} : Finset V).card+({b,l',m'} : Finset V).card) :=
      add_le_add (card_union_le _ _) (card_union_le _ _)
    _ ≤ _ := by
      rw [(ht U 1 hU).card_eq,(ht V' 1 hV).card_eq,
        (ht {a,l,m} 2 hF).card_eq,(ht {b,l',m'} 2 hF').card_eq]
      omega
  have ha : a ∈ W := by simp [W,U]
  have hb : b ∈ W := by simp [W,V']
  have hs : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9 := calc
    _ ≤ ((S.card+d+42 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    _ ≤ _ := hsmall
  obtain ⟨p,r,s,hpS,hpW,hrS,hrW,hsS,hsW,hQ,hR,hQD,hRD⟩ :=
    choose_d2_anchor_connectors C hd h₂ hreg (by linarith) D S W hdeg hs hW ha hb hF hF'
  let Q : Finset V := {a,p,r}
  let R : Finset V := {b,p,s}
  have hP : C.graph.IsNClique 3 U := ht U 1 hU
  have hV' : C.graph.IsNClique 3 V' := ht V' 1 hV
  obtain ⟨hau,hav,huv⟩ := is3Clique_triple_iff.mp hP
  obtain ⟨hbu,hbv,hu'v'⟩ := is3Clique_triple_iff.mp hV'
  have hAll : [a,u,v,b,u',v',p,r,s].Nodup := by
    have hc (x y : V) (hx : x ∈ U) (hy : y ∈ V') : x ≠ y :=
      fun e => Finset.disjoint_left.mp hUV hx (e.symm ▸ hy)
    have h1 := hc a b (by simp [U]) (by simp [V'])
    have h2 := hc a u' (by simp [U]) (by simp [V'])
    have h3 := hc a v' (by simp [U]) (by simp [V'])
    have h4 := hc u b (by simp [U]) (by simp [V'])
    have h5 := hc u u' (by simp [U]) (by simp [V'])
    have h6 := hc u v' (by simp [U]) (by simp [V'])
    have h7 := hc v b (by simp [U]) (by simp [V'])
    have h8 := hc v u' (by simp [U]) (by simp [V'])
    have h9 := hc v v' (by simp [U]) (by simp [V'])
    have h10 := hau.ne
    have h11 := hav.ne
    have h12 := huv.ne
    have h13 := hbu.ne
    have h14 := hbv.ne
    have h15 := hu'v'.ne
    simp only [W,U,V',mem_union,mem_insert,mem_singleton,not_or,ne_comm] at hpW hrW hsW
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,ne_comm] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
    tauto
  have hsep : ([U,Q,R,V'].map triEdges).Pairwise Disjoint := by
    have hcross (A B : Finset V) (anchor : V) (h : ∀ t ∈ A, t ∈ B → t = anchor) :
        Disjoint (triEdges A) (triEdges B) :=
      triEdges_disjoint_of_overlap _ _ (fun x hx y hy hx' hy' => (h x hx hx').trans (h y hy hy').symm)
    have hUQ : Disjoint (triEdges U) (triEdges Q) := by
      apply hcross U Q a
      intro t h h'
      simp only [U,Q,mem_insert,mem_singleton] at h h'
      rcases h' with h' | rfl | rfl
      · exact h'
      · rcases h with rfl | rfl | rfl <;> simp_all
      · rcases h with rfl | rfl | rfl <;> simp_all
    have hUR : Disjoint (triEdges U) (triEdges R) := by
      apply hcross U R a
      intro t h h'
      simp only [U,R,mem_insert,mem_singleton] at h h'
      rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;> simp_all
    have hUV' : Disjoint (triEdges U) (triEdges V') := by
      apply hcross U V' a
      intro t h h'
      exact (Finset.disjoint_left.mp hUV h h').elim
    have hQR : Disjoint (triEdges Q) (triEdges R) := by
      apply hcross Q R p
      intro t h h'
      simp only [Q,R,mem_insert,mem_singleton] at h h'
      rcases h with rfl | h | rfl
      · rcases h' with rfl | rfl | rfl <;> simp_all
      · exact h
      · rcases h' with rfl | rfl | rfl <;> simp_all
    have hQV : Disjoint (triEdges Q) (triEdges V') := by
      apply hcross Q V' a
      intro t h h'
      simp only [Q,V',mem_insert,mem_singleton] at h h'
      rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl <;> simp_all
    have hRV : Disjoint (triEdges R) (triEdges V') := by
      apply hcross R V' b
      intro t h h'
      simp only [R,V',mem_insert,mem_singleton] at h h'
      rcases h with h | rfl | rfl
      · exact h
      · rcases h' with rfl | rfl | rfl <;> simp_all
      · rcases h' with rfl | rfl | rfl <;> simp_all
    simp [hUQ,hUR,hUV',hQR,hQV,hRV]
  let good (z : V) := z ∈ U ∪ V' ∨ z ∉ S
  have hgood (z : V) (hz : z ∈ U ∪ Q ∪ R ∪ V') : good z := by
    have haU : a ∈ U := by simp [U]
    have hbV : b ∈ V' := by simp [V']
    simp only [Q,R,mem_union,mem_insert,mem_singleton] at hz
    rcases hz with (((hz | rfl | rfl | rfl) | rfl | rfl | rfl) | hz)
    · exact Or.inl (mem_union_left _ hz)
    · exact Or.inl (mem_union_left _ haU)
    · exact Or.inr hpS
    · exact Or.inr hrS
    · exact Or.inl (mem_union_right _ hbV)
    · exact Or.inr hpS
    · exact Or.inr hsS
    · exact Or.inl (mem_union_right _ hz)
  have hcard (X : Finset V) (hx : X ∈ [U,Q,R,V']) : X.card = 3 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (ht _ 1 hU).card_eq
    · exact (ht _ 1 hQ).card_eq
    · exact (ht _ 1 hR).card_eq
    · exact (ht _ 1 hV).card_eq
  apply protected_three_transformers C D U Q R V' hcard hsep hQD hRD good
  · intro e he z hz
    apply hgood z
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_of_mem_triEdges he hz)))
    · exact mem_union_left _ (mem_union_right _ (mem_of_mem_triEdges he hz))
  · intro i E hE
    have hs' : ((S.card+(d+E.card) : ℕ) : ℝ) ≤ C.order/10^9 := calc
      _ ≤ ((S.card+d+42 : ℕ) : ℝ) := by
        exact_mod_cast (show S.card+(d+E.card) ≤ S.card+d+42 by omega)
      _ ≤ _ := hsmall
    have haux {aa bb cc bb' cc' : V} (hnodup : [aa,bb,cc,bb',cc'].Nodup)
        (hL : ({aa,bb,cc} : Finset V) ∈ hardLayer C 1)
        (hR : ({aa,bb',cc'} : Finset V) ∈ hardLayer C 1)
        (hroots : ({aa,bb,cc,bb',cc'} : Finset V) ⊆ U ∪ Q ∪ R ∪ V') :
        ∃ J : Finset (Sym2 V), J.card = 15 ∧ Disjoint J (protectEdges D E).edgeFinset ∧
          IsTransformer (TypedEncoding.host C) (TypedEncoding.types C) J
            (triEdges {aa,bb,cc}) (triEdges {aa,bb',cc'}) ∧ (∀ e ∈ J, ∀ z ∈ e, good z) := by
      obtain ⟨J,hj,hJD,htrans,hv⟩ :=
        d1_shared_anchor_transformer C hd h₁ h₂ hreg hn (protectEdges D E) S
          (protectEdges_degree_le D E hdeg) hs' hnodup (ht _ 1 hL) (ht _ 1 hR)
          (mem_sdiff.mp hL).2 (mem_sdiff.mp hR).2
      exact ⟨J,hj,hJD,htrans,fun e he z hz =>
        (hv e he z hz).elim (fun hz => hgood z (hroots hz)) Or.inr⟩
    fin_cases i
    · exact haux (aa := a) (bb := u) (cc := v) (bb' := p) (cc' := r)
        (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,
          List.nodup_nil,and_true,ne_comm] at hAll ⊢; tauto)
        hU hQ (by simp [U,Q,R,V',insert_subset_iff])
    · have hQ' : ({p,a,r} : Finset V) = Q := insert_comm p a {r}
      have hR' : ({p,b,s} : Finset V) = R := insert_comm p b {s}
      change ∃ J : Finset (Sym2 V), J.card = 15 ∧ Disjoint J (protectEdges D E).edgeFinset ∧
        IsTransformer (TypedEncoding.host C) (TypedEncoding.types C) J
          (triEdges Q) (triEdges R) ∧ (∀ e ∈ J, ∀ z ∈ e, good z)
      simpa only [hQ',hR'] using haux (aa := p) (bb := a) (cc := r) (bb' := b) (cc' := s)
        (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,
          List.nodup_nil,and_true,ne_comm] at hAll ⊢; tauto)
        (hQ'.symm ▸ hQ) (hR'.symm ▸ hR) (by simp [U,Q,R,V',insert_subset_iff])
    · exact haux (aa := b) (bb := p) (cc := s) (bb' := u') (cc' := v')
        (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,or_false,
          List.nodup_nil,and_true,ne_comm] at hAll ⊢; tauto)
        hR hV (by simp [U,Q,R,V',insert_subset_iff])

end
end DLP.Round14

#print axioms DLP.Round14.protected_three_transformers
#print axioms DLP.Round14.d2_anchored_transport
