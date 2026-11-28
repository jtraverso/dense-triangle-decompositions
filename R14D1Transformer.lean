module

public import R14D1Choice
public import R14PairAvoidance
public import R14AbsorberComposition
public import RequestProject.TypedTriangle.RobustHinge
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem private_edge_vertices {b c x y z : V} {e : Sym2 V}
    (he : e ∈ pairPrivateEdges b c x y z) {v : V} (hv : v ∈ e) :
    v ∈ ({b,c,x,y,z} : Finset V) := by
  simp only [pairPrivateEdges,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hv <;>
    rcases hv with rfl | rfl <;> simp

omit [Fintype V] in
private theorem private_edge_touches {b c x y z : V} {e : Sym2 V}
    (he : e ∈ pairPrivateEdges b c x y z) :
    ∃ v ∈ ({b,c,x} : Finset V), v ∈ e := by
  simp only [pairPrivateEdges,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨x,by simp,by simp⟩
  · exact ⟨x,by simp,by simp⟩
  · exact ⟨x,by simp,by simp⟩
  · exact ⟨x,by simp,by simp⟩
  · exact ⟨b,by simp,by simp⟩
  · exact ⟨c,by simp,by simp⟩

omit [Fintype V] in
private theorem edge_disjoint_of_touch_separation (A B : Finset (Sym2 V)) (X Y : Finset V)
    (hsep : Disjoint X Y) (hA : ∀ e ∈ A, ∃ v ∈ X, v ∈ e)
    (hB : ∀ e ∈ B, ∀ v ∈ e, v ∈ Y) : Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro e heA heB
  obtain ⟨v,hv,hve⟩ := hA e heA
  exact Finset.disjoint_left.mp hsep hv (hB e heB v hve)

omit [Fintype V] in
private theorem edges_disjoint_of_shared_anchor (P Q : Finset V) (a : V)
    (h : ∀ v ∈ P, v ∈ Q → v = a) : Disjoint (triEdges P) (triEdges Q) := by
  apply Finset.disjoint_left.mpr
  intro e heP heQ
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu,hv,hn⟩ := mem_triEdges.mp heP
    obtain ⟨hu',hv',_⟩ := mem_triEdges.mp heQ
    exact hn ((h u hu hu').trans (h v hv hv').symm)

set_option maxHeartbeats 1600000 in
/-- R14 Lemma 14.3. The two modes of the transformer use one common
partner, with separately chosen witnesses for the two pair gadgets. -/
theorem d1_shared_anchor_transformer (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 100000 ≤ C.order)
    (D : SimpleGraph V) [DecidableRel D.Adj] (S : Finset V) {d : ℕ}
    (hdeg : ∀ v, (D.neighborFinset v).card ≤ d)
    (hsmall : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9)
    {a b c b' c' : V} (hroot : [a,b,c,b',c'].Nodup)
    (hT : C.graph.IsNClique 3 ({a,b,c} : Finset V))
    (hT' : C.graph.IsNClique 3 ({a,b',c'} : Finset V))
    (hD₁ : ({a,b,c} : Finset V) ∉ absorbableLayer C 1)
    (hD₁' : ({a,b',c'} : Finset V) ∉ absorbableLayer C 1) :
    ∃ J : Finset (Sym2 V), J.card = 15 ∧ Disjoint J D.edgeFinset ∧
      IsTransformer (TypedEncoding.host C) (TypedEncoding.types C) J
        (triEdges {a,b,c}) (triEdges {a,b',c'}) ∧
      (∀ e ∈ J, ∀ v ∈ e, v ∈ ({a,b,c,b',c'} : Finset V) ∨ v ∉ S) := by
  obtain ⟨y,z,hyS,hzS,hyR,hzR,hzy,hzy',_,hyD,hzD⟩ :=
    choose_d1_common_partner C hd h₁ h₂ hreg (by linarith) D S hdeg hsmall hT hT' hD₁ hD₁'
  have hyF : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ b' ∧ y ≠ c' := by simpa using hyR
  have hzF : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ b' ∧ z ≠ c' ∧ z ≠ y := by simpa using hzR
  have hrootL : [a,b,c,y,z].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,ne_comm] at hroot hyF hzF ⊢
    tauto
  have hrootR : [a,b',c',y,z].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,ne_comm] at hroot hyF hzF ⊢
    tauto
  have hbud (A : Finset V) (hA : A.card ≤ 3) :
      (((S ∪ A).card+4*d : ℕ) : ℝ) < C.order/10000 := by
    have hcard : (S ∪ A).card ≤ S.card+3 :=
      (card_union_le _ _).trans (Nat.add_le_add_left hA _)
    have hr : ((S ∪ A).card : ℝ) ≤ S.card+3 := by exact_mod_cast hcard
    have hs : (S.card : ℝ)+d ≤ C.order/10^9 := by exact_mod_cast hsmall
    push_cast
    linarith only [hr,hs,hn,show (0 : ℝ) ≤ S.card by positivity]
  have h2 : ({b',c'} : Finset V).card ≤ 3 := by
    have h := card_insert_le b' ({c'} : Finset V)
    rw [card_singleton] at h
    omega
  have hbudL : (S ∪ {b',c'}).card+4*d < (pairWitnesses C a b c y z).card := by
    exact_mod_cast (hbud {b',c'} h2).trans_le (mem_filter.mp hzy).2
  obtain ⟨x,hx,hxS,hcard,hJD,hJL⟩ :=
    pair_gadget_avoiding_explicit C D (S ∪ {b',c'}) hdeg hbudL hrootL
      (hzD b (by simp)) (hyD c (by simp))
  have h3 : ({b,c,x} : Finset V).card ≤ 3 := by
    have h := card_insert_le b ({c,x} : Finset V)
    have h' := card_insert_le c ({x} : Finset V)
    rw [card_singleton] at h'
    omega
  have hbudR : (S ∪ {b,c,x}).card+4*d < (pairWitnesses C a b' c' y z).card := by
    exact_mod_cast (hbud {b,c,x} h3).trans_le (mem_filter.mp hzy').2
  obtain ⟨x',hx',hxS',hcard',hKD,hJR⟩ :=
    pair_gadget_avoiding_explicit C D (S ∪ {b,c,x}) hdeg hbudR hrootR
      (hzD b' (by simp)) (hyD c' (by simp))
  let J := pairPrivateEdges b c x y z
  let K := pairPrivateEdges b' c' x' y z
  let P := triEdges ({a,b,c} : Finset V)
  let Q := triEdges ({a,y,z} : Finset V)
  let U := triEdges ({a,b',c'} : Finset V)
  have hxR : x ∉ ({a,b',c',y,z} : Finset V) := by
    have h := (mem_sdiff.mp (mem_filter.mp hx).1).2
    simp only [mem_union,mem_insert,mem_singleton,not_or] at h hxS ⊢
    tauto
  have hxL : x' ∉ ({a,b,c,x,y,z} : Finset V) := by
    have h := (mem_sdiff.mp (mem_filter.mp hx').1).2
    simp only [mem_union,mem_insert,mem_singleton,not_or] at h hxS' ⊢
    tauto
  have hJK : Disjoint J K := by
    apply edge_disjoint_of_touch_separation J K {b,c,x} {b',c',x',y,z} ?_
      (fun _ he => private_edge_touches he) (fun _ he _ hv => private_edge_vertices he hv)
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,mem_insert,mem_singleton,eq_comm] at hroot hyF hzF hxR hxL hv hv' ⊢
    rcases hv with rfl | rfl | rfl <;>
      rcases hv' with rfl | rfl | rfl | rfl | rfl <;> simp_all
  have hJU : Disjoint J U := by
    apply edge_disjoint_of_touch_separation J U {b,c,x} {a,b',c'} ?_
      (fun _ he => private_edge_touches he) (fun _ he _ hv => mem_of_mem_triEdges he hv)
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,mem_insert,mem_singleton,eq_comm] at hroot hxR hv hv' ⊢
    rcases hv with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> simp_all
  have hKP : Disjoint K P := by
    apply edge_disjoint_of_touch_separation K P {b',c',x'} {a,b,c} ?_
      (fun _ he => private_edge_touches he) (fun _ he _ hv => mem_of_mem_triEdges he hv)
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true,mem_insert,mem_singleton,eq_comm] at hroot hxL hv hv' ⊢
    rcases hv with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> simp_all
  have hPQ : Disjoint P Q := by
    apply edges_disjoint_of_shared_anchor _ _ a
    intro v hv hv'
    simp only [mem_insert,mem_singleton,eq_comm] at hyF hzF hv hv' ⊢
    rcases hv' with h | rfl | rfl
    · first | exact h | exact h.symm
    · rcases hv with rfl | rfl | rfl <;> simp_all
    · rcases hv with rfl | rfl | rfl <;> simp_all
  have hQU : Disjoint Q U := by
    apply edges_disjoint_of_shared_anchor _ _ a
    intro v hv hv'
    simp only [mem_insert,mem_singleton,eq_comm] at hyF hzF hv hv' ⊢
    rcases hv with h | rfl | rfl
    · first | exact h | exact h.symm
    · rcases hv' with rfl | rfl | rfl <;> simp_all
    · rcases hv' with rfl | rfl | rfl <;> simp_all
  have hQD : Disjoint Q D.edgeFinset := by
    have hq : Q = {s(a,y),s(a,z),s(y,z)} :=
      Trades.triEdges_triple hyF.1.symm hzF.1.symm hzF.2.2.2.2.2.symm
    rw [hq]
    apply Finset.disjoint_left.mpr
    intro e he heD
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hyD a (by simp) (mem_edgeFinset.mp heD)
    · exact hzD a (by simp) (mem_edgeFinset.mp heD)
    · exact hzD y (by simp) (mem_edgeFinset.mp heD)
  have hJR' : IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) K (Q ∪ U) := by
    rw [union_comm]
    exact hJR
  obtain ⟨hTrans,hsize⟩ := pair_gadgets_transform hJL hJR' hJK hJU hKP hPQ hQU
  have hQsize : Q.card = 3 := card_triEdges_three (by
    simp [hyF.1.symm,hzF.1.symm,hzF.2.2.2.2.2.symm])
  refine ⟨J ∪ K ∪ Q,?_,disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hJD,hKD⟩,hQD⟩,
    hTrans,?_⟩
  · rw [hsize,hcard,hcard',hQsize]
  · intro e he v hv
    have hxs : x ∉ S := fun h => hxS (mem_union_left _ h)
    have hxs' : x' ∉ S := fun h => hxS' (mem_union_left _ h)
    rcases mem_union.mp he with he | he
    · rcases mem_union.mp he with he | he
      · have h := private_edge_vertices he hv
        simp only [mem_insert,mem_singleton] at h ⊢
        rcases h with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact Or.inr hxs | exact Or.inr hyS | exact Or.inr hzS | simp
      · have h := private_edge_vertices he hv
        simp only [mem_insert,mem_singleton] at h ⊢
        rcases h with rfl | rfl | rfl | rfl | rfl
        all_goals first | exact Or.inr hxs' | exact Or.inr hyS | exact Or.inr hzS | simp
    · have h := mem_of_mem_triEdges he hv
      simp only [mem_insert,mem_singleton] at h ⊢
      rcases h with rfl | rfl | rfl
      · simp
      · exact Or.inr hyS
      · exact Or.inr hzS

end
end DLP.Round14

#print axioms DLP.Round14.d1_shared_anchor_transformer
