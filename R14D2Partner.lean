module

public import R14D1Choice
public import R14PairAvoidance
public import R14HardSupply

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

/-- A D_(j+1) root can be paired with a D_j root through a six-edge gadget. Its
two new root vertices avoid W and the capped set. -/
theorem hard_choose_previous_partner (C : Complex V) (j : ℕ) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (D : SimpleGraph V) [DecidableRel D.Adj]
    (S W : Finset V) {d : ℕ}
    (hdeg : ∀ v, (D.neighborFinset v).card ≤ d)
    (hs : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9)
    (hW : W.card ≤ 19) {a b c : V}
    (hF : ({a,b,c} : Finset V) ∈ hardLayer C (j+1))
    (hFW : ({a,b,c} : Finset V) ⊆ W) :
    ∃ y z : V, y ∉ W ∧ z ∉ insert y W ∧ y ∉ S ∧ z ∉ S ∧
      ({a,y,z} : Finset V) ∈ hardLayer C j ∧
      Disjoint (triEdges {a,y,z}) D.edgeFinset ∧
      ∃ J : Finset (Sym2 V), J.card = 6 ∧ Disjoint J D.edgeFinset ∧
        IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J
          (triEdges {a,b,c} ∪ triEdges {a,y,z}) ∧
        (∀ e ∈ J, ∀ v ∈ e, v ∈ ({a,b,c} : Finset V) ∨ v ∉ S) := by
  have hT := mem_cliqueFinset_iff.mp (mem_sdiff.mp hF).1
  obtain ⟨Y,_,hY,hr⟩ := hard_layer_partner_supply C hd h₂ hreg hn j hT (mem_sdiff.mp hF).2
  have hY' : (13/250 : ℝ)*C.order ≤ Y.card := by linarith [C.order_nonneg]
  have hK : ({a,c} : Finset V).card ≤ 4 := by
    have h := card_insert_le a ({c} : Finset V)
    simp only [card_singleton] at h
    omega
  obtain ⟨y,hy,hyS,hyW,hyD⟩ :=
    choose_linear_slice C D Y S W {a,c} hn hY' (hW.trans (by decide)) hK hdeg hs
  let Z := (robustPartnerRow C a b c y).filter
    (fun z => ({a,y,z} : Finset V) ∉ absorbableLayer C j)
  have hZ : (13/250 : ℝ)*C.order ≤ Z.card := by
    have h := (hr y hy).2
    change (3/25 : ℝ)*C.order ≤ Z.card at h
    linarith [C.order_nonneg]
  have hW' : (insert y W).card ≤ 20 := (card_insert_le _ _).trans (by omega)
  have hK' : ({a,b,y} : Finset V).card ≤ 4 := by
    have h := card_insert_le a ({b,y} : Finset V)
    have h' := card_insert_le b ({y} : Finset V)
    simp only [card_singleton] at h'
    omega
  obtain ⟨z,hz,hzS,hzW,hzD⟩ :=
    choose_linear_slice C D Z S (insert y W) {a,b,y} hn hZ hW' hK' hdeg hs
  obtain ⟨hzrow,hzhard⟩ := mem_filter.mp hz
  have hyF : y ∉ ({a,b,c} : Finset V) := fun h => hyW (hFW h)
  have hzF : z ∉ ({a,b,c} : Finset V) := fun h => hzW (mem_insert_of_mem (hFW h))
  have hrob := robust_partner_row_mem C (by linarith : 0 < C.order) hT hyF hzrow
  have hU : ({a,y,z} : Finset V) ∈ hardLayer C j :=
    mem_sdiff.mpr ⟨(mem_filter.mp hrob).1,hzhard⟩
  have hbudget : S.card+4*d < (pairWitnesses C a b c y z).card := by
    have hh : C.order/10000 ≤ ((pairWitnesses C a b c y z).card : ℝ) :=
      (mem_filter.mp hzrow).2
    have hs' : (S.card : ℝ)+d ≤ C.order/10^9 := by exact_mod_cast hs
    exact_mod_cast (show (S.card : ℝ)+4*d < (pairWitnesses C a b c y z).card by
      linarith [show 0 ≤ (S.card : ℝ) by positivity])
  obtain ⟨hab,hac,hbc⟩ := is3Clique_triple_iff.mp hT
  have hab' := hab.ne
  have hac' := hac.ne
  have hbc' := hbc.ne
  have hzy : z ≠ y := fun h => hzW (h.symm ▸ mem_insert_self _ _)
  have hdistinct : [a,b,c,y,z].Nodup := by
    simp only [mem_insert,mem_singleton,not_or,ne_comm] at hyF hzF
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true,ne_comm] at hab' hac' hbc' hzy ⊢
    tauto
  obtain ⟨x,_,hxS,hJ,hdJ,habs⟩ := pair_gadget_avoiding_explicit C D S hdeg hbudget
    hdistinct (hzD b (by simp)) (hyD c (by simp))
  refine ⟨y,z,hyW,hzW,hyS,hzS,hU,?_,pairPrivateEdges b c x y z,hJ,hdJ,habs,?_⟩
  · obtain ⟨hay,haz,hyz⟩ := is3Clique_triple_iff.mp
      (mem_cliqueFinset_iff.mp (mem_sdiff.mp hU).1)
    rw [Trades.triEdges_triple hay.ne haz.ne hyz.ne]
    apply Finset.disjoint_left.mpr
    intro e he heD
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hyD a (by simp) (mem_edgeFinset.mp heD)
    · exact hzD a (by simp) (mem_edgeFinset.mp heD)
    · exact hzD y (by simp) (mem_edgeFinset.mp heD)
  · intro e he v hv
    simp only [pairPrivateEdges,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hv <;>
      rcases hv with rfl | rfl <;> simp [hxS,hyS,hzS]

/-- The D₂ to D₁ instance used by the local transformer construction. -/
theorem d2_choose_d1_partner (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (D : SimpleGraph V) [DecidableRel D.Adj]
    (S W : Finset V) {d : ℕ}
    (hdeg : ∀ v, (D.neighborFinset v).card ≤ d)
    (hs : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9)
    (hW : W.card ≤ 19) {a b c : V}
    (hF : ({a,b,c} : Finset V) ∈ hardLayer C 2)
    (hFW : ({a,b,c} : Finset V) ⊆ W) :
    ∃ y z : V, y ∉ W ∧ z ∉ insert y W ∧ y ∉ S ∧ z ∉ S ∧
      ({a,y,z} : Finset V) ∈ hardLayer C 1 ∧
      Disjoint (triEdges {a,y,z}) D.edgeFinset ∧
      ∃ J : Finset (Sym2 V), J.card = 6 ∧ Disjoint J D.edgeFinset ∧
        IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J
          (triEdges {a,b,c} ∪ triEdges {a,y,z}) ∧
        (∀ e ∈ J, ∀ v ∈ e, v ∈ ({a,b,c} : Finset V) ∨ v ∉ S) :=
  hard_choose_previous_partner C 1 hd h₂ hreg hn D S W hdeg hs hW hF hFW

end
end DLP.Round14

#print axioms DLP.Round14.d2_choose_d1_partner
#print axioms DLP.Round14.hard_choose_previous_partner
