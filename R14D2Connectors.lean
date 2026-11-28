module

public import R14D1Choice
public import R14PairPlacement
public import R14HardSupply

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

private theorem triple_edges_avoid_graph (D : SimpleGraph V) [DecidableRel D.Adj]
    {a p r : V} (hap : a ≠ p) (har : a ≠ r) (hpr : p ≠ r)
    (h₁ : ¬D.Adj a p) (h₂ : ¬D.Adj a r) (h₃ : ¬D.Adj p r) :
    Disjoint (triEdges ({a,p,r} : Finset V)) D.edgeFinset := by
  rw [Trades.triEdges_triple hap har hpr]
  apply Finset.disjoint_left.mpr
  intro e he heD
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact h₁ (mem_edgeFinset.mp heD)
  · exact h₂ (mem_edgeFinset.mp heD)
  · exact h₃ (mem_edgeFinset.mp heD)

/-- The two connector triangles are selected using the D₂ roots'
anchor supplies. The set W may also contain the D₁ endpoints that
will be transported, so the first endpoint need not be in D₂. -/
theorem choose_d2_anchor_connectors (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 1000 ≤ C.order)
    (D : SimpleGraph V) [DecidableRel D.Adj] (S W : Finset V) {d : ℕ}
    (hdeg : ∀ v, (D.neighborFinset v).card ≤ d)
    (hsmall : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9)
    (hW : W.card ≤ 18) {a b u v u' v' : V} (ha : a ∈ W) (hb : b ∈ W)
    (hD₂ : ({a,u,v} : Finset V) ∈ hardLayer C 2)
    (hD₂' : ({b,u',v'} : Finset V) ∈ hardLayer C 2) :
    ∃ p r s : V, p ∉ S ∧ p ∉ W ∧ r ∉ S ∧ r ∉ insert p W ∧
      s ∉ S ∧ s ∉ insert r (insert p W) ∧
      ({a,p,r} : Finset V) ∈ hardLayer C 1 ∧ ({b,p,s} : Finset V) ∈ hardLayer C 1 ∧
      Disjoint (triEdges {a,p,r}) D.edgeFinset ∧ Disjoint (triEdges {b,p,s}) D.edgeFinset := by
  have hT := mem_cliqueFinset_iff.mp (mem_sdiff.mp hD₂).1
  have hT' := mem_cliqueFinset_iff.mp (mem_sdiff.mp hD₂').1
  obtain ⟨Y,hY,hsize,hrow⟩ :=
    hard_layer_partner_supply C hd h₂ hreg hn 1 hT (mem_sdiff.mp hD₂).2
  obtain ⟨Y',hY',hsize',hrow'⟩ :=
    hard_layer_partner_supply C hd h₂ hreg hn 1 hT' (mem_sdiff.mp hD₂').2
  have hI : (13/250 : ℝ)*C.order ≤ ((Y ∩ Y').card : ℝ) := by
    have hi := card_inter_lower Y Y'
    change (Y.card : ℝ)+Y'.card-C.order ≤ ((Y ∩ Y').card : ℝ) at hi
    linarith only [hi,hsize,hsize',C.order_nonneg]
  have hpair (x y : V) : ({x,y} : Finset V).card ≤ 4 := by
    have h := card_insert_le x ({y} : Finset V)
    rw [card_singleton] at h
    omega
  obtain ⟨p,hp,hpS,hpW,hpD⟩ :=
    choose_linear_slice C D (Y ∩ Y') S W {a,b} hn hI
      (hW.trans (by decide)) (hpair a b) hdeg hsmall
  obtain ⟨hpY,hpY'⟩ := mem_inter.mp hp
  let R := (robustPartnerRow C a u v p).filter
    (fun z => ({a,p,z} : Finset V) ∉ absorbableLayer C 1)
  let R' := (robustPartnerRow C b u' v' p).filter
    (fun z => ({b,p,z} : Finset V) ∉ absorbableLayer C 1)
  have hR : (13/250 : ℝ)*C.order ≤ R.card := by
    have hh : (3/25 : ℝ)*C.order ≤ R.card := (hrow p hpY).2
    linarith only [hh,C.order_nonneg]
  have hR' : (13/250 : ℝ)*C.order ≤ R'.card := by
    have hh : (3/25 : ℝ)*C.order ≤ R'.card := (hrow' p hpY').2
    linarith only [hh,C.order_nonneg]
  have hW₁ : (insert p W).card ≤ 19 := (card_insert_le p W).trans (by omega)
  obtain ⟨r,hr,hrS,hrW,hrD⟩ :=
    choose_linear_slice C D R S (insert p W) {a,p} hn hR
      (hW₁.trans (by decide)) (hpair a p) hdeg hsmall
  have hW₂ : (insert r (insert p W)).card ≤ 20 := (card_insert_le r _).trans (by omega)
  obtain ⟨s,hs,hsS,hsW,hsD⟩ :=
    choose_linear_slice C D R' S (insert r (insert p W)) {b,p} hn hR'
      hW₂ (hpair b p) hdeg hsmall
  obtain ⟨hrRob,hrHard⟩ := mem_filter.mp hr
  obtain ⟨hsRob,hsHard⟩ := mem_filter.mp hs
  have har : a ≠ r := fun e => hrW (mem_insert_of_mem (e ▸ ha))
  have hap : a ≠ p := fun e => hpW (e ▸ ha)
  have hpr : p ≠ r := fun e => hrW (e ▸ mem_insert_self p W)
  have hbs : b ≠ s := fun e => hsW (mem_insert_of_mem (mem_insert_of_mem (e ▸ hb)))
  have hbp : b ≠ p := fun e => hpW (e ▸ hb)
  have hps : p ≠ s := fun e => hsW (mem_insert_of_mem (e ▸ mem_insert_self p W))
  refine ⟨p,r,s,hpS,hpW,hrS,hrW,hsS,hsW,?_,?_,?_,?_⟩
  · exact mem_sdiff.mpr ⟨(mem_filter.mp (robust_partner_row_mem C (by linarith : 0 < C.order)
      hT (mem_sdiff.mp (hY hpY)).2 hrRob)).1,hrHard⟩
  · exact mem_sdiff.mpr ⟨(mem_filter.mp (robust_partner_row_mem C (by linarith : 0 < C.order)
      hT' (mem_sdiff.mp (hY' hpY')).2 hsRob)).1,hsHard⟩
  · exact triple_edges_avoid_graph D hap har hpr (hpD a (by simp)) (hrD a (by simp)) (hrD p (by simp))
  · exact triple_edges_avoid_graph D hbp hbs hps (hpD b (by simp)) (hsD b (by simp)) (hsD p (by simp))

end
end DLP.Round14

#print axioms DLP.Round14.choose_d2_anchor_connectors
