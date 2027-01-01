module

public import R14Layers
public import R14CommonPartner

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem choose_linear_slice (C : Complex V) (D : SimpleGraph V) [DecidableRel D.Adj]
    (X S W K : Finset V) {d : ℕ} (hn : 1000 ≤ C.order)
    (hX : (13/250 : ℝ)*C.order ≤ X.card)
    (hW : W.card ≤ 20) (hK : K.card ≤ 4)
    (hdeg : ∀ v, (D.neighborFinset v).card ≤ d)
    (hsmall : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9) :
    ∃ v ∈ X, v ∉ S ∧ v ∉ W ∧ ∀ u ∈ K, ¬D.Adj u v := by
  let N := K.biUnion (fun v => D.neighborFinset v)
  let E := S ∪ W ∪ N
  have hN : N.card ≤ 4*d := calc
    _ ≤ ∑ v ∈ K, (D.neighborFinset v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ K, d := sum_le_sum (fun v _ => hdeg v)
    _ = K.card*d := by simp
    _ ≤ _ := Nat.mul_le_mul_right d hK
  have hE : E.card ≤ S.card+20+4*d :=
    (card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left hW _)) hN)
  have hE' : (E.card : ℝ) ≤ S.card+20+4*d := by exact_mod_cast hE
  have hs : (S.card : ℝ)+d ≤ C.order/10^9 := by exact_mod_cast hsmall
  have hnon : 0 ≤ (S.card : ℝ) := by positivity
  have h : (E.card : ℝ) < X.card := by linarith only [hX,hE',hs,hn,hnon]
  obtain ⟨v,hv,hvE⟩ := exists_mem_notMem_of_card_lt_card (by exact_mod_cast h)
  refine ⟨v,hv,fun h => hvE (mem_union_left _ (mem_union_left _ h)),
    fun h => hvE (mem_union_left _ (mem_union_right _ h)),?_⟩
  intro u hu huv
  exact hvE (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,(D.mem_neighborFinset u v).mpr huv⟩))

/-- Choose the common D₁ partner with the first and second vertices
avoiding precisely the protected root neighbourhoods used by the
two pair gadgets. -/
theorem choose_d1_common_partner (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 1000 ≤ C.order)
    (D : SimpleGraph V) [DecidableRel D.Adj] (S : Finset V) {d : ℕ}
    (hdeg : ∀ v, (D.neighborFinset v).card ≤ d)
    (hsmall : ((S.card+d : ℕ) : ℝ) ≤ C.order/10^9)
    {a b c b' c' : V}
    (hT : C.graph.IsNClique 3 ({a,b,c} : Finset V))
    (hT' : C.graph.IsNClique 3 ({a,b',c'} : Finset V))
    (hD₁ : ({a,b,c} : Finset V) ∉ absorbableLayer C 1)
    (hD₁' : ({a,b',c'} : Finset V) ∉ absorbableLayer C 1) :
    ∃ y z : V,
      y ∉ S ∧ z ∉ S ∧ y ∉ ({a,b,c,b',c'} : Finset V) ∧
      z ∉ ({a,b,c,b',c',y} : Finset V) ∧
      z ∈ robustPartnerRow C a b c y ∧ z ∈ robustPartnerRow C a b' c' y ∧
      z ∉ C.link a y ∧
      (∀ u ∈ ({a,c,c'} : Finset V), ¬D.Adj u y) ∧
      (∀ u ∈ ({a,b,b',y} : Finset V), ¬D.Adj u z) := by
  obtain ⟨Y,hY,hsize,hr⟩ := hard_layer_partner_supply C hd h₂ hreg hn 0 hT hD₁
  obtain ⟨Y',hY',hsize',hr'⟩ := hard_layer_partner_supply C hd h₂ hreg hn 0 hT' hD₁'
  have hi : (13/250 : ℝ)*C.order ≤ ((Y ∩ Y').card : ℝ) := by
    have hh := card_inter_lower Y Y'
    change (Y.card : ℝ)+Y'.card-C.order ≤ ((Y ∩ Y').card : ℝ) at hh
    linarith only [hh,hsize,hsize',C.order_nonneg]
  let W : Finset V := {a,b,c,b',c'}
  let K : Finset V := {a,c,c'}
  have hW : W.card ≤ 5 := by
    have h1 := card_insert_le a ({b,c,b',c'} : Finset V)
    have h2 := card_insert_le b ({c,b',c'} : Finset V)
    have h3 := card_insert_le c ({b',c'} : Finset V)
    have h4 := card_insert_le b' ({c'} : Finset V)
    rw [card_singleton] at h4
    change ({a,b,c,b',c'} : Finset V).card ≤ 5
    omega
  have hK : K.card ≤ 4 := by
    have h1 := card_insert_le a ({c,c'} : Finset V)
    have h2 := card_insert_le c ({c'} : Finset V)
    rw [card_singleton] at h2
    change ({a,c,c'} : Finset V).card ≤ 4
    omega
  obtain ⟨y,hYi,hyS,hyW,hyD⟩ := choose_linear_slice C D (Y ∩ Y') S W K hn hi
    (hW.trans (by decide)) hK hdeg hsmall
  obtain ⟨hy,hy'⟩ := mem_inter.mp hYi
  obtain ⟨hab,_,hbc⟩ := is3Clique_triple_iff.mp hT
  obtain ⟨hab',_,hb'c'⟩ := is3Clique_triple_iff.mp hT'
  have hrow (b c : V) (h :
      (((robustPartnerRow C a b c y).filter
        (fun z => ({a,y,z} : Finset V) ∈ absorbableLayer C 0)).card : ℝ) ≤ C.order/200) :
      (((robustPartnerRow C a b c y) ∩ C.link a y).card : ℝ) ≤ C.order/200 := by
    have heq : (robustPartnerRow C a b c y ∩ C.link a y) =
        (robustPartnerRow C a b c y).filter
          (fun z => ({a,y,z} : Finset V) ∈ absorbableLayer C 0) := by
      ext z
      constructor
      · intro h
        obtain ⟨hr,hl⟩ := mem_inter.mp h
        exact mem_filter.mpr ⟨hr,C.mem_link.mp hl⟩
      · intro h
        obtain ⟨hr,hl⟩ := mem_filter.mp h
        exact mem_inter.mpr ⟨hr,C.mem_link.mpr hl⟩
    rw [heq]
    exact h
  let Z := (robustPartnerRow C a b c y \ C.link a y) ∩
    (robustPartnerRow C a b' c' y \ C.link a y)
  have hZ : (13/250 : ℝ)*C.order ≤ Z.card :=
    shared_forbidden_partner_card C hd h₁ h₂ hreg hn hab hbc hab' hb'c'
      (mem_sdiff.mp (hY hy)).1 (mem_sdiff.mp (hY' hy')).1
      (hrow b c (hr y hy).1) (hrow b' c' (hr' y hy').1)
  let W' : Finset V := insert y W
  let K' : Finset V := {a,b,b',y}
  have hW' : W'.card ≤ 6 := (card_insert_le y W).trans (by omega)
  have hK' : K'.card ≤ 4 := by
    have h1 := card_insert_le a ({b,b',y} : Finset V)
    have h2 := card_insert_le b ({b',y} : Finset V)
    have h3 := card_insert_le b' ({y} : Finset V)
    rw [card_singleton] at h3
    change ({a,b,b',y} : Finset V).card ≤ 4
    omega
  obtain ⟨z,hz,hzS,hzW,hzD⟩ :=
    choose_linear_slice C D Z S W' K' hn hZ (hW'.trans (by decide)) hK' hdeg hsmall
  obtain ⟨hz₁,hz₂⟩ := mem_inter.mp hz
  refine ⟨y,z,hyS,hzS,hyW,?_,(mem_sdiff.mp hz₁).1,(mem_sdiff.mp hz₂).1,
    (mem_sdiff.mp hz₁).2,hyD,hzD⟩
  intro hz
  apply hzW
  simpa only [W',W,mem_insert,mem_singleton,or_assoc,or_left_comm,or_comm] using hz

end
end DLP.Round14

#print axioms DLP.Round14.choose_d1_common_partner
#print axioms DLP.Round14.choose_linear_slice
