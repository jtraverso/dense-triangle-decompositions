module

public import R14HostSlices
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace DLP.Round14
open Finset

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def robustPartnerRow (C : Complex V) (a b c y : V) : Finset V :=
  (univ \ {a,b,c,y}).filter fun z => C.order/10000 ≤ (pairWitnesses C a b c y z).card

omit [Fintype V] in
/-- An ordered partner through a fixed anchor contributes at most two
ordered pairs to the count for its unordered triangle. -/
theorem ordered_partner_count (a : V) (Y : Finset V) (row : V → Finset V)
    (U : Finset (Finset V)) (ha : ∀ y ∈ Y, y ≠ a)
    (hrow : ∀ y ∈ Y, ∀ z ∈ row y, z ≠ a ∧ z ≠ y ∧ ({a,y,z} : Finset V) ∈ U) :
    (∑ y ∈ Y, (row y).card) ≤ 2*U.card := by
  let S := Y.sigma row
  let f (p : Σ _ : V, V) : Finset V := {a,p.1,p.2}
  rw [← card_sigma]
  apply card_le_mul_card_image_of_maps_to (f := f)
  · intro p hp
    obtain ⟨hy,hz⟩ := mem_sigma.mp hp
    exact (hrow p.1 hy p.2 hz).2.2
  · intro T _
    let B := S.filter fun p => f p = T
    by_cases hB : B.Nonempty
    · obtain ⟨q,hq⟩ := hB
      let q' : Σ _ : V, V := ⟨q.2,q.1⟩
      have hsub : B ⊆ {q,q'} := by
        intro p hp
        have heq : f p = f q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        obtain ⟨hy,hz⟩ := mem_sigma.mp (mem_filter.mp hp).1
        have hpa := ha p.1 hy
        obtain ⟨hza,hzy,_⟩ := hrow p.1 hy p.2 hz
        have h₁ : p.1 ∈ f q := heq ▸ (by simp [f] : p.1 ∈ f p)
        have h₂ : p.2 ∈ f q := heq ▸ (by simp [f] : p.2 ∈ f p)
        simp only [f,mem_insert,mem_singleton,hpa,hza,false_or] at h₁ h₂
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact (hzy (h₂.trans h₁.symm)).elim
        · have h : p = q := by cases p; cases q; simp_all
          exact mem_insert.mpr (Or.inl h)
        · have h : p = q' := by
            dsimp only [q']
            cases p
            simp_all
          exact mem_insert.mpr (Or.inr (mem_singleton.mpr h))
        · exact (hzy (h₂.trans h₁.symm)).elim
      exact (card_le_card hsub).trans (by
        have hc := card_insert_le q ({q'} : Finset (Σ _ : V, V))
        simpa using hc)
    · change B.card ≤ 2
      simp [not_nonempty_iff_eq_empty.mp hB]

/-- R14's hard-layer slice bound. The set `U` contains the previous-layer
triangles among the robust neighbours of the fixed root. -/
theorem hard_layer_slices (C : Complex V) {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 1000 ≤ C.order)
    {a b c : V} (hab : C.graph.Adj a b) (hac : C.graph.Adj a c) (hbc : C.graph.Adj b c)
    (U : Finset (Finset V)) (hU : (U.card : ℝ) ≤ C.order^2/100000) :
    ∃ Y : Finset V, Y ⊆ C.link a c \ {a,b,c} ∧ (27/50 : ℝ)*C.order ≤ Y.card ∧
      ∀ y ∈ Y,
        (((robustPartnerRow C a b c y).filter (fun z => ({a,y,z} : Finset V) ∈ U)).card : ℝ)
          ≤ C.order/200 ∧
        (3/25 : ℝ)*C.order ≤
          (((robustPartnerRow C a b c y).filter (fun z => ({a,y,z} : Finset V) ∉ U)).card : ℝ) := by
  let X := C.link a c \ {a,b,c}
  let row (y : V) := (robustPartnerRow C a b c y).filter fun z => ({a,y,z} : Finset V) ∈ U
  let B := X.filter fun y => C.order/200 < ((row y).card : ℝ)
  let Y := X \ B
  have hcount : (∑ y ∈ X, (row y).card) ≤ 2*U.card := by
    apply ordered_partner_count a X row U
    · intro y hy
      exact fun ha => (mem_sdiff.mp hy).2 (by simp [ha])
    · intro y hy z hz
      obtain ⟨hz,hU⟩ := mem_filter.mp hz
      have h := (mem_sdiff.mp (mem_filter.mp hz).1).2
      exact ⟨fun e => h (by simp [e]),fun e => h (by simp [e]),hU⟩
  have hsum : (∑ y ∈ X, ((row y).card : ℝ)) ≤ 2*(U.card : ℝ) := by exact_mod_cast hcount
  have hBb : (B.card : ℝ)*(C.order/200) ≤ ∑ y ∈ X, ((row y).card : ℝ) := calc
    _ = ∑ _ ∈ B, C.order/200 := by simp [nsmul_eq_mul]
    _ ≤ ∑ y ∈ B, ((row y).card : ℝ) := sum_le_sum (fun y hy => (mem_filter.mp hy).2.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have hB : (B.card : ℝ) ≤ C.order/250 := by
    apply le_of_mul_le_mul_right _ (show 0 < C.order/200 by linarith)
    nlinarith only [hsum,hBb,hU]
  have hX : (11/20 : ℝ)*C.order-3 ≤ X.card := by
    have hh : (11/20 : ℝ) ≤ 1-2*d₁-d₂ := by linarith
    have hc : (({a,b,c} : Finset V).card : ℝ) ≤ 3 := by
      have hb := card_insert_le b ({c} : Finset V)
      have ha := card_insert_le a ({b,c} : Finset V)
      rw [card_singleton] at hb
      exact_mod_cast (show ({a,b,c} : Finset V).card ≤ 3 by omega)
    have hl := (mul_le_mul_of_nonneg_right hh C.order_nonneg).trans (C.link_card_lower hd hac)
    have hs := card_sdiff_lower (C.link a c) {a,b,c}
    linarith only [hl,hc,hs]
  have hY : (27/50 : ℝ)*C.order ≤ Y.card := by
    have hs := card_sdiff_lower X B
    change (X.card : ℝ)-B.card ≤ Y.card at hs
    linarith only [hX,hB,hs,hn]
  refine ⟨Y,fun y hy => (mem_sdiff.mp hy).1,hY,?_⟩
  intro y hy
  obtain ⟨hyX,hyB⟩ := mem_sdiff.mp hy
  have hprev : ((row y).card : ℝ) ≤ C.order/200 :=
    le_of_not_gt (fun h => hyB (mem_filter.mpr ⟨hyX,h⟩))
  refine ⟨hprev,?_⟩
  have hγ : (89/637 : ℝ) ≤ 1-4*d₁-3*d₂ := by linarith
  have hrob := host_pair_witness_slice C hd h₂ hreg hn hab hbc (mem_sdiff.mp hyX).1
  change (1-4*d₁-3*d₂-1/100)*C.order ≤ ((robustPartnerRow C a b c y).card : ℝ) at hrob
  have hsplit := card_filter_add_card_filter_not (s := robustPartnerRow C a b c y)
    (fun z => ({a,y,z} : Finset V) ∈ U)
  have hsplit' : ((row y).card : ℝ)+
      ((robustPartnerRow C a b c y).filter (fun z => ({a,y,z} : Finset V) ∉ U)).card =
        (robustPartnerRow C a b c y).card := by exact_mod_cast hsplit
  linarith only [hprev,hrob,hsplit',mul_le_mul_of_nonneg_right hγ C.order_nonneg,hn]

end
end DLP.Round14

#print axioms DLP.Round14.ordered_partner_count
#print axioms DLP.Round14.hard_layer_slices
