module

public import R08AdaptiveExposure

@[expose] public section

namespace DLP.Round11
open Finset Pseudorandom

private theorem one_sub_sum_le_product {I : Type*} (s : Finset I) (x : I → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - (∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1-x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, 0 ≤ x j ∧ x j ≤ 1 := fun j hj => hx j (mem_insert_of_mem hj)
    have hxi := hx i (mem_insert_self _ _)
    rw [sum_insert hi,prod_insert hi]
    calc
      _ ≤ (1-x i)*(1-∑ j ∈ s, x j) := by
        nlinarith [mul_nonneg hxi.1 (sum_nonneg (fun j hj => (hs j hj).1))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hxi.2)

set_option maxHeartbeats 2100000 in
/-- A weighted local lemma for finite product probability. The sum of
the weights of an event's neighbors, rather than their number, is the
quantity constrained by the local hypothesis. -/
theorem weighted_local_lemma {I ι Ω : Type*} [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {p : ι → Ω → ℝ} (hp : IsPMF p) (events : Finset I)
    (bad : I → (ι → Ω) → Prop) (near : I → Finset I) (x : I → ℝ)
    (hx : ∀ i ∈ events, 0 ≤ x i ∧ x i < 1)
    (hprob : ∀ i ∈ events, pProb p (bad i) ≤ x i/2)
    (hnear : ∀ i ∈ events, (∑ j ∈ events ∩ near i, x j) ≤ 1/2)
    (hfar : ∀ i ∈ events, ∀ J ⊆ events, i ∉ J → Disjoint J (near i) →
      pProb p (fun ω => bad i ω ∧ ∀ j ∈ J, ¬bad j ω) =
        pProb p (bad i) * pProb p (fun ω => ∀ j ∈ J, ¬bad j ω)) :
    0 < pProb p (fun ω => ∀ i ∈ events, ¬bad i ω) := by
  classical
  let P (J : Finset I) := pProb p (fun ω => ∀ j ∈ J, ¬bad j ω)
  let B (i : I) (J : Finset I) := pProb p (fun ω => bad i ω ∧ ∀ j ∈ J, ¬bad j ω)
  have hP (J : Finset I) : 0 ≤ P J := pProb_nonneg hp _
  have hstep (J : Finset I) (i : I) : P (insert i J) = P J-B i J := by
    have he : pProb p (fun ω => (∀ j ∈ J, ¬bad j ω) ∧ ¬bad i ω) = P J-B i J := by
      unfold P B pProb
      rw [← pE_sub]
      congr 1
      funext ω
      by_cases hb : bad i ω <;> by_cases hJ : ∀ j ∈ J, ¬bad j ω <;> simp [hb,hJ] <;>
        split_ifs <;> norm_num <;> contradiction
    exact (pProb_congr (fun ω => by simp only [mem_insert,forall_eq_or_imp]; tauto)).trans he
  have hcontrol (n : ℕ) : ∀ J : Finset I, J.card = n → J ⊆ events →
      ∀ i ∈ events, i ∉ J → B i J ≤ x i*P J := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro J hn hJ i hi hiJ
      let J₁ := J ∩ near i
      let J₂ := J \ near i
      have h₁ : J₁ ⊆ J := inter_subset_left
      have h₂ : J₂ ⊆ J := sdiff_subset
      have hfar' : Disjoint J₂ (near i) := sdiff_disjoint
      have hjoin : J₂ ∪ J₁ = J := by
        ext j
        simp only [J₁,J₂,mem_union,mem_sdiff,mem_inter]
        tauto
      have hbound : B i J ≤ (x i/2)*P J₂ := by
        calc
          _ ≤ B i J₂ := pProb_mono hp (fun ω h => ⟨h.1,fun j hj => h.2 j (h₂ hj)⟩)
          _ = pProb p (bad i) * P J₂ := hfar i hi J₂ (h₂.trans hJ) (fun h => hiJ (h₂ h)) hfar'
          _ ≤ _ := mul_le_mul_of_nonneg_right (hprob i hi) (hP J₂)
      have hcost (L : Finset I) (hL : L ⊆ J₁) :
          (∏ j ∈ L, (1-x j))*P J₂ ≤ P (J₂ ∪ L) := by
        induction L using Finset.induction_on with
        | empty => simp
        | @insert j L hj ihL =>
          have hj₁ := hL (mem_insert_self j L)
          have hjJ := h₁ hj₁
          have hLI : L ⊆ J₁ := (subset_insert j L).trans hL
          have hsub : J₂ ∪ L ⊆ J := union_subset h₂ (hLI.trans h₁)
          have hjout : j ∉ J₂ ∪ L := by
            rw [mem_union]
            exact fun h => h.elim (fun h => (mem_sdiff.mp h).2 (mem_inter.mp hj₁).2) hj
          have hlt : (J₂ ∪ L).card < n := by
            rw [← hn]
            exact card_lt_card ⟨hsub,fun hh => hjout (hh hjJ)⟩
          have hIH := ih _ hlt _ rfl (hsub.trans hJ) j (hJ hjJ) hjout
          have hxj : 0 ≤ 1-x j := by linarith only [(hx j (hJ hjJ)).2]
          rw [prod_insert hj,show J₂ ∪ insert j L = insert j (J₂ ∪ L) by
            ext k; simp only [mem_union,mem_insert]; tauto,hstep,mul_assoc]
          exact (mul_le_mul_of_nonneg_left (ihL hLI) hxj).trans (by linarith only [hIH])
      have hsum : (∑ j ∈ J₁, x j) ≤ 1/2 := by
        refine (sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (hnear i hi)
        · intro j hj
          exact mem_inter.mpr ⟨hJ (mem_inter.mp hj).1,(mem_inter.mp hj).2⟩
        · intro j hj _
          exact (hx j (mem_inter.mp hj).1).1
      have hprod : (1/2 : ℝ) ≤ ∏ j ∈ J₁, (1-x j) :=
        (by linarith only [hsum] : (1/2 : ℝ) ≤ 1-∑ j ∈ J₁, x j).trans
        (one_sub_sum_le_product J₁ x (fun j hj => ⟨(hx j (hJ (h₁ hj))).1,(hx j (hJ (h₁ hj))).2.le⟩))
      have hc := hcost J₁ Subset.rfl
      rw [hjoin] at hc
      calc
        _ ≤ (x i/2)*P J₂ := hbound
        _ = x i*((1/2)*P J₂) := by ring
        _ ≤ x i*P J := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hprod (hP J₂)).trans hc) (hx i hi).1
  have hpos (J : Finset I) (hJ : J ⊆ events) : 0 < P J := by
    induction J using Finset.induction_on with
    | empty =>
      have hbase : P ∅ = 1 := by simp [P,pProb,pE_const hp]
      rw [hbase]
      norm_num
    | @insert j J hj ih =>
      have hpJ := ih ((subset_insert j J).trans hJ)
      have hjE := hJ (mem_insert_self _ _)
      have hctl := hcontrol J.card J rfl ((subset_insert j J).trans hJ) j hjE hj
      rw [hstep]
      have ht : 0 < (1-x j)*P J := mul_pos (sub_pos.mpr (hx j hjE).2) hpJ
      linarith only [ht,hctl]
  exact hpos events Subset.rfl

end DLP.Round11

#print axioms DLP.Round11.weighted_local_lemma
