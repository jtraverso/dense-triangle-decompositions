module

public import PublishedLeeReserveSampling
public import R11CoverConflictBudget
public import DLP.LocalCounts

@[expose] public section

namespace DLP.Round16
open Finset Round11 DLP.Published.Lee SimpleGraph

noncomputable section
open Classical

set_option maxHeartbeats 3200000 in
/-- One fixed sample controls the reserve degree and the number of
available two-edge extensions of every requested edge. The input
candidate sets may have already excluded the switch. -/
theorem select_sparse_reserve {V : Type*} [Fintype V]
    (E tests : Finset (Sym2 V)) (candidate : Sym2 V → Finset V) (u v : Sym2 V → V)
    (hE : ∀ a, (E.filter (fun e => a ∈ e)).card ≤ Fintype.card V)
    (hne : ∀ e ∈ tests, u e ≠ v e)
    (hside : ∀ e ∈ tests, ∀ w ∈ candidate e, w ≠ u e ∧ w ≠ v e ∧ reserveSides (u e) (v e) w ⊆ E)
    (p θ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hbudget : 2 * ((Fintype.card V : ℝ) + tests.card) * Real.exp (-(θ^2*Fintype.card V/8)) < 1) :
    ∃ X ⊆ E,
      (∀ a, ((X.filter (fun e => a ∈ e)).card : ℝ) ≤ (p+θ)*Fintype.card V) ∧
      ∀ e ∈ tests, p^2*(candidate e).card - θ*Fintype.card V ≤
        ((candidate e).filter (fun w => reserveSides (u e) (v e) w ⊆ X)).card := by
  let stars (a : V) := E.filter (fun e => a ∈ e)
  let pools (e : Sym2 V) := (candidate e).image (reserveSides (u e) (v e))
  let F : V ⊕ Sym2 V → Finset (Finset (Sym2 V))
    | .inl a => (stars a).image fun e => {e}
    | .inr e => pools e
  let S := (univ : Finset V).disjSum tests
  have hsplit {e : Sym2 V} (he : e ∈ tests) {w z : V} (hw : w ∈ candidate e) (hz : z ∈ candidate e)
      (hwz : w ≠ z) : Disjoint (reserveSides (u e) (v e) w) (reserveSides (u e) (v e) z) := by
    obtain ⟨hwu,hwv,_⟩ := hside e he w hw
    obtain ⟨hzu,hzv,_⟩ := hside e he z hz
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [reserveSides,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;>
      simp only [Sym2.eq_iff] at hb <;> aesop
  have htwo {e : Sym2 V} (he : e ∈ tests) {w : V} (hw : w ∈ candidate e) :
      (reserveSides (u e) (v e) w).card = 2 := by
    obtain ⟨hwu,hwv,_⟩ := hside e he w hw
    unfold reserveSides
    apply card_pair
    intro h
    exact (Sym2.eq_iff.mp h).elim (fun h => hne e he h.1) (fun h => hwu h.1.symm)
  have hinj {e : Sym2 V} (he : e ∈ tests) : Set.InjOn (reserveSides (u e) (v e)) (candidate e) := by
    intro w hw z hz heq
    by_contra hne
    have hd := hsplit he hw hz hne
    rw [← heq,disjoint_self] at hd
    have hc := htwo he hw
    simp [hd] at hc
  obtain ⟨W,hW⟩ := sample_reserve_patterns p θ hp hp' hθ hθ' S F (N := Fintype.card V) (by
    rintro (a | e) _
    · exact card_image_le.trans (hE a)
    · exact card_image_le.trans (card_le_univ (candidate e))) (by
    rintro (a | e) h j hj
    · obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      simp
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      exact (htwo (inr_mem_disjSum.mp h) hw).le) (by
    rintro (a | e) h b hb d hd hne
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hb
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hd
      change Disjoint ({b} : Finset (Sym2 V)) {d}
      simpa using (show b ≠ d from fun h => hne (congrArg singleton h))
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
      exact hsplit (inr_mem_disjSum.mp h) hw hz (fun h => hne (congrArg (reserveSides (u e) (v e)) h)))
    (by simpa [S,Nat.cast_add] using hbudget)
  let X := W ∩ E
  refine ⟨X,inter_subset_right,?_,?_⟩
  · intro a
    have hi : Sum.inl a ∈ S := inl_mem_disjSum.mpr (mem_univ _)
    have h := (abs_le.mp (hW _ hi)).2
    change countPattern ((stars a).image fun e => ({e} : Finset (Sym2 V))) W - _ ≤ _ at h
    have hcount : ((stars a).image fun e => ({e} : Finset (Sym2 V))).filter (· ⊆ W) =
        (X.filter (fun e => a ∈ e)).image (fun e => ({e} : Finset (Sym2 V))) := by
      ext U
      simp only [mem_filter,mem_image,stars,X,mem_inter]
      constructor
      · rintro ⟨⟨e,⟨he,ha⟩,rfl⟩,hw⟩
        exact ⟨e,⟨⟨singleton_subset_iff.mp hw,he⟩,ha⟩,rfl⟩
      · rintro ⟨e,⟨⟨hw,he⟩,ha⟩,rfl⟩
        exact ⟨⟨e,⟨he,ha⟩,rfl⟩,singleton_subset_iff.mpr hw⟩
    have hinj' : Function.Injective (fun e : Sym2 V => ({e} : Finset (Sym2 V))) := fun _ _ h => by simpa using h
    simp only [F,countPattern,S07V24.ccount,id_eq,hcount,card_image_of_injective _ hinj',sum_image hinj'.injOn,
      card_singleton,pow_one,sum_const,nsmul_eq_mul] at h
    have hd : ((stars a).card : ℝ) ≤ Fintype.card V := by exact_mod_cast hE a
    linarith only [h,mul_le_mul_of_nonneg_right hd hp]
  · intro e he
    have h := (abs_le.mp (hW (.inr e) (inr_mem_disjSum.mpr he))).1
    have hcount : (pools e).filter (· ⊆ W) =
        ((candidate e).filter (fun w => reserveSides (u e) (v e) w ⊆ X)).image (reserveSides (u e) (v e)) := by
      ext U
      simp only [pools,mem_filter,mem_image]
      constructor
      · rintro ⟨⟨w,hw,rfl⟩,hW⟩
        exact ⟨w,⟨hw,fun b hb => mem_inter.mpr ⟨hW hb,(hside e he w hw).2.2 hb⟩⟩,rfl⟩
      · rintro ⟨w,⟨hw,hX⟩,rfl⟩
        exact ⟨⟨w,hw,rfl⟩,hX.trans inter_subset_left⟩
    simp only [F,countPattern,S07V24.ccount,id_eq,hcount] at h
    rw [card_image_of_injOn (hinj he |>.mono (filter_subset _ _))] at h
    have hm : (∑ b ∈ pools e, p ^ b.card) = (candidate e).card * p^2 := by
      rw [show pools e = _ from rfl,sum_image (hinj he)]
      rw [sum_congr rfl (fun w hw => congrArg (fun k => p^k) (htwo he hw))]
      simp
    rw [hm] at h
    linarith

set_option maxHeartbeats 2100000 in
/-- A sampled reserve avoids the protected switch and keeps a uniform
supply of permitted common-neighbor pairs on each original edge. -/
theorem select_host_reserve {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (P : SimpleGraph V) [DecidableRel P.Adj] (d : ℕ) (hP : ∀ v, (P.neighborFinset v).card ≤ d)
    (p θ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hbudget : 2*(C.order + C.order^2)*Real.exp (-(θ^2*C.order/8)) < 1) :
    ∃ X ⊆ C.graph.edgeFinset \ P.edgeFinset,
      (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ (p+θ)*C.order) ∧
      ∀ u v, C.graph.Adj u v → p^2*((11/20 : ℝ)*C.order - 2*d)-θ*C.order ≤
        ((C.link u v).filter (fun w => reserveSides u v w ⊆ X)).card := by
  let E := C.graph.edgeFinset \ P.edgeFinset
  let tests := C.graph.edgeFinset
  have hlabel (e : Sym2 V) : ∃ u v : V, s(u,v) = e := by
    induction e using Sym2.ind
    exact ⟨_,_,rfl⟩
  choose a b hab using hlabel
  let cand (e : Sym2 V) := C.link (a e) (b e) \ (P.neighborFinset (a e) ∪ P.neighborFinset (b e))
  have hadj (e : Sym2 V) (he : e ∈ tests) : C.graph.Adj (a e) (b e) := by
    rw [← hab e] at he
    exact mem_edgeFinset.mp he
  have hdeg (v : V) : (E.filter (fun e => v ∈ e)).card ≤ Fintype.card V := by
    refine (card_le_card (filter_subset_filter _ (sdiff_subset : E ⊆ tests))).trans ?_
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]
    exact card_le_univ _
  have hside (e : Sym2 V) (_ : e ∈ tests) (w : V) (hw : w ∈ cand e) :
      w ≠ a e ∧ w ≠ b e ∧ reserveSides (a e) (b e) w ⊆ E := by
    obtain ⟨hw,hwP⟩ := mem_sdiff.mp hw
    have ht := C.mem_link.mp hw
    have h := C.tri_adj ht
    have hn := C.tri_ne ht
    refine ⟨hn.2.1.symm,hn.2.2.symm,?_⟩
    intro f hf
    simp only [reserveSides,mem_insert,mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr h.2.1,fun hg => hwP
        (mem_union_left _ ((P.mem_neighborFinset _ _).mpr (mem_edgeFinset.mp hg)))⟩
    · exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr h.2.2,fun hg => hwP
        (mem_union_right _ ((P.mem_neighborFinset _ _).mpr (mem_edgeFinset.mp hg)))⟩
  have htests : tests.card ≤ (Fintype.card V)^2 := by
    let T := (univ : Finset (V × V)).image fun ab => s(ab.1,ab.2)
    have ht : tests ⊆ T := fun e _ => mem_image.mpr ⟨(a e,b e),mem_univ _,hab e⟩
    exact (card_le_card ht).trans (card_image_le.trans (by simp [Fintype.card_prod,pow_two]))
  have hb' : 2*((Fintype.card V : ℝ)+tests.card)*Real.exp (-(θ^2*Fintype.card V/8)) < 1 := by
    have ht : (tests.card : ℝ) ≤ C.order^2 := by unfold Complex.order; exact_mod_cast htests
    exact (mul_le_mul_of_nonneg_right (by change 2*(C.order + tests.card) ≤ _; linarith)
      (Real.exp_pos _).le).trans_lt hbudget
  obtain ⟨X,hX,hDX,hCX⟩ := select_sparse_reserve E tests cand a b hdeg (fun e he => (hadj e he).ne) hside
    p θ hp hp' hθ hθ' hb'
  refine ⟨X,hX,hDX,?_⟩
  intro u v huv
  let e := s(u,v)
  have he : e ∈ tests := mem_edgeFinset.mpr huv
  have hcoef : (11/20 : ℝ) ≤ 1-2*d₁-d₂ := by linarith
  have hlink := (mul_le_mul_of_nonneg_right hcoef C.order_nonneg).trans (C.link_card_lower hd (hadj e he))
  have hlose : ((P.neighborFinset (a e) ∪ P.neighborFinset (b e)).card : ℝ) ≤ 2*d := by
    exact_mod_cast ((card_union_le _ _).trans (by have ha := hP (a e); have hb := hP (b e); omega))
  have hcard : (11/20 : ℝ)*C.order-2*d ≤ (cand e).card := by
    have h := card_sdiff_lower (C.link (a e) (b e)) (P.neighborFinset (a e) ∪ P.neighborFinset (b e))
    change (C.link (a e) (b e)).card - ((P.neighborFinset (a e) ∪ P.neighborFinset (b e)).card : ℝ) ≤ (cand e).card at h
    linarith only [hlink,hlose,h]
  have hsub : ((cand e).filter (fun w => reserveSides (a e) (b e) w ⊆ X)) ⊆
      (C.link u v).filter (fun w => reserveSides u v w ⊆ X) := by
    intro w hw
    obtain ⟨hw,hXw⟩ := mem_filter.mp hw
    have hw' := (mem_sdiff.mp hw).1
    have h : s(a e,b e) = s(u,v) := hab e
    rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact mem_filter.mpr ⟨by simpa only [ha,hb] using hw',by simpa only [ha,hb] using hXw⟩
    · exact mem_filter.mpr ⟨by simpa only [ha,hb,C.link_comm v u] using hw',
        by simpa only [ha,hb,reserveSides,Finset.pair_comm] using hXw⟩
  have hh := mul_le_mul_of_nonneg_left hcard (sq_nonneg p)
  have hCX := hCX e he
  have ho : (Fintype.card V : ℝ) = C.order := rfl
  rw [ho] at hCX
  refine (show p^2*((11/20 : ℝ)*C.order-2*d)-θ*C.order ≤ _ from (sub_le_sub_right hh _).trans hCX).trans ?_
  exact_mod_cast card_le_card hsub

end
end DLP.Round16

#print axioms DLP.Round16.select_sparse_reserve
#print axioms DLP.Round16.select_host_reserve
