import Proof

set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace DLP.PaperD.Below
open Finset SimpleGraph TypedTriangle ComplexIncidence OptimizedAnalytic R10 Round8 Round11 Round14
  Round16 DLP.Published.Lee Filter Pseudorandom
open scoped Topology

theorem sample_below {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (_h₂ : 0 ≤ d₂) (hreg : 2*d₁+d₂ ≤ 9/16)
    (P : SimpleGraph V) [DecidableRel P.Adj] (d : ℕ) (hP : ∀ v, (P.neighborFinset v).card ≤ d)
    (p θ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hbudget : 2*(C.order + C.order^2)*Real.exp (-(θ^2*C.order/8)) < 1) :
    ∃ X ⊆ C.graph.edgeFinset \ P.edgeFinset,
      (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ (p+θ)*C.order) ∧
      ∀ u v, C.graph.Adj u v → p^2*((7/16 : ℝ)*C.order - 2*d)-θ*C.order ≤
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
  have hcoef : (7/16 : ℝ) ≤ 1-2*d₁-d₂ := by linarith
  have hlink := (mul_le_mul_of_nonneg_right hcoef C.order_nonneg).trans (C.link_card_lower hd (hadj e he))
  have hlose : ((P.neighborFinset (a e) ∪ P.neighborFinset (b e)).card : ℝ) ≤ 2*d := by
    exact_mod_cast ((card_union_le _ _).trans (by have ha := hP (a e); have hb := hP (b e); omega))
  have hcard : (7/16 : ℝ)*C.order-2*d ≤ (cand e).card := by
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
  refine (show p^2*((7/16 : ℝ)*C.order-2*d)-θ*C.order ≤ _ from (sub_le_sub_right hh _).trans hCX).trans ?_
  exact_mod_cast card_le_card hsub

theorem power_sample_below (ζ : ℝ) (hζ : 0 < ζ) (hζ₁ : ζ < 1/4) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
      N ≤ Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₂ → 2*d₁+d₂ ≤ 9/16 →
      ∃ X ⊆ C.graph.edgeFinset,
        (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ 2*C.order^(1-ζ)) ∧
        ∀ u v, C.graph.Adj u v → C.order^(1-2*ζ)/4 ≤
          ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card := by
  have htail := eventually_polynomial_exp_rpow_lt (a := 1-4*ζ) (c := 1/2048) (ε := 1)
    (by linarith) (by norm_num) (by norm_num) 2 4
  have htail' := htail.natCast_atTop
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp htail'
  refine ⟨max N₀ 1,?_⟩
  intro V _ C d₁ d₂ hN hd h₂ hreg
  have hn : (1 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_right N₀ 1).trans hN
  have hn₀ : 0 < C.order := by linarith
  let p := C.order^(-ζ)
  let θ := p^2/16
  have hp : 0 < p := Real.rpow_pos_of_pos hn₀ _
  have hp₁ : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθp : θ ≤ p := by
    dsimp [θ]
    nlinarith [mul_le_mul_of_nonneg_left hp₁ hp.le]
  have hprod : p*C.order = C.order^(1-ζ) := by
    rw [show 1-ζ = -ζ+1 by ring,Real.rpow_add hn₀,Real.rpow_one]
  have hprodK (k : ℕ) : p^k*C.order = C.order^((-ζ)*(k : ℝ)+1) := calc
    _ = C.order^((-ζ)*(k : ℝ))*C.order := by
      dsimp [p]
      rw [Real.rpow_mul hn₀.le,Real.rpow_natCast]
    _ = C.order^((-ζ)*(k : ℝ))*C.order^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_add hn₀ _ _).symm
  have hprod₂ : p^2*C.order = C.order^(1-2*ζ) := by
    rw [hprodK]
    congr 1
    norm_num; ring
  have hpow : θ^2*C.order/8 = (1/2048)*C.order^(1-4*ζ) := calc
    _ = (1/2048)*(p^4*C.order) := by dsimp [θ]; ring
    _ = _ := by
      rw [hprodK]
      congr 1
      norm_num; ring
  have hbudget : 2*(C.order+C.order^2)*Real.exp (-(θ^2*C.order/8)) < 1 := by
    rw [hpow]
    have hb : 4*C.order^2*Real.exp (-((1/2048)*C.order^(1-4*ζ))) < 1 :=
      hN₀ _ ((le_max_left _ _).trans hN)
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans_lt hb
    nlinarith [mul_le_mul_of_nonneg_left hn hn₀.le]
  obtain ⟨X,hX,hDeg,hCand⟩ := sample_below C hd h₂ hreg ⊥ 0 (by simp) p θ hp.le hp₁ hθ (hθp.trans hp₁) hbudget
  refine ⟨X,hX.trans sdiff_subset,?_,?_⟩
  · intro v
    calc
      _ ≤ (p+θ)*C.order := hDeg v
      _ ≤ (p+p)*C.order := mul_le_mul_of_nonneg_right (add_le_add_right hθp _) hn₀.le
      _ = _ := by rw [← hprod]; ring
  · intro u v huv
    have hy := hCand u v huv
    rw [← hprod₂]
    dsimp [θ] at hy
    norm_num at hy
    linarith only [hy,show 0 ≤ p^2*C.order by positivity]

#print axioms DLP.PaperD.Below.power_sample_below

/-- If every class of a partition permits deletion of its negative coordinates,
    then uniform bounded weights realize a whole box of exact demands.  The loss
    on each surviving edge may be as large as r/4. -/
theorem demand_box {E T I : Type} [Fintype E] [Fintype T] [Fintype I]
    (L : (T → ℝ) →ₗ[ℝ] (E → ℝ)) (color : E → I) {r B : ℝ}
    (hr : 0 < r) (hk : (Fintype.card I : ℝ) * r = 1/2)
    (oracle : ∀ (i : I) (D : E → Prop), (∀ e, D e → color e = i) →
      ∃ w : T → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ B) ∧
        ∀ e, (D e → L w e = 0) ∧ (¬D e → 1+3*r/4 ≤ L w e ∧ L w e ≤ 1+r))
    (b : E → ℝ) (hb : ∀ e, |b e - 1| ≤ r/2) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ B) ∧ L w = b := by
  let K := Set.Icc (0 : T → ℝ) (fun _ => B)
  suffices b ∈ L '' K by
    obtain ⟨w,hw,he⟩ := this
    exact ⟨w,fun t => ⟨hw.1 t,hw.2 t⟩,he⟩
  by_contra h
  have hcv : Convex ℝ (L '' K) := (convex_Icc _ _).linear_image L
  have hcl : IsClosed (L '' K) :=
    (isCompact_Icc.image L.continuous_of_finiteDimensional).isClosed
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_closed_point hcv hcl h
  let basis (e : E) : E → ℝ := fun z => if e = z then 1 else 0
  let y (e : E) := f (basis e)
  have heval (x : E → ℝ) : f x = ∑ e, x e * y e := by
    have hex : (∑ e, x e • basis e) = x := by
      ext z
      simp [Finset.sum_apply,basis]
    calc
      _ = f (∑ e, x e • basis e) := congrArg f hex.symm
      _ = _ := by simp [map_sum, y]
  let D (i : I) (e : E) := color e = i ∧ y e < 0
  choose w hw hL using fun i => oracle i (D i) (fun _ h => h.1)
  have hcard : 0 < Fintype.card I := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,zero_mul] at hk
    norm_num at hk
  let : Nonempty I := Fintype.card_pos_iff.mp hcard
  have hlt : (∑ i, f (L (w i))) < ∑ _i : I, f b := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    exact (hf _ ⟨w i,⟨fun t => (hw i t).1,fun t => (hw i t).2⟩,rfl⟩).trans hu
  simp only [heval] at hlt
  apply (not_le_of_gt hlt)
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hb e)
  by_cases hy : y e < 0
  · rw [← sum_mul,← sum_mul]
    apply mul_le_mul_of_nonpos_right _ hy.le
    calc
      _ ≤ ∑ i : I, (1+r - if color e = i then 1+r else 0) := by
        refine sum_le_sum fun i _ => ?_
        by_cases he : color e = i
        · rw [ite_eq_left he,sub_self,(hL i e).1 ⟨he,hy⟩]
        · rw [ite_eq_right he,sub_zero]
          exact ((hL i e).2 (fun h => he h.1)).2
      _ ≤ _ := by
        rw [sum_sub_distrib]
        simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
        nlinarith only [hk,hr,mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
  · refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (le_of_not_gt hy)
    have hh := ((hL i e).2 (fun h => hy h.2)).1
    linarith

#print axioms DLP.PaperD.Below.demand_box

/- Adapted from R10 and MixedGibbs. Apply Markov once, to the sum
   of the absolute endpoint potentials, retaining the bound log 4. -/
section
private theorem below_large_coordinates_card {T : Type*} [DecidableEq T]
    (F : Finset T) (w : T → ℝ) {n s : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s)
    (hbudget : ∑ t ∈ F, |w t| ≤ n*s) :
    ((F.filter fun t => 8*s < |w t|).card : ℝ) ≤ n/8 := by
  classical
  let B := F.filter fun t => 8*s < |w t|
  have sub : B ⊆ F := filter_subset _ _
  rcases eq_or_lt_of_le hs with hs0 | hsp
  · subst s
    have hB : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hlarge := (mem_filter.mp ht).2
      have hsmall := (single_le_sum (f := fun t => |w t|)
        (fun j _ => abs_nonneg (w j)) (sub ht)).trans hbudget
      linarith only [hlarge,hsmall]
    change (B.card : ℝ) ≤ n/8
    rw [hB, card_empty, Nat.cast_zero]
    linarith
  · have hc : (B.card : ℝ)*(8*s) ≤ n*s := calc
      _ = ∑ _t ∈ B, 8*s := by simp
      _ ≤ ∑ t ∈ B, |w t| := sum_le_sum fun _ ht => (mem_filter.mp ht).2.le
      _ ≤ ∑ t ∈ F, |w t| := sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => abs_nonneg (w t))
      _ ≤ _ := hbudget
    change (B.card : ℝ) ≤ n/8
    apply (mul_le_mul_iff_of_pos_right hsp).mp
    nlinarith only [hc]


theorem below_potential_le_log_four_of_endpoint_budgets {T : Type*} [Fintype T] [DecidableEq T]
    (F : Finset T) (u v : T → ℝ) (potential : ℝ) {n s₁ s₂ : ℝ}
    (hn : 0 < n) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hF : (7/16 : ℝ)*n ≤ F.card)
    (h₁ : ∑ t ∈ F, |u t| ≤ n*s₁) (h₂ : ∑ t ∈ F, |v t| ≤ n*s₂)
    (hload : ∑ t ∈ F, Real.exp (potential+u t+v t) ≤ n) :
    potential ≤ Real.log 4 + 8*(s₁+s₂) := by
  classical
  let w (t : T) := |u t| + |v t|
  let B := F.filter fun t => 8*(s₁+s₂) < |w t|
  let Q := F \ B
  have hw : ∑ t ∈ F, |w t| ≤ n*(s₁+s₂) := by
    have h (t : T) : |w t| = |u t| + |v t| := abs_of_nonneg (by unfold w; positivity)
    simp only [h,sum_add_distrib,mul_add]
    exact add_le_add h₁ h₂
  have hB : (B.card : ℝ) ≤ n/8 :=
    below_large_coordinates_card F w hn.le (add_nonneg hs₁ hs₂) hw
  have hQ : n/4 ≤ (Q.card : ℝ) := by
    have h := card_sdiff_lower F B
    change (F.card : ℝ) - B.card ≤ Q.card at h
    linarith only [h,hF,hB,hn.le]
  have hterm (t : T) (ht : t ∈ Q) :
      Real.exp (potential-8*(s₁+s₂)) ≤ Real.exp (potential+u t+v t) := by
    obtain ⟨htF,htbad⟩ := mem_sdiff.mp ht
    have hu : ¬ 8*(s₁+s₂) < |w t| := fun h => htbad (mem_filter.mpr ⟨htF,h⟩)
    apply Real.exp_le_exp.mpr
    have hx := le_of_not_gt hu
    unfold w at hx
    linarith only [hx,le_abs_self (|u t|+|v t|),neg_le_abs (u t),neg_le_abs (v t)]
  have he : n/4*Real.exp (potential-8*(s₁+s₂)) ≤ n := calc
    _ ≤ (Q.card : ℝ)*Real.exp (potential-8*(s₁+s₂)) :=
      mul_le_mul_of_nonneg_right hQ (Real.exp_pos _).le
    _ = ∑ _t ∈ Q, Real.exp (potential-8*(s₁+s₂)) := by simp
    _ ≤ ∑ t ∈ Q, Real.exp (potential+u t+v t) := sum_le_sum hterm
    _ ≤ ∑ t ∈ F, Real.exp (potential+u t+v t) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun t _ _ => (Real.exp_pos _).le)
    _ ≤ _ := hload
  have hexp : Real.exp (potential-8*(s₁+s₂)) ≤ 4 := by
    apply (mul_le_mul_iff_of_pos_left hn).mp
    nlinarith only [he]
  have hlog := Real.exp_le_exp.mp (hexp.trans_eq (Real.exp_log (by norm_num : (0:ℝ)<4)).symm)
  linarith only [hlog]

variable {V : Type*} [Fintype V]
private theorem below_link (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (_h₂ : 0 ≤ d₂) (hregion : d₁+d₂ ≤ 9/32)
    (u v : V) (huv : C.graph.Adj u v) :
    (7/16:ℝ)*C.order ≤ (C.link u v).card ∧
    (11/20:ℝ)*C.degree u ≤ (C.link u v).card := by
  have hi : C.degree u + C.degree v - C.order ≤ ((C.common u v).card : ℝ) :=
    card_inter_lower (C.nbrs u) (C.nbrs v)
  have he : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card :=
    by exact_mod_cast C.missing_card_add_link u v
  constructor <;> linarith only [hi,he,hC.degree u,hC.degree v,hC.missing u v huv,
    C.order_nonneg, Nat.cast_nonneg (α := ℝ) (C.missing u v).card,
    mul_le_mul_of_nonneg_right hregion C.order_nonneg]

theorem below_physical_link_inversion (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hregion : d₁+d₂ ≤ 9/32)
    (u : V) (label : StarNeighbor C u → ℝ) :
    (∑ a, |label a|) ≤ (48/C.order) *
      ∑ a, ∑ b ∈ (physicalLink C u).neighborFinset a, |label a+label b| := by
  have hn := C.order_pos u
  have hd : 30*C.order ≤ 48*C.degree u := by
    linarith [hC.degree u,mul_nonneg h₂ hn.le,mul_le_mul_of_nonneg_right hregion hn.le]
  have hp : 0 < C.degree u := by linarith
  have hsize : (Fintype.card (StarNeighbor C u) : ℝ) ≤ C.degree u := by
    simp only [StarNeighbor, Fintype.card_coe, Complex.degree, le_refl]
  have hdeg (a : StarNeighbor C u) :
      11/20*C.degree u ≤ (((physicalLink C u).neighborFinset a).card : ℝ) := by
    rw [physicalLink_card]
    exact (below_link C hC h₂ hregion u a.val (C.mem_nbrs.mp a.property)).2
  apply (dense_link_inversion (physicalLink C u) label hp hsize hdeg).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ hp hn]
  linarith

theorem below_physical_potential_le_of_star_bounds (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁+d₂ ≤ 9/32)
    (m : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hm : ∀ t, 0 < m t) (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    (u v : V) (huv : C.graph.Adj u v) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hu : ∑ z ∈ C.nbrs u, |physicalPotential C p u z| ≤ C.order*s₁)
    (hv : ∑ z ∈ C.nbrs v, |physicalPotential C p v z| ≤ C.order*s₂) :
    physicalPotential C p u v ≤ Real.log 4+8*(s₁+s₂) := by

  let e : UnorderedEdge C := ⟨s(u,v),mem_edgeFinset.mpr huv⟩
  have hF := (below_link C hC h₂ hregion u v huv).1
  have hs (w : V) (hw : w ∈ C.link u v) :
      Real.exp (physicalPotential C p u v+physicalPotential C p u w+
        physicalPotential C p v w) = m (extensionFace C u v w hw) := by
    have ht : C.Tri u v w := C.mem_link.mp hw
    rw [← face_potential_sum C p ht,← hg,Real.exp_log (hm _)]
    rfl
  apply below_potential_le_log_four_of_endpoint_budgets (C.link u v)
    (physicalPotential C p u) (physicalPotential C p v) (physicalPotential C p u v)
    (C.order_pos u) hs₁ hs₂ hF
  · exact (sum_le_sum_of_subset_of_nonneg
      ((C.link_subset_common u v).trans inter_subset_left) (fun _ _ _ => abs_nonneg _)).trans hu
  · exact (sum_le_sum_of_subset_of_nonneg
      ((C.link_subset_common u v).trans inter_subset_right) (fun _ _ _ => abs_nonneg _)).trans hv
  · calc
      _ = ∑ z ∈ (C.link u v).attach, Real.exp (physicalPotential C p u v+
          physicalPotential C p u z.val+physicalPotential C p v z.val) :=
        (sum_attach (C.link u v) (fun z => Real.exp (physicalPotential C p u v+
          physicalPotential C p u z+physicalPotential C p v z))).symm
      _ = ∑ z ∈ (C.link u v).attach, m (extensionFace C u v z.val z.property) :=
        sum_congr rfl (fun z _ => hs z.val z.property)
      _ ≤ C.order := le_of_eq ((sum_physical_link C u v huv m).symm.trans (hmLoad e))


theorem below_physical_local_log_budget (C : Complex V) {d₁ d₂ K : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁+d₂ ≤ 9/32)
    (seed m : Face C → ℝ) (p : UnorderedEdge C → ℝ) (hK : 1 ≤ K)
    (hs : ∀ t, 1/K ≤ seed t ∧ seed t ≤ K) (hm : ∀ t, 0 < m t)
    (hsLoad : ∀ e, ∑ t, unorderedMatrix C e t*seed t = C.order)
    (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e) (u : V) :
    (∑ t ∈ faceStar C u, |Real.log (m t)|) ≤
      K*((Real.log K+4)*(C.order^2/2)+K*(17*(∑ e, |p e|)))+
        (Real.log K+2)*(C.order^2/2) := by
  let s := averageIncidentPotential C p
  let q := starReference C u s p m
  let S := faceStar C u
  have hu := C.order_pos u
  have hdeg : C.degree u ≤ C.order := by
    unfold Complex.degree Complex.order
    exact_mod_cast card_le_univ (C.nbrs u)
  have hprod : C.degree u*C.order/2 ≤ C.order^2/2 := by
    have h := mul_le_mul_of_nonneg_right hdeg hu.le
    nlinarith only [h]
  have hsize : (Fintype.card (↥S) : ℝ) ≤ C.order^2/2 := by
    rw [Fintype.card_coe]
    have h := star_card_le_normalized_budget C u
    rw [incident_indicator_sum C u] at h
    exact h.trans hprod
  have hmass (w : Face C → ℝ) (hw : ∀ e, ∑ t, unorderedMatrix C e t*w t = C.order) :
      (∑ t : ↥S, w t.val) ≤ C.order^2/2 := by
    calc
      _ = ∑ t ∈ S, w t := by simpa only [attach_eq_univ] using (sum_attach S w)
      _ = C.degree u*C.order/2 := by
        change (∑ t ∈ faceStar C u, w t) = _
        rw [normalized_star_mass C u w hw,incident_indicator_sum C u]
      _ ≤ _ := hprod
  have hs' (v : V) : 0 ≤ s v := average_incident_potential_nonneg C p v
  have hstar (v : V) : (∑ a ∈ C.nbrs v, |physicalPotential C p v a|) ≤ C.order*s v := by
    dsimp [s,averageIncidentPotential]
    rw [mul_comm,div_mul_cancel₀ _ (C.order_pos v).ne']
  have hpu (a b : V) (hab : C.graph.Adj a b) :
      physicalPotential C p a b ≤ Real.log 4+8*(s a+s b) :=
    below_physical_potential_le_of_star_bounds C hC h₂ hregion m p hm hmLoad hg a b hab
      (hs' a) (hs' b) (hstar a) (hstar b)
  have hq (t : ↥S) : 0 < q t.val ∧ q t.val ≤ 4 := by
    refine ⟨mul_pos (hm _) (Real.exp_pos _),?_⟩
    obtain ⟨a,b,hT,hf⟩ := star_face_vertices C u t.val t.property
    have hval : t.val = (⟨{u,a,b},hT⟩ : Face C) := Subtype.ext hf
    rw [hval]
    exact star_reference_le_four C u s p m hm hg hpu hT
  have hlog : (∑ t : ↥S, max 0 (-Real.log (q t.val))) ≤ 17*(∑ e, |p e|) := by
    have h := star_reference_negative_log_budget C u s p m hs' hm hg
    change (∑ t ∈ S.attach, max 0 (-Real.log (q t.val))) ≤
      (∑ e, |p e|)+8*C.order*(∑ v, s v) at h
    have htotal := order_mul_sum_average_incident C p u
    change C.order*(∑ v, s v) = 2*(∑ e, |p e|) at htotal
    rw [attach_eq_univ,mul_assoc,htotal] at h
    nlinarith only [h]
  have hsPos (t : Face C) : 0 < seed t :=
    (by positivity : 0 < 1/K).trans_le (hs t).1
  have hkl :
      (∑ t : ↥S, generalizedKL (seed t.val) (m t.val)) ≤
        ∑ t : ↥S, generalizedKL (seed t.val) (q t.val) := by
    have h := physical_star_KL C u seed m (fun e => starReplacement u s e.val-p e)
      hsPos hm (fun e => (hsLoad e).trans (hmLoad e).symm)
    change (∑ t ∈ S, generalizedKL (seed t) (m t)) ≤
      ∑ t ∈ S, generalizedKL (seed t) (q t) at h
    simpa only [← sum_attach S (fun t => generalizedKL (seed t) (m t)),
      ← sum_attach S (fun t => generalizedKL (seed t) (q t)),attach_eq_univ] using h
  have h := local_absolute_log_budget
    (fun t : ↥S => seed t.val) (fun t : ↥S => m t.val) (fun t : ↥S => q t.val) hK
    (fun t => hs t.val) (fun t => hm t.val) hq hsize (hmass seed hsLoad) (hmass m hmLoad) hlog hkl
  calc
    _ = ∑ t : ↥S, |Real.log (m t.val)| := by
      symm
      simpa only [attach_eq_univ] using sum_attach S (fun t => |Real.log (m t)|)
    _ ≤ _ := h


private def below_orientedLinkFace (C : Complex V) (u : V) (a : StarNeighbor C u)
    (b : ↥((physicalLink C u).neighborFinset a)) : Face C :=
  ⟨{u,a.val,b.val.val}, ((physicalLink C u).mem_neighborFinset a b.val).mp b.property⟩

private theorem below_sum_oriented_link_faces (C : Complex V) (u : V) (w : Face C → ℝ) :
    (∑ a : StarNeighbor C u,
      ∑ b ∈ ((physicalLink C u).neighborFinset a).attach, w (below_orientedLinkFace C u a b)) =
      2*(∑ t ∈ faceStar C u, w t) := by
  have h := star_mass_pairing C u w
  rw [incident_sum_neighbors C u (fun e => ∑ t, unorderedMatrix C e t*w t)] at h
  calc
    _ = ∑ a ∈ (C.nbrs u).attach,
        physicalPotential C (fun e => ∑ t, unorderedMatrix C e t*w t) u a.val := by
      rw [attach_eq_univ]
      apply sum_congr rfl
      intro a _
      have ha := C.mem_nbrs.mp a.property
      rw [physicalPotential,dite_eq_left ha,sum_physical_link C u a.val ha w]
      let f (b : ↥((physicalLink C u).neighborFinset a)) : ↥(C.link u a.val) :=
        ⟨b.val.val,C.mem_link.mpr (((physicalLink C u).mem_neighborFinset a b.val).mp b.property)⟩
      apply sum_bij (fun b _ => f b)
      · intro b _
        exact mem_attach _ _
      · intro b _ c _ hbc
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun v : ↥(C.link u a.val) => v.val) hbc
      · intro v _
        have ht := C.mem_link.mp v.property
        let v' : StarNeighbor C u := ⟨v.val,C.mem_nbrs.mpr (C.tri_adj ht).2.1⟩
        let b : ↥((physicalLink C u).neighborFinset a) :=
          ⟨v', ((physicalLink C u).mem_neighborFinset a v').mpr ht⟩
        exact ⟨b,mem_attach _ _,Subtype.ext rfl⟩
      · intro b _
        rfl
    _ = _ := by rw [sum_attach (C.nbrs u)]; exact h


theorem below_incident_average_le_log_budget (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁+d₂ ≤ 9/32)
    (m : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e) (u : V) :
    C.order*(∑ a ∈ C.nbrs u, |physicalPotential C p u a|) ≤
      96*((∑ t ∈ faceStar C u, |Real.log (m t)|)+(∑ e, |p e|)) := by
  let label (a : StarNeighbor C u) := physicalPotential C p u a.val
  let z (t : Face C) :=
    |Real.log (m t)|+ (if h : t ∈ faceStar C u then |p (starOpposite C u ⟨t,h⟩)| else 0)
  have hi := below_physical_link_inversion C hC h₂ hregion u label
  have hpair :
      (∑ a, ∑ b ∈ (physicalLink C u).neighborFinset a, |label a+label b|) ≤
        2*(∑ t ∈ faceStar C u, z t) := by
    rw [← below_sum_oriented_link_faces C u z]
    apply sum_le_sum
    intro a _
    rw [← sum_attach ((physicalLink C u).neighborFinset a) (fun b => |label a+label b|)]
    apply sum_le_sum
    intro b _
    have hT : C.Tri u a.val b.val.val :=
      ((physicalLink C u).mem_neighborFinset a b.val).mp b.property
    let t := below_orientedLinkFace C u a b
    have ht : t ∈ faceStar C u :=
      mem_filter.mpr ⟨mem_univ _,by simp [t,below_orientedLinkFace]⟩
    have ho : starOpposite C u ⟨t,ht⟩ =
        ⟨s(a.val,b.val.val),mem_edgeFinset.mpr (C.tri_adj hT).2.2⟩ :=
      Subtype.ext (opposite_eq_on_triangle C u ⟨t,ht⟩ hT rfl)
    have hlog := hg t
    change Real.log (m t) = ∑ e, unorderedMatrix C e ⟨{u,a.val,b.val.val},hT⟩*p e at hlog
    rw [face_potential_sum C p hT] at hlog
    have hlast : physicalPotential C p a.val b.val.val = p (starOpposite C u ⟨t,ht⟩) := by
      rw [ho]
      simp only [physicalPotential,dite_eq_left (C.tri_adj hT).2.2]
    change |label a+label b.val| ≤ z t
    dsimp only [z]
    rw [dite_eq_left ht]
    have he : label a+label b.val = Real.log (m t)-p (starOpposite C u ⟨t,ht⟩) := by
      dsimp only [label]
      rw [hlog,hlast]
      ring
    rw [he,sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le (Real.log (m t)) (-p (starOpposite C u ⟨t,ht⟩))
  have hz :
      (∑ t ∈ faceStar C u, z t) ≤ (∑ t ∈ faceStar C u, |Real.log (m t)|)+(∑ e, |p e|) := by
    rw [← sum_attach (faceStar C u) z]
    have h :
        (∑ t ∈ (faceStar C u).attach, z t.val) =
          (∑ t ∈ (faceStar C u).attach, |Real.log (m t.val)|)+
            (∑ t ∈ (faceStar C u).attach, |p (starOpposite C u t)|) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun t _ => by simp only [z,dite_eq_left t.property])
    rw [h,sum_attach (faceStar C u) (fun t => |Real.log (m t)|)]
    linarith only [star_opposite_absolute_budget C u p]
  have hleft : (∑ a : StarNeighbor C u, |label a|) =
      ∑ a ∈ C.nbrs u, |physicalPotential C p u a| := by
    simpa only [attach_eq_univ] using
      (sum_attach (C.nbrs u) (fun a => |physicalPotential C p u a|))
  have hu := C.order_pos u
  have hscale := mul_le_mul_of_nonneg_left hi hu.le
  have hcancel : C.order*(48/C.order) = 48 := by field_simp [hu.ne']
  rw [hleft,← mul_assoc,hcancel] at hscale
  linarith only [hscale,hpair,hz]


private theorem below_matrix_nonneg (C : Complex V) (e : UnorderedEdge C) (t : Face C) :
    0 ≤ unorderedMatrix C e t := by
  unfold unorderedMatrix
  split <;> norm_num

private theorem below_gibbs_lower_potential_of_upper (C : Complex V) (m : Face C → ℝ)
    (p : UnorderedEdge C → ℝ) (hm : ∀ t, 0 < m t)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    {U : ℝ} (hU : ∀ e, p e ≤ U) (u : V) (e : UnorderedEdge C) :
    -2*U ≤ p e := by
  let A := unorderedMatrix C
  let F := (univ : Finset (UnorderedEdge C)).erase e
  have hon (t : Face C) (ht : A e t = 1) : Real.log (m t) ≤ p e+2*U := by
    have hsumA : (∑ j ∈ F, A j t)+1 = 3 := by
      rw [← ht,sum_erase_add _ _ (mem_univ e)]
      exact unordered_column_sum C t
    have hrem : (∑ j ∈ F, A j t*p j) ≤ (∑ j ∈ F, A j t)*U := by
      rw [sum_mul]
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hU j) (below_matrix_nonneg C j t))
    have hdecomp : (∑ j ∈ F, A j t*p j)+p e = Real.log (m t) := by
      rw [← one_mul (p e),← ht,sum_erase_add _ _ (mem_univ e)]
      exact (hg t).symm
    have htwo : (∑ j ∈ F, A j t) = 2 := by linarith only [hsumA]
    rw [htwo] at hrem
    linarith only [hrem,hdecomp]
  have hrow : C.order ≤ C.order*Real.exp (p e+2*U) := calc
    _ = ∑ t, A e t*m t := (hload e).symm
    _ ≤ ∑ t, A e t*Real.exp (p e+2*U) := by
      apply sum_le_sum
      intro t _
      have hcases : A e t = 0 ∨ A e t = 1 := by
        dsimp only [A,unorderedMatrix]
        split <;> simp
      rcases hcases with hzero | hone
      · simp only [hzero,zero_mul,le_refl]
      · have h := Real.exp_le_exp.mpr (hon t hone)
        rw [Real.exp_log (hm t)] at h
        simpa only [hone,one_mul] using h
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (unordered_row_sum C e) (Real.exp_pos _).le
  have h1 : 1 ≤ Real.exp (p e+2*U) :=
    (mul_le_mul_iff_of_pos_left (C.order_pos u)).mp (by simpa only [mul_one] using hrow)
  have hz := Real.exp_le_exp.mp (by simpa only [Real.exp_zero] using h1 :
    Real.exp 0 ≤ Real.exp (p e+2*U))
  linarith


def below_uniformPotentialBound (K L : ℝ) : ℝ :=
  Real.log 4+1536*(localLogBudgetFactor K L+L)


theorem below_physical_gibbs_uniform (C : Complex V) {d₁ d₂ K L : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : d₁+d₂ ≤ 9/32)
    (u₀ : V) (seed m : Face C → ℝ) (p : UnorderedEdge C → ℝ) (hK : 1 ≤ K)
    (hs : ∀ t, 1/K ≤ seed t ∧ seed t ≤ K) (hm : ∀ t, 0 < m t)
    (hsLoad : ∀ e, ∑ t, unorderedMatrix C e t*seed t = C.order)
    (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t = C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    (hbudget : (∑ e, |p e|) ≤ L*C.order^2) :
    (∀ e, -2*below_uniformPotentialBound K L ≤ p e ∧ p e ≤ below_uniformPotentialBound K L) ∧
    ∀ t, Real.exp (-6*below_uniformPotentialBound K L) ≤ m t ∧
      m t ≤ Real.exp (3*below_uniformPotentialBound K L) := by
  let D := localLogBudgetFactor K L
  let S := 96*(D+L)
  let U := below_uniformPotentialBound K L
  have hUeq : U = Real.log 4+16*S := by
    dsimp only [U,below_uniformPotentialBound,S,D]
    ring
  let s := averageIncidentPotential C p
  have hK' : 0 ≤ K := by linarith
  have hlocal (u : V) : (∑ t ∈ faceStar C u, |Real.log (m t)|) ≤ D*C.order^2 := by
    have h := below_physical_local_log_budget C hC h₂ hregion seed m p hK hs hm hsLoad hmLoad hg u
    have hb := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 17*K*K by positivity)
    dsimp only [D,localLogBudgetFactor]
    nlinarith only [h,hb]
  have hAve (u : V) : s u ≤ S := by
    have h := below_incident_average_le_log_budget C hC h₂ hregion m p hg u
    change ((∑ a ∈ C.nbrs u, |physicalPotential C p u a|)/C.order) ≤ S
    apply (div_le_iff₀ (C.order_pos u)).mpr
    apply (mul_le_mul_iff_of_pos_left (C.order_pos u)).mp
    dsimp only [S]
    linarith only [h,hlocal u,hbudget,
      (show C.order*(96*(D+L)*C.order) = 96*(D*C.order^2+L*C.order^2) by ring).le]
  have hstar (u : V) : (∑ v ∈ C.nbrs u, |physicalPotential C p u v|) ≤ C.order*s u := by
    dsimp [s,averageIncidentPotential]
    rw [mul_comm,div_mul_cancel₀ _ (C.order_pos u).ne']
  have hup (e : UnorderedEdge C) : p e ≤ U := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ a b =>
      have hab : C.graph.Adj a b := mem_edgeFinset.mp hj
      have h := below_physical_potential_le_of_star_bounds C hC h₂ hregion m p hm hmLoad hg a b hab
        (average_incident_potential_nonneg C p a) (average_incident_potential_nonneg C p b)
        (hstar a) (hstar b)
      rw [physicalPotential,dite_eq_left hab] at h
      change p ⟨s(a,b),hj⟩ ≤ U
      rw [hUeq]
      linarith only [h,hAve a,hAve b]
  have hlo := below_gibbs_lower_potential_of_upper C m p hm hmLoad hg hup u₀
  refine ⟨fun e => ⟨hlo e,hup e⟩,fun t => ?_⟩
  have hl : (-2*U)*3 ≤ Real.log (m t) := by
    rw [hg t,← unordered_column_sum C t, mul_sum]
    exact sum_le_sum (fun e _ => by
      rw [mul_comm (-2*U)]
      exact mul_le_mul_of_nonneg_left (hlo e) (below_matrix_nonneg C e t))
  have hu : Real.log (m t) ≤ 3*U := by
    rw [hg t,← unordered_column_sum C t,sum_mul]
    exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hup e) (below_matrix_nonneg C e t))
  constructor
  · have h := Real.exp_le_exp.mpr (show -6*U ≤ Real.log (m t) by linarith only [hl])
    simpa only [Real.exp_log (hm t)] using h
  · have h := Real.exp_le_exp.mpr hu
    simpa only [Real.exp_log (hm t)] using h


#print axioms DLP.PaperD.Below.below_physical_gibbs_uniform
end
end DLP.PaperD.Below
end
-- END CHECK
