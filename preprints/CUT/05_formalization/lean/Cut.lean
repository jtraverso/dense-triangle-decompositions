import Unified
import Install

set_option maxHeartbeats 3200000
noncomputable section
open Classical
namespace DLP.PaperD.Below
open Finset SimpleGraph TypedTriangle ComplexIncidence OptimizedAnalytic R10 Round8 Round11 Round14
  Round16 DLP.Published.Lee Filter Pseudorandom NashWilliams18
open scoped Topology

section
variable {V : Type} [Fintype V] [DecidableEq V]

def cutBound (C : Complex V) (ρ : ℝ) : Prop :=
  ∀ S, (cutSize C.graph S : ℝ) ≤ (1-ρ)*C.order^2/4

def loads (C : Complex V) : (Face C → ℝ) →ₗ[ℝ] (UnorderedEdge C → ℝ) where
  toFun w e := ∑ t, unorderedMatrix C e t * w t
  map_add' x y := by ext e; simp [mul_add,sum_add_distrib]
  map_smul' a x := by ext e; simp [mul_sum,mul_left_comm]

def trim (C : Complex V) (D : UnorderedEdge C → Prop) : SimpleGraph V where
  Adj u v := ∃ h : s(u,v) ∈ C.graph.edgeFinset, ¬D ⟨s(u,v),h⟩
  symm := ⟨by
    intro u v h
    let P (e : Sym2 V) := ∃ h : e ∈ C.graph.edgeFinset, ¬D ⟨e,h⟩
    change P s(v,u)
    rw [Sym2.eq_swap]
    exact h⟩
  loopless := ⟨by
    intro u hu
    obtain ⟨h,_⟩ := hu
    exact (show C.graph.Adj u u from mem_edgeFinset.mp h).ne rfl⟩

omit [DecidableEq V] in
lemma trim_le (C : Complex V) (D : UnorderedEdge C → Prop) : trim C D ≤ C.graph :=
  fun _ _ h => mem_edgeFinset.mp h.choose

lemma cut_mono (C : Complex V) (G : SimpleGraph V) [DecidableRel G.Adj] (hle : G ≤ C.graph)
    {ρ : ℝ} (hc : cutBound C ρ) (S : Finset V) :
    (cutSize G S : ℝ) ≤ (1-ρ)*(Fintype.card V : ℝ)^2/4 := by
  refine le_trans ?_ (hc S)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨h,h'⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_edgeFinset.mpr (edgeSet_mono hle (mem_edgeFinset.mp h)),h'⟩

lemma forbidden_bound (C : Complex V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hle : G ≤ C.graph) (u v : V) (huv : G.Adj u v) :
    ((G.cliqueFinset 3).filter (fun t => u ∈ t ∧ v ∈ t) \ C.faces).card ≤
      (C.missing u v).card := by
  refine (card_le_card (t := (C.missing u v).image (fun z => ({u,v,z} : Finset V))) ?_).trans card_image_le
  intro t ht
  obtain ⟨ht,hbad⟩ := mem_sdiff.mp ht
  obtain ⟨ht,hu,hv⟩ := mem_filter.mp ht
  have h3 := (mem_cliqueFinset_iff.mp ht).card_eq
  have hv' : v ∈ t.erase u := by simp [hv,huv.ne.symm]
  have hone : ((t.erase u).erase v).card = 1 := by
    rw [card_erase_of_mem hv',card_erase_of_mem hu,h3]
  obtain ⟨z,hz⟩ := card_eq_one.mp hone
  have he : ({u,v,z} : Finset V) = t := by
    rw [← hz,insert_erase hv',insert_erase hu]
  rw [← he] at ht hbad
  obtain ⟨_,hu',hv''⟩ := is3Clique_triple_iff.mp (mem_cliqueFinset_iff.mp ht)
  exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨C.mem_common.mpr ⟨hle hu',hle hv''⟩,
    fun h => hbad (C.mem_link.mp h)⟩,he⟩

/-- Keep precisely the surviving permitted triangles. -/
theorem restrict_regular (C : Complex V) (D : UnorderedEdge C → Prop)
    {d η r K : ℝ} (hd : C.Dense d η) (hr : 0 < r) (hK : 1 ≤ K)
    (hn : 0 < C.order) (hsmall : (1+r)*K*η ≤ r/4)
    (w : Finset V → ℝ) (hw : IsRegularFracDecomp (trim C D) K w) :
    ∃ f : Face C → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ (1+r)*K/C.order) ∧
      ∀ e, (D e → loads C f e = 0) ∧
        (¬D e → 1+3*r/4 ≤ loads C f e ∧ loads C f e ≤ 1+r) := by
  let G := trim C D
  let T := G.cliqueFinset 3
  let a (t : Finset V) := if t ∈ T then (1+r)*w t else 0
  have hkp : 0 < K := by linarith
  refine ⟨fun t => a t.val,fun t => ?_,?_⟩
  · dsimp only [a]
    split
    next h =>
      refine ⟨mul_nonneg (by positivity) (hw.1.1 _),?_⟩
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hw.2 _ h).2 (by positivity)
    next => exact ⟨le_rfl,by positivity⟩
  rintro ⟨e,he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : C.graph.Adj u v := mem_edgeFinset.mp he
    let R := T.filter (fun t => u ∈ t ∧ v ∈ t)
    have heq : loads C (fun t => a t.val) ⟨s(u,v),he⟩ =
        (1+r)*∑ t ∈ R ∩ C.faces, w t := by
      let j : Edge C := ⟨(u,v),huv⟩
      change (∑ t, unorderedMatrix C ⟨s(j.val.1,j.val.2),_⟩ t * a t.val) = _
      rw [unordered_load,load_eq_sum_faces,mul_sum]
      change (∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, a t) = _
      rw [show R ∩ C.faces = (C.faces.filter (fun t => u ∈ t ∧ v ∈ t)).filter (fun t => t ∈ T)
        from by ext t; simp only [R,mem_inter,mem_filter]; tauto]
      conv_rhs => rw [sum_filter]
    rw [heq]
    constructor
    · intro hD
      have hR : R = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht,hu,hv⟩ := mem_filter.mp ht
        have h : G.Adj u v := (mem_cliqueFinset_iff.mp ht).1 hu hv huv.ne
        obtain ⟨_,h⟩ := h
        exact h hD
      simp [hR]
    · intro hD
      have ha : G.Adj u v := ⟨he,hD⟩
      have hsum : ∑ t ∈ R, w t = 1 := hw.1.2 u v ha
      have hs : (∑ t ∈ R \ C.faces, w t) + (∑ t ∈ R ∩ C.faces, w t) = 1 :=
        (add_comm _ _).trans ((sum_inter_add_sum_sdiff R C.faces w).trans hsum)
      have hb : ((R \ C.faces).card : ℝ) ≤ η*C.order :=
        (Nat.cast_le.mpr (forbidden_bound C G (trim_le C D) u v ha)).trans (hd.missing u v huv)
      have hl : (1+r)*(∑ t ∈ R \ C.faces, w t) ≤ r/4 := calc
        _ ≤ (1+r)*(∑ _t ∈ R \ C.faces, K/C.order) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) (by positivity)
          exact (hw.2 _ (mem_filter.mp (mem_sdiff.mp ht).1).1).2
        _ ≤ (1+r)*(η*C.order*(K/C.order)) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity)) (by positivity)
        _ = (1+r)*K*η := by field_simp
        _ ≤ _ := hsmall
      have hz : 0 ≤ (1+r)*(∑ t ∈ R \ C.faces, w t) :=
        mul_nonneg (by positivity) (sum_nonneg fun t _ => hw.1.1 t)
      constructor <;> linarith only [hl,hz,congrArg (fun x : ℝ => (1+r)*x) hs]

#print axioms DLP.PaperD.Below.restrict_regular

def shade (l : ℕ) (V : Type) [Fintype V] : Sym2 V → ZMod l :=
  Sym2.lift ⟨fun u v => ((Fintype.equivFin V u).val : ZMod l) +
    ((Fintype.equivFin V v).val : ZMod l),fun _ _ => add_comm _ _⟩

omit [DecidableEq V] in
lemma class_size (l : ℕ) [NeZero l] (u : V) (i : ZMod l) :
    (univ.filter (fun v : V => shade l V s(u,v) = i)).card ≤ Fintype.card V / l + 1 := by
  let e := Fintype.equivFin V
  let S := univ.filter (fun v : V => shade l V s(u,v) = i)
  let f (v : V) := (e v).val / l
  have hinj : Set.InjOn f (S : Set V) := by
    intro x hx y hy hxy
    have h : ((e x).val : ZMod l) = ((e y).val : ZMod l) := by
      apply add_left_cancel (a := ((e u).val : ZMod l))
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hm := congrArg ZMod.val h
    simp only [ZMod.val_natCast] at hm
    apply e.injective
    apply Fin.ext
    change (e x).val / l = (e y).val / l at hxy
    exact (Nat.mod_add_div (e x).val l).symm.trans (by rw [hm,hxy,Nat.mod_add_div])
  have hsub : S.image f ⊆ range (Fintype.card V / l + 1) := by
    intro n hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (e x).isLt.le))
  have h := card_le_card hsub
  rwa [card_image_of_injOn hinj,card_range] at h

lemma trim_degree (C : Complex V) {d η : ℝ} (hd : C.Dense d η)
    {l : ℕ} [NeZero l] (i : ZMod l) (D : UnorderedEdge C → Prop)
    (hD : ∀ e, D e → shade l V e.val = i) (u : V) :
    (1-d)*C.order - (C.order/l+1) ≤ ((trim C D).degree u : ℝ) := by
  let S := univ.filter fun v : V => shade l V s(u,v) = i
  have hs : (S.card : ℝ) ≤ C.order/l+1 := by
    refine (Nat.cast_le.mpr (class_size l u i)).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.cast_div_le (α := ℝ)) _
  have sub : C.nbrs u \ S ⊆ (trim C D).neighborFinset u := by
    intro v hv
    obtain ⟨h,hn⟩ := mem_sdiff.mp hv
    exact ((trim C D).mem_neighborFinset _ _).mpr
      ⟨mem_edgeFinset.mpr (C.mem_nbrs.mp h),fun hd => hn (mem_filter.mpr ⟨mem_univ _,hD _ hd⟩)⟩
  exact (sub_le_sub (hd.degree u) hs).trans ((card_sdiff_lower _ _).trans
    (Nat.cast_le.mpr (card_le_card sub)))

/-- A single choice of radius and height works on the whole cut-gap region. -/
theorem cut_box :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ h r W : ℝ, 0 < h ∧ 0 < r ∧ 1 ≤ W ∧ ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Complex V),
      N ≤ Fintype.card V → C.Dense (1/4+h) h → cutBound C ρ →
      ∀ b : UnorderedEdge C → ℝ, (∀ e, |b e - 1| ≤ r/2) →
      ∃ f : Face C → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ W/C.order) ∧
        ∀ e, ∑ t, unorderedMatrix C e t*f t = b e := by
  obtain ⟨ρ₀,hρ₀,hfrac⟩ := regular_of_cut
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρ'
  obtain ⟨ε,hε,K,hK,N,hN⟩ := hfrac ρ hρ hρ'
  obtain ⟨l,hl⟩ := exists_nat_ge (4/ε)
  have hl' : 0 < (l : ℝ) := lt_of_lt_of_le (by positivity) hl
  have hl₀ : 0 < l := by exact_mod_cast hl'
  let : NeZero l := ⟨hl₀.ne'⟩
  let r : ℝ := 1/(2*(l : ℝ))
  let W := (1+r)*K
  have hr : 0 < r := by dsimp [r]; positivity
  have hK' : 0 < K := by linarith
  have hW : 1 ≤ W := by dsimp [W]; nlinarith
  have hWp : 0 < W := by linarith
  let h := min (ε/4) (r/4/W)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hsmall : (1+r)*K*h ≤ r/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hWp).mp (min_le_right _ _)
  have hk : (Fintype.card (ZMod l) : ℝ)*r = 1/2 := by
    rw [ZMod.card]
    unfold r
    field_simp
  refine ⟨h,r,W,hh,hr,hW,max N l,?_⟩
  intro V _ _ C hn hd hc b hb
  have hnl : l ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hnc : (l : ℝ) ≤ C.order := by unfold Complex.order; exact_mod_cast hnl
  have hp := hl'.trans_le hnc
  have : Nonempty V := Fintype.card_pos_iff.mp (hl₀.trans_le hnl)
  have hdeg : (3/4-ε)*C.order ≤ (1-(1/4+h))*C.order-(C.order/l+1) := by
    have he : (1 : ℝ)/l ≤ ε/4 := by
      rw [div_le_div_iff₀ hl' (by norm_num : (0 : ℝ)<4)]
      linarith [(div_le_iff₀ hε).mp hl]
    have hx := mul_le_mul_of_nonneg_right he hp.le
    rw [one_div,inv_mul_eq_div] at hx
    have hy : 1 ≤ C.order/l := (one_le_div hl').mpr hnc
    have hz := mul_le_mul_of_nonneg_right (show h ≤ ε/4 from min_le_left _ _) hp.le
    linarith
  have hor (i : ZMod l) (D : UnorderedEdge C → Prop) (hD : ∀ e, D e → shade l V e.val = i) :
      ∃ f : Face C → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ W/C.order) ∧
        ∀ e, (D e → loads C f e = 0) ∧
          (¬D e → 1+3*r/4 ≤ loads C f e ∧ loads C f e ≤ 1+r) := by
    obtain ⟨u,hu⟩ := (trim C D).exists_minimal_degree_vertex
    have hmin : (3/4-ε)*C.order ≤ ((trim C D).minDegree : ℝ) := by
      rw [hu]
      exact hdeg.trans (trim_degree C hd i D hD u)
    obtain ⟨w,hw⟩ := hN V (trim C D) ((le_max_left _ _).trans hn) hmin
      (cut_mono C _ (trim_le C D) hc)
    exact restrict_regular C D hd hr hK hp hsmall w hw
  obtain ⟨f,hf,he⟩ := demand_box (loads C) (fun e => shade l V e.val) hr hk hor b hb
  exact ⟨f,hf,fun e => congrFun he e⟩

#print axioms DLP.PaperD.Below.cut_box

/-- Inputs to entropy maximization, with scales used by R10. -/
structure Quality (C : Complex V) (σ : ℝ) : Prop where
  seed : ∃ w : Face C → ℝ,
    (∀ t, 1/((9/σ)*C.order) ≤ w t ∧ w t ≤ (9/σ)/C.order) ∧
    ∀ e, ∑ t, unorderedMatrix C e t*w t = 1
  repair : ∀ z : UnorderedEdge C → ℝ, (∀ e, |z e| ≤ 1) →
    ∃ w : Face C → ℝ, (∀ t, |w t| ≤ 120/(σ^2*C.order)) ∧
      ∀ e, ∑ t, unorderedMatrix C e t*w t = z e

lemma quality_of_box (C : Complex V) {σ r W : ℝ}
    (hn : 0 < C.order) (hs : 0 < σ) (hs1 : σ ≤ 1) (hr : σ ≤ r) (hW : σ*W ≤ 1)
    (box : ∀ b : UnorderedEdge C → ℝ, (∀ e, |b e - 1| ≤ r/2) →
      ∃ f : Face C → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ W/C.order) ∧
        ∀ e, ∑ t, unorderedMatrix C e t*f t = b e) : Quality C σ := by
  let n := C.order
  have hn' : 0 < n := hn
  let a := σ/9/n
  have ha : 0 < a := by unfold a; positivity
  have hcap : W ≤ 1/σ := (le_div_iff₀ hs).mpr (by rwa [mul_comm])
  constructor
  · let d (e : UnorderedEdge C) := ∑ t, unorderedMatrix C e t*a
    have hd (e) : 0 ≤ d e ∧ d e ≤ σ/9 := by
      refine ⟨sum_nonneg (fun t _ => mul_nonneg (by unfold unorderedMatrix; split <;> norm_num) ha.le),?_⟩
      unfold d
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (unordered_row_sum C e) ha.le).trans_eq
        (show n*a = σ/9 by unfold a; field_simp)
    obtain ⟨f,hf,hl⟩ := box (fun e => 1-d e) (fun e => by
      exact abs_le.mpr ⟨by linarith [(hd e).2],by linarith [(hd e).1]⟩)
    refine ⟨fun t => f t+a,?_,?_⟩
    · intro t
      have hh : W+σ/9 ≤ 9/σ := by
        rw [le_div_iff₀ hs]
        nlinarith [mul_le_mul_of_nonneg_right hs1 hs.le]
      constructor
      · have hh' : 1/(9/σ*C.order) = a := by unfold a n; field_simp
        rw [hh']
        exact le_add_of_nonneg_left (hf t).1
      · refine (add_le_add_left (hf t).2 a).trans ?_
        change W/n+σ/9/n ≤ 9/σ/n
        rw [← add_div]
        exact div_le_div_of_nonneg_right hh hn'.le
    · intro e
      simp only [mul_add,sum_add_distrib,hl,d]
      ring
  · intro z hz
    have hz' (e) : |σ/2*z e| ≤ r/2 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < σ/2)]
      exact (mul_le_of_le_one_right (by positivity) (hz e)).trans (by linarith)
    obtain ⟨f,hf,hl⟩ := box (fun e => 1+σ/2*z e) (fun e => by simpa using hz' e)
    obtain ⟨g,hg,hm⟩ := box (fun e => 1-σ/2*z e) (fun e => by
      rw [show 1-σ/2*z e-1 = -(σ/2*z e) by ring,abs_neg]
      exact hz' e)
    refine ⟨fun t => (f t-g t)/σ,?_,?_⟩
    · intro t
      have hh : |f t-g t| ≤ W/C.order := abs_le.mpr
        ⟨by linarith [(hf t).1,(hg t).2],by linarith [(hf t).2,(hg t).1]⟩
      rw [abs_div,abs_of_pos hs]
      refine (div_le_div_of_nonneg_right (hh.trans
        (div_le_div_of_nonneg_right hcap hn.le)) hs.le).trans ?_
      field_simp
      norm_num
    · intro e
      simp only [← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,hl,hm]
      field_simp
      ring

def Supply (ρ σ : ℝ) (N : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V) {d η τ : ℝ},
    N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+2*σ → η ≤ σ → cutBound C ρ →
    0 < τ → τ ≤ σ → Quality C τ

theorem supply :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1/4096 ∧ ∃ N : ℕ, Supply ρ σ N := by
  obtain ⟨ρ₀,hρ₀,h⟩ := cut_box
  refine ⟨ρ₀,hρ₀,?_⟩
  intro ρ hρ hρ'
  obtain ⟨a,r,W,ha,hr,hW,N,hN⟩ := h ρ hρ hρ'
  have hWp : 0 < W := by linarith
  let σ := min (min (1/4096) (a/2)) (min r (1/W))
  have hs : 0 < σ := lt_min (lt_min (by norm_num) (by positivity)) (lt_min hr (by positivity))
  have hs1 : σ ≤ 1/4096 := (min_le_left _ _).trans (min_le_left _ _)
  have hs2 : σ ≤ a/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hs3 : σ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hs4 : σ ≤ 1/W := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨σ,hs,hs1,max N 1,?_⟩
  intro V _ _ C d η τ hn hd hd' hη hc ht ht'
  have hp : 0 < C.order := by
    unfold Complex.order
    exact_mod_cast (show 0 < Fintype.card V from (le_max_right _ _).trans hn)
  have hdense : C.Dense (1/4+a) a := by
    constructor
    · intro u
      exact (mul_le_mul_of_nonneg_right (by linarith : 1-(1/4+a) ≤ 1-d) hp.le).trans (hd.degree u)
    · intro u v huv
      exact (hd.missing u v huv).trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  exact quality_of_box C hp ht (by linarith) (ht'.trans hs3)
    ((le_div_iff₀ hWp).mp (ht'.trans hs4)) (hN V C ((le_max_left _ _).trans hn) hdense hc)

#print axioms DLP.PaperD.Below.supply

end
variable {V : Type} [Fintype V]

/-- Control of the physical optimum from a positive seed and a bounded right inverse.
    Adapted from MixedGibbs without its mixed-density restriction. -/
theorem cut_optimum (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hn : 0 < Fintype.card V) (hc : d₁+d₂ ≤ 9/32) (hq : Quality C σ) :
    ∃ (x : Face C → ℝ) (p : UnorderedEdge C → ℝ),
      (∀ e, ∑ t, unorderedMatrix C e t*x t = 1) ∧
      (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) →
        (∀ e, ∑ t, unorderedMatrix C e t*y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      (∀ t, Real.log (C.order*x t) = ∑ e, unorderedMatrix C e t*p e) ∧
      (∀ t, Real.exp (-6*below_uniformPotentialBound (9/σ) (globalPotentialFactor σ))/C.order ≤ x t ∧
        x t ≤ Real.exp (3*below_uniformPotentialBound (9/σ) (globalPotentialFactor σ))/C.order) ∧
      ∀ e, |p e| ≤ 2*below_uniformPotentialBound (9/σ) (globalPotentialFactor σ) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  have hn' := C.order_pos u
  let n := C.order
  have hn₀ : n ≠ 0 := hn'.ne'
  let K : ℝ := 9/σ
  let L := globalPotentialFactor σ
  have hK : 1 ≤ K := (le_div_iff₀ hσ).mpr (by linarith)
  obtain ⟨w,hw,hwload⟩ := hq.seed
  have hwpos (t) : 0 < w t := (by positivity : 0 < 1/((9/σ)*C.order)).trans_le (hw t).1
  obtain ⟨x,⟨hx,hxload,hmax,potential,hpot⟩,_⟩ :=
    existsUnique_gibbs_entropy_maximizer (unorderedMatrix C)
      (fun e t => by unfold unorderedMatrix; split <;> norm_num)
      (unordered_column_nonempty C) w hwpos hwload
  obtain ⟨p,hg'⟩ := normalized_gibbs_potential (unorderedMatrix C) x potential hn'
    hx (unordered_column_sum C) hpot
  have hg (t) : Real.log (n*x t) = ∑ e, unorderedMatrix C e t*p e :=
    (congrArg Real.log (hg' t)).trans (Real.log_exp _)
  let seed (t : Face C) := n*w t
  let m (t : Face C) := n*x t
  have hs (t : Face C) : 1/K ≤ seed t ∧ seed t ≤ K := by
    obtain ⟨hlo,hhi⟩ := hw t
    constructor
    · have hK' : K ≠ 0 := by linarith
      calc
        1/K = n/(K*n) := by
          apply (eq_div_iff (mul_ne_zero hK' hn₀)).mpr
          rw [← mul_assoc,div_mul_cancel₀ _ hK',one_mul]
        _ = n*(1/(K*n)) := by simp [div_eq_mul_inv]
        _ ≤ seed t := mul_le_mul_of_nonneg_left hlo hn'.le
    · change n*w t ≤ K
      rw [mul_comm]
      exact (le_div_iff₀ hn').mp hhi
  have hscale (y : Face C → ℝ)
      (hy : ∀ e, ∑ t, unorderedMatrix C e t*y t = 1) (e : UnorderedEdge C) :
      (∑ t, unorderedMatrix C e t*(n*y t)) = n := by
    calc
      _ = ∑ t, n*(unorderedMatrix C e t*y t) :=
        sum_congr rfl (fun t _ => mul_left_comm _ _ _)
      _ = n := by rw [← mul_sum,hy e,mul_one]
  have hsload := hscale w hwload
  have hmload := hscale x hxload
  obtain ⟨hmass,hcard⟩ := normalized_mass_and_card (unorderedMatrix C) seed n
    (unordered_column_sum C) hsload (unordered_row_sum C)
  obtain ⟨hmass',_⟩ := normalized_mass_and_card (unorderedMatrix C) m n
    (unordered_column_sum C) hmload (unordered_row_sum C)
  obtain ⟨_,hp⟩ := global_gibbs_budgets (unorderedMatrix C) seed m p hK
    (by positivity : 0 ≤ 120/(σ^2*n)) hs (fun t => mul_pos hn' (hx t))
    (hmass'.trans hmass.symm) hcard hg (fun e => (hsload e).trans (hmload e).symm) hq.repair
  rw [hmass] at hp
  have hp' : (∑ e, |p e|) ≤ L*n^2 := by
    let D := (K+1)*(Real.log K+1)+1
    have hD : 0 ≤ D := by
      dsimp [D]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith [Real.log_nonneg hK])) (by norm_num)
    calc
      _ ≤ (120/(σ^2*n))*(D*(n*(Fintype.card (UnorderedEdge C) : ℝ)/3)) := hp
      _ = L*(Fintype.card (UnorderedEdge C) : ℝ) := by
        have hσ₀ := hσ.ne'
        dsimp only [L,globalPotentialFactor,D,K]
        field_simp [hn₀,hσ₀]
        ring
      _ ≤ _ := by
        have hL : 0 ≤ L := by
          change 0 ≤ (40/σ^2)*D
          exact mul_nonneg (by positivity) hD
        exact mul_le_mul_of_nonneg_left (unordered_edge_count_le_order_sq C) hL
  obtain ⟨hpot,hbound⟩ := below_physical_gibbs_uniform C hC h₂ hc u seed m p hK hs
    (fun t => mul_pos hn' (hx t)) (hscale (fun t => w t) hwload)
    (hscale x hxload) hg hp'
  refine ⟨x,p,hxload,hmax,hg,?_,?_⟩
  · intro t
    obtain ⟨hlo,hhi⟩ := hbound t
    change Real.exp (-6*below_uniformPotentialBound K L) ≤ C.order*x t at hlo
    change C.order*x t ≤ Real.exp (3*below_uniformPotentialBound K L) at hhi
    exact ⟨(div_le_iff₀ hn').mpr (by simpa only [mul_comm] using hlo),
      (le_div_iff₀ hn').mpr (by simpa only [mul_comm] using hhi)⟩
  · intro e
    obtain ⟨hlo,hhi⟩ := hpot e
    change |p e| ≤ 2*below_uniformPotentialBound K L
    apply abs_le.mpr
    constructor <;> linarith only [hlo,hhi]

#print axioms DLP.PaperD.Below.cut_optimum

section

theorem cut_unordered_repair_scaled (C : Complex V) {σ δ : ℝ}
    (hq : Quality C σ)
    (z : UnorderedEdge C → ℝ) (hδ : 0 ≤ δ) (hz : ∀ e, |z e| ≤ δ) :
    ∃ w : Face C → ℝ,
      (∀ t, |w t| ≤ δ*(120/(σ^2*(Fintype.card V : ℝ)))) ∧
      ∀ e, (∑ t, unorderedMatrix C e t*w t) = z e := by
  rcases hδ.eq_or_lt with hzero | hpos
  · subst δ
    have hZ (e : UnorderedEdge C) : z e = 0 := abs_eq_zero.mp
      (le_antisymm (hz e) (abs_nonneg _))
    exact ⟨fun _ => 0,fun _ => by simp,fun e => by simp [hZ e]⟩
  let b (e : UnorderedEdge C) := z e/δ
  have hb (e) : |b e| ≤ 1 := by
    dsimp only [b]
    rw [abs_div,abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hz e)
  obtain ⟨w,hw,hload⟩ :=
    hq.repair b hb
  refine ⟨fun t => δ*w t,fun t => ?_,fun e => ?_⟩
  · rw [abs_mul,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (hw t) hpos.le
  · calc
      _ = ∑ t, δ*(unorderedMatrix C e t*w t) :=
        sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = z e := by
        rw [← mul_sum,hload e]
        change δ*(z e/δ) = z e
        rw [mul_comm,div_mul_cancel₀ _ hpos.ne']

/-- Correct a restricted diffuse seed with a known uniform load defect.
The bound on the defect is an input supplied by the deletion geometry. -/
theorem cut_repair_diffuse_load_defect (C : Complex V) {σ δ lo hi : ℝ}
    (hq : Quality C σ)
    (r : Face C → ℝ) (hδ : 0 ≤ δ)
    (hdefect : ∀ e, |1-∑ t, unorderedMatrix C e t*r t| ≤ δ)
    (hr : ∀ t, lo ≤ r t ∧ r t ≤ hi) :
    let error := δ*(120/(σ^2*(Fintype.card V : ℝ)))
    ∃ ψ : Face C → ℝ, (∀ e, ∑ t, unorderedMatrix C e t*ψ t = 1) ∧
      (∀ t, |ψ t-r t| ≤ error) ∧ (∀ t, lo-error ≤ ψ t ∧ ψ t ≤ hi+error) := by
  dsimp only
  let z (e : UnorderedEdge C) := 1-∑ t, unorderedMatrix C e t*r t
  obtain ⟨w,hw,hload⟩ := cut_unordered_repair_scaled C hq z hδ hdefect
  refine ⟨fun t => r t+w t,fun e => ?_,fun t => ?_,fun t => ?_⟩
  · simp only [mul_add,sum_add_distrib,hload,z]
    ring
  · simpa using hw t
  · obtain ⟨hl,hh⟩ := abs_le.mp (hw t)
    exact ⟨by linarith only [(hr t).1,hl],by linarith only [(hr t).2,hh]⟩
end

section

theorem cut_sparse_deletion_repaired_seed (C J : Complex V) {d₁ d₂ σ dG dF K : ℝ}
    (hC : C.Dense d₁ d₂) (_h₁ : 0 ≤ d₁) (_h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (_hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hK : 1 ≤ K)
    (hq : Quality J (σ/2)) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (hdG : 0 ≤ dG) (hdF : 0 ≤ dF)
    (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG)
    (hM : ∀ u v, J.graph.Adj u v →
      ((((C.link u v) ∩ J.common u v) \ J.link u v).card : ℝ) ≤ dF)
    (_hslack : dG/C.order + dF/C.order ≤ σ/2)
    (w : Face C → ℝ) (hw : ∀ t, 1/(K*C.order) ≤ w t ∧ w t ≤ K/C.order)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1) :
    let error := 480*K*(2*dG+dF)/(σ^2*C.order^2)
    ∃ ψ : Face J → ℝ, (∀ e, ∑ t, unorderedMatrix J e t*ψ t = 1) ∧
      (∀ t, |ψ t-restrictFaceWeights hF w t| ≤ error) ∧
      ∀ t, 1/(K*C.order)-error ≤ ψ t ∧ ψ t ≤ K/C.order+error := by
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp hn
  have hpos := C.order_pos u₀
  have hKpos : 0 < K := by linarith
  obtain ⟨_,hLoss⟩ := sparse_deletion_geometry C J u₀ hC hG hN hM
  let δ := (K/C.order)*(2*dG+dF)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hdefect (e : UnorderedEdge J) :
      |1-∑ t, unorderedMatrix J e t*restrictFaceWeights hF w t| ≤ δ := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ u v =>
      have huv := mem_edgeFinset.mp hj
      exact deletion_load_defect C J hG hF w (by positivity)
        (fun t => ⟨(by positivity : 0 ≤ 1/(K*C.order)).trans (hw t).1,(hw t).2⟩)
        hload u v huv (hLoss u v huv)
  have hr (t : Face J) : 1/(K*C.order) ≤ restrictFaceWeights hF w t ∧
      restrictFaceWeights hF w t ≤ K/C.order := hw _
  obtain ⟨ψ,hψ,hclose,hb⟩ := cut_repair_diffuse_load_defect J
    hq (restrictFaceWeights hF w) hδ hdefect hr
  have herr : δ*(120/((σ/2)^2*(Fintype.card V : ℝ))) =
      480*K*(2*dG+dF)/(σ^2*C.order^2) := by
    change ((K/C.order)*(2*dG+dF))*(120/((σ/2)^2*C.order)) = _
    field_simp [hpos.ne',hσ.ne']; ring
  dsimp only
  rw [← herr]
  exact ⟨ψ,hψ,hclose,hb⟩
end

section

theorem cut_sparse_deletion_normalized_entropy_stability (C J : Complex V)
    {d₁ d₂ σ dG dF K P : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hK : 1 ≤ K) (hP : 0 ≤ P)
    (hq : Quality J (σ/2)) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (hdG : 0 ≤ dG) (hdF : 0 ≤ dF)
    (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG)
    (hM : ∀ u v, J.graph.Adj u v →
      ((((C.link u v) ∩ J.common u v) \ J.link u v).card : ℝ) ≤ dF)
    (hslack : dG/C.order + dF/C.order ≤ σ/2)
    (hsmall : 480*K*(2*dG+dF)/(σ^2*C.order^2) < 1/(K*C.order))
    (w : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hw : ∀ t, 1/(K*C.order) ≤ w t ∧ w t ≤ K/C.order)
    (hp : ∀ e, |p e| ≤ P)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1)
    (hg : ∀ t, Real.log (C.order*w t) = ∑ e, unorderedMatrix C e t*p e)
    (y : Face J → ℝ) (hy : ∀ t, 0 < y t)
    (hyload : ∀ e, ∑ t, unorderedMatrix J e t*y t = 1)
    (hopt : ∀ ψ : Face J → ℝ, (∀ t, 0 ≤ ψ t) →
      (∀ e, ∑ t, unorderedMatrix J e t*ψ t = 1) →
      (∑ t, Real.negMulLog (ψ t)) ≤ ∑ t, Real.negMulLog (y t)) :
    |(∑ t, (Real.negMulLog (y t)-y t*Real.log C.order))-
        (∑ t, (Real.negMulLog (w t)-w t*Real.log C.order))| ≤
      ((P+2/3)/2+K/3+480*K/σ^2)*C.order*(2*dG+dF) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  have horder := C.order_pos u
  have hKpos : 0 < K := by linarith
  let n := C.order
  let d := 2*dG+dF
  let δ := 480*K*d/(σ^2*n^2)
  let η := (K/n)*d
  let a := 1/(K*n)
  have hδ : 0 ≤ δ := by dsimp [δ,d]; positivity
  have hη : 0 ≤ η := by dsimp [η,d]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hn' : 0 < n := horder
  obtain ⟨_,hLoss⟩ := sparse_deletion_geometry C J u hC hG hN hM
  have hdef (e : UnorderedEdge J) :
      1-(∑ t, unorderedMatrix J e t*restrictFaceWeights hF w t) ≤ η := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ v z =>
      have hvz := mem_edgeFinset.mp hj
      exact (le_abs_self _).trans (deletion_load_defect C J hG hF w (by positivity)
        (fun t => ⟨ha.le.trans (hw t).1,(hw t).2⟩) hload v z hvz (hLoss v z hvz))
  obtain ⟨ψ,hψload,hrepair,hψb⟩ :=
    cut_sparse_deletion_repaired_seed C J hC h₁ h₂ hσ hσ1 hn hK hq hG hF
      hdG hdF hN hM hslack w hw hload
  have hψ (t : Face J) : 0 < ψ t := by
    have hb := (hψb t).1
    linarith only [hb,hsmall]
  have hbound := physical_deletion_entropy_bound C J hG hF horder w p y ψ
    ha hδ hη (fun t => (hw t).1) hp hg hload hyload hψload hdef hy hψ
    (hopt ψ (fun t => (hψ t).le) hψload) hrepair
  let x := extendFaceWeights C J y
  have hx : (∑ t, (Real.negMulLog (x t)-x t*Real.log n)) =
      ∑ t : Face J, (Real.negMulLog (y t)-y t*Real.log n) := calc
    _ = ∑ t ∈ univ.filter (fun t : Face C => t.val ∈ J.faces),
        (Real.negMulLog (x t)-x t*Real.log n) := by
      rw [sum_filter]
      exact sum_congr rfl (fun t _ => by
        by_cases ht : t.val ∈ J.faces <;> simp [x,extendFaceWeights,ht,Real.negMulLog])
    _ = ∑ t : Face J, (Real.negMulLog (x ⟨t.val,hF t.property⟩)-
        x ⟨t.val,hF t.property⟩*Real.log n) :=
      sum_surviving_faces C J hF (fun t => Real.negMulLog (x t)-x t*Real.log n)
    _ = _ := sum_congr rfl (fun t _ => by simp [x,extendFaceWeights,t.property])
  let D := univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)
  have hquad : n^3*(δ^2/a) ≤ (480*K/σ^2)*n*d := by
    have hs : δ ≤ a := hsmall.le
    calc
      _ ≤ n^3*δ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_iff₀ ha).mpr
        rw [sq]
        exact mul_le_mul_of_nonneg_left hs hδ
      _ = _ := by
        dsimp only [δ]
        field_simp [hn'.ne',hσ.ne']
  dsimp only at hbound
  rw [← hx]
  refine hbound.trans ?_
  have hd : dG ≤ d := by dsimp [d]; linarith
  have hD := deleted_edge_rows_bound C J hN
  have hE := unordered_edge_count_le_order_sq C
  have hFcount : (Fintype.card (Face J) : ℝ) ≤ n^3 := face_count_le_order_cube J
  have hpot : (P+2/3)*(D.card : ℝ) ≤ (P+2/3)/2*n*d := calc
    _ ≤ (P+2/3)*(n*dG/2) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ (P+2/3)*(n*d/2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hn'.le) (by norm_num)) (by positivity)
    _ = _ := by ring
  have hedge : (Fintype.card (UnorderedEdge C) : ℝ)*η/3 ≤ K/3*n*d := calc
    _ ≤ n^2*η/3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE hη) (by norm_num)
    _ = _ := by
      dsimp only [η]
      field_simp [hn'.ne']
  have hface := (mul_le_mul_of_nonneg_right hFcount (div_nonneg (sq_nonneg δ) ha.le)).trans hquad
  change (P+2/3)*(D.card : ℝ)+(Fintype.card (UnorderedEdge C) : ℝ)*η/3+
      (Fintype.card (Face J) : ℝ)*(δ^2/a) ≤ ((P+2/3)/2+K/3+480*K/σ^2)*n*d
  rw [add_mul,add_mul,add_mul,add_mul]
  linarith only [hpot,hedge,hface]
end

#print axioms DLP.PaperD.Below.cut_sparse_deletion_normalized_entropy_stability

/- Counting with a cut gap. Adapted from Proof.lean. -/
def CutInstall (γ σ : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1/4 →
    ∃ U : ℝ, 0 < U ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁ ≤ 1/4+σ → d₂ ≤ σ → cutBound C γ →
      ∀ X ⊆ C.graph.edgeFinset,
        (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ 2*C.order^(1-ζ)) →
        ∃ A : Finset (Sym2 (Fin n)),
          A ⊆ edges (TypedEncoding.host C) ∧ Disjoint X A ∧
          (∀ v, (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ U*C.order^(1-ζ)) ∧
          ∀ R ⊆ X, Div3 R →
            ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F

theorem sampled_cut {γ σ : ℝ} (hσ : σ ≤ 1/4096) (hi : CutInstall γ σ)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ₁ : ζ < 1/4) :
    ∃ U : ℝ, 0 < U ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n))
      {d₁ d₂ : ℝ}, N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁ ≤ 1/4+σ → d₂ ≤ σ → cutBound C γ →
      ∃ X A : Finset (Sym2 (Fin n)),
        X ⊆ edges (TypedEncoding.host C) ∧ A ⊆ edges (TypedEncoding.host C) ∧ Disjoint X A ∧
        (∀ v, (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ U*C.order^(1-ζ)) ∧
        (∀ u v, C.graph.Adj u v → C.order^(1-2*ζ)/4 ≤
          ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card) ∧
        ∀ R ⊆ X, Div3 R →
          ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F := by
  obtain ⟨U,hU,N,hI⟩ := hi ζ hζ hζ₁
  obtain ⟨N',hh⟩ := power_sample_below ζ hζ hζ₁
  refine ⟨U,hU,max N N',?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hreg hmiss hcut
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hinst ▸ hd
  have hn' : N' ≤ Fintype.card (Fin n) := by simpa using (le_max_right _ _).trans hn
  obtain ⟨X,hX,hDX,hc⟩ := hh C hn' hd' h₂ (by linarith)
  rw [← hinst] at hDX hc
  obtain ⟨A,hA,hdis,hdeg,hcover⟩ := hI n C ((le_max_left _ _).trans hn) hd h₁ h₂ hreg hmiss hcut X hX hDX
  refine ⟨X,A,?_,hA,hdis,hdeg,hc,hcover⟩
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,mem_edgeFinset.mp (hX he)⟩


theorem lower_of_cut {γ σ : ℝ} {N₀ : ℕ} (s : ℝ)
    (hi : CutInstall γ σ) (supply' : Supply γ σ N₀) (hσ : 0 < σ) (hσ₁ : σ ≤ 1/4096)
    (hs : 0 < s) (hs₁ : s < 1/24) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁ ≤ 1/4+σ → d₂ ≤ σ → cutBound C γ →
      Div3 (edges (TypedEncoding.host C)) →
      (exactDesigns C).Nonempty ∧
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        (∑ T, Real.negMulLog (x T))-(2/3:ℝ)*C.graph.edgeFinset.card-
          K*C.order^(2-s) ≤ Real.log (exactDesigns C).card := by
  obtain ⟨a,ζ,δ,β,χ,hsζ,hζa,_,hδ,hβ,_,_,hχ,hχ₁⟩ := counting_exponent_window hs hs₁
  have hζ : 0 < ζ := hs.trans hsζ
  obtain ⟨U,hU,N₁,hReserve⟩ := sampled_cut hσ₁ hi ζ hζ (by linarith)
  let p := below_uniformPotentialBound (9/σ) (globalPotentialFactor σ)
  let p' := below_uniformPotentialBound (9/(σ/2)) (globalPotentialFactor (σ/2))
  let K := max (Real.exp (6*p)) (max 1 (Real.exp (3*p)))
  let P := 2*|p|
  let B := 2*|p'|
  let W := Real.exp (3*p')
  let L := (P+2/3)/2+K/3+480*K/σ^2
  let M := max (7+6*B+2*U*L) (7+U/6)
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hW : 0 < W := Real.exp_pos _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hM : 0 < M :=
    (show 0 < 7+6*B+2*U*L by positivity).trans_le (le_max_left _ _)
  obtain ⟨N₂,hLower⟩ := divisible_power_lower hζ hζa hβ hχ hδ hχ₁
    (show (0 : ℝ) < 1/12 by norm_num) hW.le hB
  let ρ := min (σ/(2*U)) (σ^2/(1920*K^2*U))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨N₃,hSmall⟩ := eventually_atTop.mp
    (RefinedAbsorption.eventually_rpow_le_mul_rpow (show 1-ζ < 1 by linarith) hρ).natCast_atTop
  obtain ⟨N₄,hErr⟩ := eventually_power_log_error hsζ (show 0 ≤ (1 : ℝ) by norm_num)
  refine ⟨2*M,by positivity,max N₀ (max (max N₁ N₂) (max (max N₃ N₄) 1)),?_⟩
  intro n C d₁ d₂ hn hC h₁ h₂ hReg hmiss hcut hDiv
  have hN₀ : N₀ ≤ Fintype.card (Fin n) := by simpa using (le_max_left _ _).trans hn
  have hn := (le_max_right _ _).trans hn
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hN₃ : N₃ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hN₄ : N₄ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hN : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hOrd : C.order = (n : ℝ) := by simp [Complex.order]
  have hn₁ : 1 ≤ C.order := by rw [hOrd]; exact_mod_cast hN
  have hn₀ : 0 < C.order := zero_lt_one.trans_le hn₁
  have hFin : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hFin
  let : Nonempty (Fin n) := ⟨u⟩
  obtain ⟨X,A,hX,hA,hXA,hDeg,hCandidates,hAbsorb⟩ := hReserve n C hN₁ hC h₁ h₂ hReg hmiss hcut
  have hInst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hInst] at hDeg hCandidates hAbsorb
  let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hCclassical : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ := hInst ▸ hC
  let dG := U*C.order^(1-ζ)
  let J := restrictGraph C (C.graph.deleteEdges ((X ∪ A : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))
  obtain ⟨hG,hF,hJE,hNLoss,hFLoss⟩ := reserve_deletion_geometry C (X ∪ A) (dG := dG) (by
    intro v
    convert hDeg v using 3)
  have hD : 0 ≤ dG := by dsimp only [dG]; positivity
  have hSmall' : dG ≤ U*ρ*C.order := by
    have hb := hSmall n hN₃
    rw [Real.rpow_one,← hOrd] at hb
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hU.le
  have hσloss : dG ≤ (σ/2)*C.order := by
    have hρ' : ρ ≤ (σ/2)/U := by
      simpa only [div_div] using (min_le_left (σ/(2*U)) (σ^2/(1920*K^2*U)))
    apply hSmall'.trans
    apply mul_le_mul_of_nonneg_right _ hn₀.le
    rw [mul_comm U]
    exact (le_div_iff₀ hU).mp hρ'
  have hδ' : dG/C.order ≤ σ/2 := by
    apply (div_le_iff₀ hn₀).mpr
    exact hσloss
  have hRepair : 480*K*(2*dG+0)/(σ^2*C.order^2) < 1/(K*C.order) := by
    have hρ' : ρ ≤ (σ^2/(1920*K^2))/U := by
      simpa only [div_div] using (min_le_right (σ/(2*U)) (σ^2/(1920*K^2*U)))
    have hh := hSmall'.trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hU).mp hρ' |> fun h => by simpa only [mul_comm ρ U] using h) hn₀.le)
    have heq : 480*K*(2*((σ^2/(1920*K^2))*C.order)+0)/(σ^2*C.order^2) =
        1/(2*(K*C.order)) := by field_simp [hσ.ne',hK₀.ne',hn₀.ne']; ring
    have hh' : 480*K*(2*dG+0)/(σ^2*C.order^2) ≤ 1/(2*(K*C.order)) := by
      rw [← heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hh]) (by positivity)) (by positivity)
    apply hh'.trans_lt
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith only [mul_pos hK₀ hn₀]
  have hJD : J.Dense (d₁+dG/C.order) d₂ := by
    simpa only [zero_div,add_zero] using (sparse_deletion_geometry C J u hCclassical hG hNLoss hFLoss).1
  have hJHalf : d₁+dG/C.order ≤ 1/2 := by linarith
  obtain ⟨hMass₀,hMass₁⟩ := dense_host_quadratic_mass J hJD hJHalf
  have hcut' : cutBound C γ := by
    rw [hInst] at hcut
    exact hcut
  have hQC := supply' C hN₀ hCclassical (by linarith) hmiss hcut' hσ le_rfl
  have hQJ := supply' J hN₀ hJD (by linarith) hmiss
    (cut_mono C J.graph hG hcut') (half_pos hσ) (by linarith)
  obtain ⟨w,q,hwLoad,hwOpt,hwG,hwCap,hq⟩ := cut_optimum
    C hCclassical h₂ hσ (by linarith) hFin (by linarith) hQC
  obtain ⟨y,r,hyLoad,hyOpt,hyG,hyCap,hr⟩ := cut_optimum
    J hJD h₂ (by positivity : 0 < σ/2) (by linarith : σ/2 ≤ 1) hFin (by linarith) hQJ
  have hy (T : Face J) : 0 < y T ∧ y T ≤ W/J.order :=
    ⟨(div_pos (Real.exp_pos _) hn₀).trans_le (hyCap T).1,(hyCap T).2⟩
  have hw (T : Face C) : 1/(K*C.order) ≤ w T ∧ w T ≤ K/C.order := by
    have hK₁ : Real.exp (6*p) ≤ K := le_max_left _ _
    have hK₂ : Real.exp (3*p) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨?_,(hwCap T).2.trans (div_le_div_of_nonneg_right hK₂ hn₀.le)⟩
    calc
      _ = (1/K)/C.order := by ring
      _ ≤ Real.exp (-(6*p))/C.order := div_le_div_of_nonneg_right
        (by rw [Real.exp_neg,← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hK₁) hn₀.le
      _ ≤ _ := by simpa only [p,neg_mul] using (hwCap T).1
  have hwPos (T : Face C) : 0 < w T := (div_pos zero_lt_one (mul_pos hK₀ hn₀)).trans_le (hw T).1
  have hp (e : UnorderedEdge C) : |q e| ≤ P :=
    (hq e).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hr' (e : UnorderedEdge J) : |r e| ≤ B :=
    (hr e).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hStable := cut_sparse_deletion_normalized_entropy_stability C J hCclassical h₁ h₂ hσ (by linarith) hFin
    hK hP hQJ hG hF hD (le_refl 0) hNLoss hFLoss
    (by simpa only [zero_div,add_zero] using hδ') hRepair w q hw hp hwLoad hwG
    y (fun T => (hy T).1) hyLoad hyOpt
  obtain ⟨heLoss₀,heLoss₁⟩ := skeleton_edge_loss C J hG hNLoss
  have hTransfer := transfer_counting_entropy C J w y hwLoad hyLoad hn₁ heLoss₀ heLoss₁ hStable
  have hHostE : edges (TypedEncoding.host C) = C.graph.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [TypedTriangle.edges,mem_filter,mem_univ,true_and,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      rfl
  obtain ⟨hExists,hCount⟩ := hLower C J (by simpa using hN₂) hMass₀ hMass₁ X A hF (by rwa [hHostE])
    hX hA hXA hDiv (by
      simpa only [show J.order = C.order from rfl] using hCandidates) hAbsorb y r hy hyLoad hyG hr'
  have hLog : 0 ≤ Real.log C.order := Real.log_nonneg hn₁
  have hPow : C.order^(2-a) ≤ C.order^(2-ζ) :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hScale : C.order*C.order^(1-ζ) = C.order^(2-ζ) := by
    calc
      _ = C.order^(1 : ℝ)*C.order^(1-ζ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; ring
  have hErrC : (Real.log C.order+1)*C.order^(2-ζ) ≤ 2*C.order^(2-s) := by
    simpa only [hOrd,show (1 : ℝ)+1=2 by norm_num] using hErr n hN₄
  have hBudget : L*C.order*(2*dG+0)+(C.order*dG/2)*Real.log C.order/3+
      (7*Real.log C.order+7+6*B)*C.order^(2-a) ≤ (2*M)*C.order^(2-s) := by
    have hb := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 7*Real.log C.order+7+6*B by positivity)
    have he := mul_le_mul_of_nonneg_left hErrC hM.le
    have hcoeff : 2*U*L + U*Real.log C.order/6 + (7*Real.log C.order+7+6*B) ≤
        M*(Real.log C.order+1) := by
      have hconstant : 7+6*B+2*U*L ≤ M := le_max_left _ _
      have hlogCoeff : 7+U/6 ≤ M := le_max_right _ _
      have hlogTerm := mul_le_mul_of_nonneg_right hlogCoeff hLog
      nlinarith only [hconstant,hlogTerm]
    have hc := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn₀.le (2-ζ))
    dsimp only [dG]
    have hR (a b : ℝ) : a * (C.order * (U*C.order^(1-ζ))) * b =
        a*U*C.order^(2-ζ)*b := by rw [← hScale]; ring
    have hs₁' := hR (2*L) 1
    have hs₂' := hR (1/6) (Real.log C.order)
    nlinarith only [hb,he,hc,hs₁',hs₂']
  rw [hInst]
  refine ⟨hExists,w,hwPos,hwLoad,hwOpt,?_⟩
  rw [show J.order = C.order from rfl] at hCount
  dsimp only [L] at hBudget
  linarith only [hTransfer,hCount,hBudget]

theorem cut_upper (σ : ℝ) (hσ : 0 < σ) (hσ₁ : σ ≤ 1/4096) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
        0 < Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
        d₁+d₂ ≤ 9/32 → Quality C σ →
        ∃ x : Face C → ℝ,
          (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
          (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
            (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
            (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
          ((exactDesigns C).card : ℝ) ≤ Real.exp
            ((∑ T, Real.negMulLog (x T))-(2/3:ℝ)*C.graph.edgeFinset.card+
              K*C.order^(3/2 : ℝ)) := by
  let U := below_uniformPotentialBound (9/σ) (globalPotentialFactor σ)
  let W := Real.exp (3*U)
  let K := Real.pi*Real.sqrt W/6
  have hW : 0 < W := Real.exp_pos _
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro V _ C d₁ d₂ hV hC _ h₂ hReg hQ
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hV
  have hn := C.order_pos u
  obtain ⟨x,q,hload,hmax,hG,hCap,_⟩ :=
    cut_optimum C hC h₂ hσ (by linarith) hV hReg hQ
  have hx (T : Face C) : 0 < x T := (div_pos (Real.exp_pos _) hn).trans_le (hCap T).1
  refine ⟨x,hx,hload,hmax,(physical_gibbs_count_upper C x q hn (fun T => ⟨hx T,(hCap T).2⟩)
    hload hG).trans (Real.exp_le_exp.mpr ?_)⟩
  have hE : 2*(C.graph.edgeFinset.card : ℝ) ≤ C.order^2 := by
    have h := C.graph.two_mul_card_edgeFinset
    have hcard : 2*C.graph.edgeFinset.card ≤ (Fintype.card V)^2 := by
      rw [h]
      simpa only [card_univ,Fintype.card_prod,pow_two] using
        (Finset.card_filter_le (s := (univ : Finset (V × V))) (p := fun e => C.graph.Adj e.1 e.2))
    unfold Complex.order
    exact_mod_cast hcard
  have hcoef : Real.pi*Real.sqrt (W/C.order)/3 = 2*(K/(Real.sqrt C.order)) := by
    rw [Real.sqrt_div hW.le]
    unfold K
    ring
  have hp : C.order^2/(Real.sqrt C.order) = C.order^(3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_sub hn]
    congr 1
    norm_num
  have h := (mul_le_mul_of_nonneg_right hE
    (show 0 ≤ K/(Real.sqrt C.order) by dsimp only [K]; positivity))
  have heq : C.order^2*(K/(Real.sqrt C.order)) = K*C.order^(3/2 : ℝ) := by
    rw [← hp]
    ring
  rw [heq] at h
  have hh : (C.graph.edgeFinset.card : ℝ) * ((-2+Real.pi*Real.sqrt (W/C.order))/3) =
      -(2/3:ℝ)*C.graph.edgeFinset.card+
        (2*(C.graph.edgeFinset.card : ℝ))*(K/(Real.sqrt C.order)) := by
    rw [show Real.pi*Real.sqrt (W/C.order) = 3*(2*(K/Real.sqrt C.order)) by linarith only [hcoef]]
    ring
  rw [hh]
  linarith only [h]

theorem enumeration_of_cut {γ σ : ℝ} {N₀ : ℕ} (s : ℝ)
    (hi : CutInstall γ σ) (supply' : Supply γ σ N₀) (hσ : 0 < σ)
    (hσ₁ : σ ≤ 1/4096) (hs : 0 < s) (hs₁ : s < 1/24) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁ ≤ 1/4+σ → d₂ ≤ σ → cutBound C γ →
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        let S := ∑ T, Real.negMulLog (x T)
        let m := (C.graph.edgeFinset.card : ℝ)
        ((exactDesigns C).card : ℝ) ≤ Real.exp (S-(2/3:ℝ)*m+K*C.order^(3/2 : ℝ)) ∧
        (Div3 (edges (TypedEncoding.host C)) →
          (exactDesigns C).Nonempty ∧
          |Real.log (exactDesigns C).card-(S-(2/3:ℝ)*m)| ≤ K*C.order^(2-s)) := by
  obtain ⟨K₁,hK₁,hUpper⟩ := cut_upper σ hσ hσ₁
  obtain ⟨K₂,_,N₂,hLower⟩ := lower_of_cut s hi supply' hσ hσ₁ hs hs₁
  let K := max K₁ K₂
  have hk₁ : K₁ ≤ K := le_max_left _ _
  have hk₂ : K₂ ≤ K := le_max_right _ _
  have hk : 0 < K := hK₁.trans_le hk₁
  refine ⟨K,hk,max N₀ (max N₂ 1),?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hReg hmiss hcut
  have hN₀ : N₀ ≤ Fintype.card (Fin n) := by simpa using (le_max_left _ _).trans hn
  have hn := (le_max_right _ _).trans hn
  have hN₂ : N₂ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : 1 ≤ n := (le_max_right _ _).trans hn
  have hOrd : 1 ≤ C.order := by
    unfold Complex.order
    simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hn₁)
  have hFin : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have hInst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hInst ▸ hd
  have hQC := supply' C hN₀ hd (by linarith) hmiss hcut hσ le_rfl
  rw [hInst] at hQC
  obtain ⟨x,hx,hload,hOpt,hup⟩ := hUpper C hFin hd' h₁ h₂ (by linarith) hQC
  rw [← hInst] at hload hOpt
  refine ⟨x,hx,hload,hOpt,?_,?_⟩
  · refine hup.trans (Real.exp_le_exp.mpr ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_right hk₁ (Real.rpow_nonneg (by linarith : 0 ≤ C.order) _)) _
  · intro hCompat
    obtain ⟨hDesign,y,hy,hyLoad,hyOpt,hlo⟩ := hLower n C hN₂ hd h₁ h₂ hReg hmiss hcut hCompat
    have hEqual : (∑ T, Real.negMulLog (y T)) = ∑ T, Real.negMulLog (x T) :=
      le_antisymm (hOpt y (fun T => (hy T).le) hyLoad) (hyOpt x (fun T => (hx T).le) hload)
    rw [hEqual] at hlo
    have hlog := (Real.log_le_iff_le_exp (by exact_mod_cast hDesign.card_pos)).mpr hup
    have hp : C.order^(3/2 : ℝ) ≤ C.order^(2-s) :=
      Real.rpow_le_rpow_of_exponent_le hOrd (by linarith)
    have hEu := mul_le_mul_of_nonneg_left hp hK₁.le
    have hE1 := mul_le_mul_of_nonneg_right hk₁ (Real.rpow_nonneg (by linarith : 0 ≤ C.order) (2-s))
    have hE2 := mul_le_mul_of_nonneg_right hk₂ (Real.rpow_nonneg (by linarith : 0 ≤ C.order) (2-s))
    refine ⟨hDesign,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith only [hlo,hE2]
    · linarith only [hlog,hEu,hE1]


#print axioms DLP.PaperD.Below.enumeration_of_cut

end DLP.PaperD.Below

/- From NW18 SingleAbsorber and SignedHinge.Expansion. Work directly with
   the integer indicator and physical certificate returned by Stage 265.
   Copyright (c) 2026 Juan Pablo Traverso Gianini. Apache 2.0. -/
namespace DLP.PaperD.Below.Slots
open Finset PartitionedTriangleAbsorption PartitionedTriangleAbsorption.BlowupB
  PartitionedTriangleAbsorption.OnePart
variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]

/-- Occurrences of a certificate: term `j` contributes `|c j|` copies. -/
abbrev Occ (c : ι → ℤ) := Σ j : ι, Fin (c j).natAbs

/-- The three edges of `{a, b, c}` in slot order `ab, ac, bc`. -/
def edgeOf (a b c : V) : Fin 3 → Sym2 V := ![s(a, b), s(a, c), s(b, c)]

/-- The physical edge of a slot. -/
def slotBase {c : ι → ℤ} (r : ι → Fin 3 → V) (σ : Occ c × Fin 3) : Sym2 V :=
  edgeOf (r σ.1.1 0) (r σ.1.1 1) (r σ.1.1 2) σ.2

omit [Fintype V] in
theorem card_edgeOf_fiber {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e : Sym2 V) :
    (univ.filter fun k : Fin 3 => edgeOf a b c k = e).card =
      if e ∈ triEdges ({a, b, c} : Finset V) then 1 else 0 := by
  rw [triEdges_three hab hac hbc, card_filter, Fin.sum_univ_three]
  simp only [edgeOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mem_insert, mem_singleton]
  have n1 := hab.symm; have n2 := hac.symm; have n3 := hbc.symm
  by_cases e1 : s(a, b) = e
  · subst e1; simp [hab, hac, hbc, n1, n2, n3]
  · by_cases e2 : s(a, c) = e
    · subst e2; simp [hab, hac, hbc, n1, n2, n3]
    · by_cases e3 : s(b, c) = e
      · subst e3; simp [hab, hac, hbc, n1, n2, n3]
      · simp [e1, e2, e3, Ne.symm e1, Ne.symm e2, Ne.symm e3]

omit [Fintype V] in
/-- Number of slots of a given sign on a physical edge. -/
theorem card_slots_on_edge {c : ι → ℤ} {t : ι → Finset V} (r : ι → Fin 3 → V)
    (hr : ∀ j, r j 0 ≠ r j 1 ∧ r j 0 ≠ r j 2 ∧ r j 1 ≠ r j 2 ∧
      t j = {r j 0, r j 1, r j 2})
    (sgn : ι → Prop) [DecidablePred sgn] (e : Sym2 V) :
    ((univ.filter fun σ : Occ c × Fin 3 => sgn σ.1.1 ∧ slotBase r σ = e).card : ℤ) =
      ∑ j, (if sgn j then ((c j).natAbs : ℤ) else 0) * indZ (triEdges (t j)) e := by
  rw [card_filter]
  push_cast
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨h01, h02, h12, ht⟩ := hr j
  have hfib := card_edgeOf_fiber h01 h02 h12 e
  rw [card_filter] at hfib
  have hinner : ∀ x : Fin (c j).natAbs,
      (∑ k : Fin 3, if sgn j ∧ slotBase r (⟨j, x⟩, k) = e then (1 : ℤ) else 0) =
        if sgn j then indZ (triEdges (t j)) e else 0 := by
    intro x
    by_cases hs : sgn j
    · simp only [hs, true_and, ite_true, slotBase]
      have := congrArg (fun m : ℕ => (m : ℤ)) hfib
      push_cast at this
      rw [this, indZ, ht]
    · simp [hs]
  rw [Finset.sum_congr rfl fun x _ => hinner x, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  split_ifs <;> simp

omit [Fintype V] in
/-- **Edge-preserving slot matching** from any signed triangle identity (the identity is the
only input; the part structure plays no role). -/
theorem exists_slot_matching_gen {ι : Type*} [Fintype ι] {P : Finset (Sym2 V)}
    {t : ι → Finset V} {c : ι → ℤ}
    (hid : ∀ e : Sym2 V, indZ P e = ∑ j, c j * indZ (triEdges (t j)) e) (r : ι → Fin 3 → V)
    (hr : ∀ j, r j 0 ≠ r j 1 ∧ r j 0 ≠ r j 2 ∧ r j 1 ≠ r j 2 ∧
      t j = {r j 0, r j 1, r j 2}) :
    ∃ μ : {σ : Occ c × Fin 3 // 0 < c σ.1.1} ≃
        {f // f ∈ P} ⊕ {τ : Occ c × Fin 3 // ¬ 0 < c τ.1.1},
      ∀ σ, Sum.elim (fun f => f.1) (fun τ => slotBase r τ.1) (μ σ) = slotBase r σ.1 := by
  classical
  have hfib : ∀ e : Sym2 V,
      Fintype.card {σ : {σ : Occ c × Fin 3 // 0 < c σ.1.1} // slotBase r σ.1 = e} =
        Fintype.card {x : {f // f ∈ P} ⊕ {τ : Occ c × Fin 3 // ¬ 0 < c τ.1.1} //
          Sum.elim (fun f => f.1) (fun τ => slotBase r τ.1) x = e} := by
    intro e
    rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun σ : Occ c × Fin 3 => 0 < c σ.1.1) (fun σ => slotBase r σ = e)),
      Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hnegCard := Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun σ : Occ c × Fin 3 => ¬ 0 < c σ.1.1) (fun σ => slotBase r σ = e))
    change Fintype.card {σ : Occ c × Fin 3 // 0 < c σ.1.1 ∧ slotBase r σ = e} =
      Fintype.card {f : {f // f ∈ P} // f.1 = e} +
        Fintype.card {τ : {τ : Occ c × Fin 3 // ¬ 0 < c τ.1.1} // slotBase r τ.1 = e}
    rw [hnegCard]
    have hP : Fintype.card {f : {f // f ∈ P} // f.1 = e} = if e ∈ P then 1 else 0 := by
      split_ifs with he
      · rw [Fintype.card_eq_one_iff]
        exact ⟨⟨⟨e, he⟩, rfl⟩, fun x => Subtype.ext (Subtype.ext x.2)⟩
      · rw [Fintype.card_eq_zero_iff]
        exact ⟨fun x => he (x.2 ▸ x.1.2)⟩
    rw [hP, Fintype.card_subtype, Fintype.card_subtype]
    have hpos := card_slots_on_edge (c := c) r hr (fun j => 0 < c j) e
    have hneg := card_slots_on_edge (c := c) r hr (fun j => ¬ 0 < c j) e
    have hc := hid e
    have key : ∀ j, (if 0 < c j then ((c j).natAbs : ℤ) else 0) * indZ (triEdges (t j)) e =
        c j * indZ (triEdges (t j)) e +
          (if ¬ 0 < c j then ((c j).natAbs : ℤ) else 0) * indZ (triEdges (t j)) e := by
      intro j
      by_cases hj : 0 < c j
      · simp [hj, abs_of_pos hj]
      · simp only [hj, ite_false, ite_true, zero_mul, not_false_eq_true]
        rw [Int.natCast_natAbs, abs_of_nonpos (not_lt.mp hj)]; ring
    rw [Finset.sum_congr rfl fun j _ => key j, sum_add_distrib, ← hc, ← hneg] at hpos
    have : ((univ.filter fun σ : Occ c × Fin 3 => 0 < c σ.1.1 ∧ slotBase r σ = e).card : ℤ) =
        ((if e ∈ P then 1 else 0 : ℕ) : ℤ) +
          ((univ.filter fun σ : Occ c × Fin 3 => ¬ 0 < c σ.1.1 ∧ slotBase r σ = e).card : ℤ) := by
      rw [hpos, indZ]; split_ifs <;> simp
    exact_mod_cast this
  exact ⟨Equiv.ofFiberEquiv fun e => Fintype.equivOfCardEq (hfib e),
    fun σ => Equiv.ofFiberEquiv_map _ σ⟩

def Matched (G : SimpleGraph V) (P : Finset (Sym2 V)) (K : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : J → ℤ) (r : J → Fin 3 → V),
    Fintype.card (Occ c) ≤ K ∧
    (∀ j, G.IsNClique 3 {r j 0,r j 1,r j 2}) ∧
    ∃ μ : {σ : Occ c × Fin 3 // 0 < c σ.1.1} ≃
        {f // f ∈ P} ⊕ {τ : Occ c × Fin 3 // ¬ 0 < c τ.1.1},
      ∀ σ, Sum.elim (fun f => f.1) (fun τ => slotBase r τ.1) (μ σ) = slotBase r σ.1

omit [Fintype V] in
theorem matched_of_certificate (G : SimpleGraph V) (P : Finset (Sym2 V)) {K : ℕ}
    (hh : PhysCostZ part1 triFam G (indZ P) K) : Matched G P K := by
  obtain ⟨J,inst,t,c,⟨hcopy,hid⟩,hcost⟩ := hh
  have hr0 : ∀ j, ∃ r : Fin 3 → V,
      r 0 ≠ r 1 ∧ r 0 ≠ r 2 ∧ r 1 ≠ r 2 ∧ t j = {r 0,r 1,r 2} := by
    intro j
    obtain ⟨a,b,d,hab,had,hbd,he⟩ := card_eq_three.mp (hcopy j).1.card_eq
    exact ⟨![a,b,d],hab,had,hbd,he⟩
  choose r hr using hr0
  refine ⟨J,inst,c,r,?_,?_,exists_slot_matching_gen hid r hr⟩
  · simp only [Occ,Fintype.card_sigma,Fintype.card_fin]
    have h : ((∑ j, (c j).natAbs : ℕ) : ℤ) ≤ K := by
      rw [Nat.cast_sum]
      simpa only [Int.natCast_natAbs] using hcost
    exact_mod_cast h
  · intro j
    rw [← (hr j).2.2.2]
    exact (hcopy j).1

theorem matched_of_cut {U : Type} [Fintype U] [DecidableEq U] (G : SimpleGraph U)
    [DecidableRel G.Adj] {ρ h : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hh : 0 ≤ h) (hsmall : h ≤ ρ^2/1000000000)
    (hn : 0 < Fintype.card U)
    (hd : ∀ v, (3/4-4*h) * (Fintype.card U : ℝ) ≤ G.degree v)
    (hcut : ∀ S, (NashWilliams18.cutSize G S : ℝ) < (1-ρ/2)*(Fintype.card U : ℝ)^2/4)
    (P : Finset (Sym2 U)) (hP : ∀ f ∈ P, f ∈ G.edgeSet)
    (hdiv : 3 ∣ P.card ∧ ∀ v, 2 ∣ (P.filter (fun e => v ∈ e)).card) :
    Matched G P (16741 * P.card) := by
  apply matched_of_certificate
  push_cast
  exact certificate_of_cut G hρ hρ' hh hsmall hn hd hcut P hP hdiv

#print axioms DLP.PaperD.Below.Slots.matched_of_cut
end DLP.PaperD.Below.Slots
end


noncomputable section
open Classical
namespace DLP.PaperD.Below
open Finset SimpleGraph NashWilliams18
set_option maxHeartbeats 1600000
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Map crossing edges along an embedding. The exceptional edges are counted once. -/
lemma move_cut (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (f : V ↪ W) (E : Finset (Sym2 V))
    (hf : ∀ u v, G.Adj u v → s(u,v) ∉ E → H.Adj (f u) (f v))
    (S : Finset V) (T : Finset W) (hST : ∀ u, f u ∈ T ↔ u ∈ S) :
    cutSize G S ≤ cutSize H T + E.card := by
  let A := G.edgeFinset.filter (fun e => ∃ u v, e = s(u,v) ∧ u ∈ S ∧ v ∉ S)
  have h : (A \ E).map f.sym2Map ⊆ H.edgeFinset.filter
      (fun e => ∃ u v, e = s(u,v) ∧ u ∈ T ∧ v ∉ T) := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    obtain ⟨ha,hE⟩ := mem_sdiff.mp ha
    obtain ⟨hg,u,v,rfl,hu,hv⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr (hf u v (mem_edgeFinset.mp hg) hE),
      f u,f v,rfl,(hST u).mpr hu,fun h => hv ((hST v).mp h)⟩
  have h₁ : (A \ E).card ≤ cutSize H T := by
    have hx := card_le_card h
    rw [card_map] at hx
    exact hx
  change A.card ≤ _
  have h₂ := card_le_card (show A ⊆ (A \ E) ∪ E from by
    intro a ha
    exact mem_union.mpr (or_iff_not_imp_right.mpr fun hn => mem_sdiff.mpr ⟨ha,hn⟩))
  exact h₂.trans ((card_union_le _ _).trans (Nat.add_le_add_right h₁ _))

omit [DecidableEq V] in
/-- Passing to a subset costs at most the number of discarded vertices in each degree. -/
lemma degree_under_embedding (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (f : V ↪ W)
    (hf : ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v)) (u : V) :
    H.degree (f u) + Fintype.card V ≤ G.degree u + Fintype.card W := by
  let A := H.neighborFinset (f u)
  let B := univ.map f
  have h : A ∩ B ⊆ (G.neighborFinset u).map f := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
    obtain ⟨v,_,rfl⟩ := mem_map.mp h₂
    exact mem_map.mpr ⟨v,(G.mem_neighborFinset _ _).mpr
      ((hf _ _).mpr ((H.mem_neighborFinset _ _).mp h₁)),rfl⟩
  have hi : (A ∩ B).card ≤ G.degree u := by
    simpa only [card_map,card_neighborFinset_eq_degree] using card_le_card h
  have hu := card_le_univ (A ∪ B)
  have hab := card_union_add_card_inter A B
  rw [show A.card = H.degree (f u) from H.card_neighborFinset_eq_degree _,
      show B.card = Fintype.card V by simp [B]] at hab
  omega

theorem retained_certificate (C : Complex V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : W ↪ V) (hf : ∀ u v, H.Adj u v ↔ C.graph.Adj (f u) (f v))
    {ρ h d η : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hh : 0 ≤ h)
    (hsmall : h ≤ ρ^2/1000000000) (hd : C.Dense d η) (hd' : d ≤ 1/4+h)
    (hc : cutBound C ρ) (hn : 0 < C.order)
    (hW : (1-h)*C.order ≤ Fintype.card W)
    (P : Finset (Sym2 W)) (hP : ∀ e ∈ P, e ∈ H.edgeSet)
    (he : 3 ∣ P.card ∧ ∀ v, 2 ∣ (P.filter (fun e => v ∈ e)).card) :
    Slots.Matched H P (16741*P.card) := by
  have hs : h ≤ ρ/16 := by nlinarith
  have hW' : 0 < (Fintype.card W : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hn) hW
  have hmn : (Fintype.card W : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast Fintype.card_le_of_injective f f.injective
  refine Slots.matched_of_cut H hρ hρ' hh hsmall (by exact_mod_cast hW') ?_ ?_ P hP he
  · intro u
    have hdeg : C.degree (f u) + (Fintype.card W : ℝ) ≤ (H.degree u : ℝ) + C.order := by
      have heq : C.nbrs (f u) = C.graph.neighborFinset (f u) := by ext; simp
      unfold Complex.degree Complex.order
      rw [heq,card_neighborFinset_eq_degree]
      exact_mod_cast degree_under_embedding H C.graph f hf u
    have hbound := mul_le_mul_of_nonneg_right hd' hn.le
    have hmul := mul_le_mul_of_nonneg_left hmn (show 0 ≤ 3/4-4*h by linarith)
    linarith only [hd.degree (f u),hdeg,hbound,hmul,hW,mul_nonneg hh hn.le]
  · intro S
    have hcut := move_cut H C.graph f ∅ (fun u v h _ => (hf _ _).mp h) S (S.map f)
      (fun u => by simp)
    rw [card_empty,add_zero] at hcut
    refine lt_of_le_of_lt ((Nat.cast_le.mpr hcut).trans (hc _)) ?_
    have hw := pow_le_pow_left₀ (show 0 ≤ (1-h)*C.order from
      mul_nonneg (by linarith) hn.le) hW 2
    rw [mul_pow] at hw
    have hr : 1-ρ < (1-ρ/2)*(1-h)^2 := by
      have hl : 0 ≤ (1-ρ/2)*h^2 := mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith [mul_nonneg hρ.le hh]
    have h₁ := mul_lt_mul_of_pos_right hr (sq_pos_of_pos hn)
    have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1-ρ/2 by linarith)
    linarith only [h₁,h₂]

#print axioms retained_certificate

/-- In each of the three comparison models the two halves are completely joined. -/
lemma model_cut (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hH : ∀ i j : Fin n, i.val < n/2 → n/2 ≤ j.val → H.Adj i j) :
    ∃ S, n/2*(n-n/2) ≤ cutSize H S := by
  let S := univ.filter (fun i : Fin n => i.val < n/2)
  have hS : S.card = n/2 := by
    let f : Fin (n/2) ↪ Fin n := Fin.castLEEmb (Nat.div_le_self _ _)
    have he : S = univ.map f := by
      ext i
      simp only [S,mem_filter,mem_univ,true_and,mem_map]
      exact ⟨fun h => ⟨⟨i.val,h⟩,Fin.ext rfl⟩, by
        rintro ⟨j,rfl⟩
        exact j.isLt⟩
    rw [he,card_map,card_univ,Fintype.card_fin]
  refine ⟨S,?_⟩
  have heq : (S ×ˢ (univ \ S)).card = n/2*(n-n/2) := by
    rw [card_product,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hS]
  rw [← heq]
  apply card_le_card_of_injOn (fun p => s(p.1,p.2))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h
    have hv' := (mem_sdiff.mp hv).2
    simp only [coe_filter,Set.mem_ofPred_eq,mem_edgeFinset]
    exact ⟨(hH u v (mem_filter.mp hu).2 (le_of_not_gt (fun h => hv' (mem_filter.mpr ⟨mem_univ _,h⟩)))),
      u,v,rfl,hu,hv'⟩
  · rintro ⟨u,v⟩ h ⟨x,y⟩ h' he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Prod.ext h₁ h₂
    · have hy := (mem_sdiff.mp (mem_product.mp h').2).2
      exact (hy (h₁ ▸ (mem_product.mp h).1)).elim

lemma close_implies_cut (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hc : IsCloseToExtremal α G) :
    ∃ S, (Fintype.card V : ℝ)^2/4 - 1 ≤
      (cutSize G S : ℝ) + α*(Fintype.card V : ℝ)^2 := by
  let n := Fintype.card V
  have key (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
      (hH : ∀ i j : Fin n, i.val < n/2 → n/2 ≤ j.val → H.Adj i j)
      (h : IsClose α G H) : ∃ S, (n : ℝ)^2/4 - 1 ≤
          (cutSize G S : ℝ) + α*(n : ℝ)^2 := by
    obtain ⟨e,he⟩ := h
    let H' := SimpleGraph.comap (⇑e) H
    let D := symmDiff G.edgeFinset H'.edgeFinset
    obtain ⟨T,hT⟩ := model_cut n H hH
    let S := T.map e.symm.toEmbedding
    let E := D.map e.toEmbedding.sym2Map
    have hmap : ∀ u v, H.Adj u v → s(u,v) ∉ E → G.Adj (e.symm u) (e.symm v) := by
      intro u v huv hn
      by_contra hg
      have hm : s(e.symm u,e.symm v) ∈ H'.edgeFinset := by
        rw [mem_edgeFinset]
        change H.Adj (e (e.symm u)) (e (e.symm v))
        simpa using huv
      have hd : s(e.symm u,e.symm v) ∈ D := by
        unfold D symmDiff
        exact mem_union_right _ (mem_sdiff.mpr ⟨hm, fun h => hg (mem_edgeFinset.mp h)⟩)
      apply hn
      refine mem_map.mpr ⟨_,hd,?_⟩
      change s(e (e.symm u),e (e.symm v)) = _
      simp
    have hcut := hT.trans (move_cut H G e.symm.toEmbedding E hmap T S (fun i => by simp [S]))
    unfold E at hcut
    rw [card_map] at hcut
    have hh : ((n/2 : ℕ) : ℝ) * (↑(n-n/2) : ℝ) ≤ (cutSize G S : ℝ) + D.card := by
      exact_mod_cast hcut
    rw [Nat.cast_sub (Nat.div_le_self _ _)] at hh
    have h₁ : 2*((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have h₂ : (n : ℝ) ≤ 2*((n/2 : ℕ) : ℝ)+1 := by
      exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    change (D.card : ℝ) ≤ α*(n : ℝ)^2 at he
    refine ⟨S,?_⟩
    nlinarith only [hh,he,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rcases hc with h|h|h
  all_goals
    refine key _ ?_ h
    intro i j hi hj
    have hne : i ≠ j := by intro e; subst j; omega
    refine ⟨hne,?_⟩
    unfold quarter
    split_ifs <;> first | decide | omega

#print axioms close_implies_cut

def enlarge (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V ⊕ Fin t) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr i, .inr j => i ≠ j
    | _, _ => True
  symm := ⟨by
    rintro (u|i) (v|j) h
    · exact (show G.Adj u v from h).symm
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro (u|i) h
    · exact (show G.Adj u u from h).ne rfl
    · exact (show i ≠ i from h) rfl⟩

def old (t : ℕ) : V ↪ V ⊕ Fin t := ⟨Sum.inl,Sum.inl_injective⟩
def extra (V : Type) (t : ℕ) : Fin t ↪ V ⊕ Fin t := ⟨Sum.inr,Sum.inr_injective⟩

lemma enlarged_degree (C : Complex V) {h d η : ℝ} (hd : C.Dense d η)
    (hd' : d ≤ 1/4+h) (t : ℕ) (ht : 4*h*C.order ≤ t) (hn : 4 ≤ Fintype.card V) :
    3 * Fintype.card (V ⊕ Fin t) ≤ 4 * (enlarge C.graph t).minDegree := by
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let H := enlarge C.graph t
  obtain ⟨u,hu⟩ := H.exists_minimal_degree_vertex
  change _ ≤ 4 * H.minDegree
  rw [hu,Fintype.card_sum,Fintype.card_fin]
  cases u with
  | inl u =>
    let A := (C.nbrs u).map (old t)
    let B := univ.map (extra V t)
    have hdis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨x,_,rfl⟩ := mem_map.mp ha
      obtain ⟨j,_,he⟩ := mem_map.mp hb
      change Sum.inr j = (Sum.inl x : V ⊕ Fin t) at he
      cases he
    have hsub : A ∪ B ⊆ H.neighborFinset (.inl u) := by
      intro v hv
      apply (H.mem_neighborFinset _ _).mpr
      rcases mem_union.mp hv with hv|hv
      · obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
        exact C.mem_nbrs.mp hx
      · obtain ⟨x,_,rfl⟩ := mem_map.mp hv
        exact True.intro
    have hb := card_le_card hsub
    rw [card_union_of_disjoint hdis,card_neighborFinset_eq_degree] at hb
    simp only [A,B,card_map,card_univ,Fintype.card_fin] at hb
    have hdeg : 3*(C.order+t) ≤ 4*(C.degree u+t) := by
      linarith only [ht,hd.degree u,mul_le_mul_of_nonneg_right hd' (C.order_pos u).le]
    unfold Complex.order Complex.degree at hdeg
    exact (show 3*(Fintype.card V+t) ≤ 4*((C.nbrs u).card+t) by exact_mod_cast hdeg).trans
      (Nat.mul_le_mul_left 4 hb)
  | inr i =>
    have he : H.neighborFinset (.inr i) = univ.erase (.inr i) := by
      ext v
      rw [mem_neighborFinset,mem_erase]
      cases v <;> simp [H,enlarge,eq_comm]
    rw [← card_neighborFinset_eq_degree,he,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_sum,Fintype.card_fin]
    omega

lemma enlarged_cut (C : Complex V) (t : ℕ) (T : Finset (V ⊕ Fin t)) :
    ∃ S, cutSize (enlarge C.graph t) T ≤ cutSize C.graph S + t * Fintype.card (V ⊕ Fin t) := by
  let H := enlarge C.graph t
  let S := univ.filter (fun v : V => Sum.inl v ∈ T)
  let A := C.graph.edgeFinset.filter (fun e => ∃ u v, e = s(u,v) ∧ u ∈ S ∧ v ∉ S)
  let B := (univ : Finset (Fin t × (V ⊕ Fin t))).image (fun p => s(Sum.inr p.1,p.2))
  have hb : B.card ≤ t * Fintype.card (V ⊕ Fin t) := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_prod,Fintype.card_fin]
  have hsub : H.edgeFinset.filter (fun e => ∃ u v, e = s(u,v) ∧ u ∈ T ∧ v ∉ T) ⊆
      A.map (old t).sym2Map ∪ B := by
    intro e he
    obtain ⟨he,u,v,rfl,hu,hv⟩ := mem_filter.mp he
    rcases u with u|i
    · rcases v with v|j
      · exact mem_union_left _ (mem_map.mpr ⟨s(u,v),mem_filter.mpr
          ⟨mem_edgeFinset.mpr (show C.graph.Adj u v from mem_edgeFinset.mp he),
            u,v,rfl,mem_filter.mpr ⟨mem_univ _,hu⟩,fun h => hv (mem_filter.mp h).2⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(j,Sum.inl u),mem_univ _,by exact Sym2.eq_swap⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(i,v),mem_univ _,rfl⟩)
  refine ⟨S,(card_le_card hsub).trans ((card_union_le _ _).trans ?_)⟩
  rw [card_map]
  exact Nat.add_le_add_left hb _

theorem enlarged_nonextremal (C : Complex V) {ρ α h : ℝ}
    (hc : cutBound C ρ) (hr : 0 < ρ) (hr' : ρ ≤ 1) (ha : α ≤ ρ/64)
    (hsmall : h ≤ ρ/4096) (t : ℕ) (ht : (t : ℝ) ≤ 5*h*C.order)
    (hn : 16 ≤ ρ*C.order^2) : ¬ IsCloseToExtremal α (enlarge C.graph t) := by
  intro hclose
  obtain ⟨T,hT⟩ := close_implies_cut _ hclose
  obtain ⟨S,hS⟩ := enlarged_cut C t T
  let N := (Fintype.card (V ⊕ Fin t) : ℝ)
  have hn0 : 0 ≤ C.order := by unfold Complex.order; positivity
  have hN : C.order ≤ N := by simp [N,Complex.order]
  have hsq := pow_le_pow_left₀ hn0 hN 2
  have ht' : (t : ℝ) ≤ ρ/128*N := by
    have hm := mul_le_mul_of_nonneg_right hsmall hn0
    linarith only [ht,hm,mul_le_mul_of_nonneg_left hN hr.le,mul_nonneg hr.le hn0]
  have hb : (cutSize (enlarge C.graph t) T : ℝ) ≤ (cutSize C.graph S : ℝ) + t*N := by
    unfold N
    exact_mod_cast hS
  have hw := mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr hr')
  have hw' := mul_le_mul_of_nonneg_left hsq hr.le
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_right ht' (hn0.trans hN)
  change N^2/4 - 1 ≤ _ + α*N^2 at hT
  linarith only [hT,hb,hc S,hw,hw',h₁,h₂,hn]

#print axioms enlarged_degree
#print axioms enlarged_nonextremal

/- Four free coordinates. A forbidden vertex set for one coordinate may
   depend on all three of the others, but never on that coordinate itself. -/
abbrev Quad (V : Type) := V × V × V × V

def coord (x : Quad V) : Fin 4 → V := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
def pack (p : Fin 4 → V) : Quad V := (p 0,p 1,p 2,p 3)

lemma excluded_quad (i : Fin 4) (B : Quad V → Finset V) (k : ℕ)
    (hb : ∀ x, (B x).card ≤ k)
    (hi : ∀ x y, (∀ j, j ≠ i → coord x j = coord y j) → B x = B y) :
    (univ.filter (fun x : Quad V => coord x i ∈ B x)).card ≤
      Fintype.card V ^ 3 * k := by
  let ins (p : Fin 3 → V) (v : V) := pack (Fin.insertNth i v p)
  let rep (p : Fin 3 → V) := ins p (p 0)
  let bad (p : Fin 3 → V) := (B (rep p)).image (ins p)
  have h₁ (p : Fin 3 → V) (v : V) (j : Fin 3) :
      coord (ins p v) (i.succAbove j) = p j := by
    have hpack (f : Fin 4 → V) : coord (pack f) = f := by
      funext a
      fin_cases a <;> rfl
    unfold ins
    rw [hpack,Fin.insertNth_apply_succAbove]
  have hsub : (univ.filter (fun x : Quad V => coord x i ∈ B x)) ⊆ univ.biUnion bad := by
    intro x hx
    let p := coord x ∘ i.succAbove
    have he : B x = B (rep p) := by
      apply hi
      intro j hj
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hj
      exact (h₁ p (p 0) a).symm
    refine mem_biUnion.mpr ⟨p,mem_univ _,mem_image.mpr ⟨coord x i,he ▸ (mem_filter.mp hx).2,?_⟩⟩
    have heq : (Fin.insertNth i (coord x i) p : Fin 4 → V) = coord x := by
      funext j
      by_cases hj : j = i
      · subst j; rw [Fin.insertNth_apply_same]
      · obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Fin.insertNth_apply_succAbove]
        rfl
    unfold ins
    rw [heq]
    rfl
  refine (card_le_card hsub).trans ?_
  have h := card_biUnion_le_card_mul univ bad k (fun p _ => card_image_le.trans (hb (rep p)))
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin] using h

theorem clean_configuration {M : Finset (Sym2 (Fin 8))} {G : SimpleGraph V}
    {u v a b : V} (B : Fin 4 → Quad V → Finset V) (k : ℕ)
    (hb : ∀ i x, (B i x).card ≤ k)
    (hi : ∀ i x y, (∀ j, j ≠ i → coord x j = coord y j) → B i x = B i y)
    (hc : 4*(Fintype.card V ^ 3*k) < cfgCount M G u v a b) :
    ∃ x, IsCfg M G u v a b x ∧ ∀ i, coord x i ∉ B i x := by
  let A (i) := univ.filter (fun x : Quad V => coord x i ∈ B i x)
  have h := card_biUnion_le_card_mul univ A (Fintype.card V ^ 3*k)
    (fun i _ => excluded_quad i (B i) k (hb i) (hi i))
  rw [card_univ,Fintype.card_fin] at h
  by_contra! hf
  apply (not_le.mpr hc)
  refine le_trans (card_le_card ?_) h
  intro x hx
  obtain ⟨i,hi⟩ := hf x (mem_filter.mp hx).2
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

#print axioms clean_configuration


open TypedTriangle ComplexIncidence OptimizedAnalytic R10 Round8 Round11 Round14
  Round16 DLP.Published.Lee Filter Pseudorandom

/-- The analytic and installation radii need not coincide. -/
theorem enumeration_from_install
    (hinst : ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∃ τ : ℝ, 0 < τ ∧ CutInstall γ τ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ σ : ℝ, 0 < σ ∧ ∀ s : ℝ, 0 < s → s < 1/24 →
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁ ≤ 1/4+σ → d₂ ≤ σ → cutBound C γ →
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        let S := ∑ T, Real.negMulLog (x T)
        let m := (C.graph.edgeFinset.card : ℝ)
        ((exactDesigns C).card : ℝ) ≤ Real.exp (S-(2/3:ℝ)*m+K*C.order^(3/2 : ℝ)) ∧
        (Div3 (edges (TypedEncoding.host C)) →
          (exactDesigns C).Nonempty ∧
          |Real.log (exactDesigns C).card-(S-(2/3:ℝ)*m)| ≤ K*C.order^(2-s)) := by
  obtain ⟨a,ha,hi⟩ := hinst
  obtain ⟨b,hb,hs⟩ := supply
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro γ hγ h
  obtain ⟨τ,hτ,ht⟩ := hi γ hγ (le_min_iff.mp h).1
  obtain ⟨r,hr,hr',N,hq⟩ := hs γ hγ (le_min_iff.mp h).2
  let σ := min τ r
  have hσ : 0 < σ := lt_min hτ hr
  have hτ' : σ ≤ τ := min_le_left _ _
  have hr₁ : σ ≤ r := min_le_right _ _
  have hx : CutInstall γ σ := by
    intro ζ hζ hζ'
    obtain ⟨U,hU,n₀,h₀⟩ := ht ζ hζ hζ'
    refine ⟨U,hU,n₀,?_⟩
    intro n C d η hn hd h₁ h₂ hd' he
    exact h₀ n C hn hd h₁ h₂ (by linarith) (he.trans hτ')
  have hy : Supply γ σ N := by
    intro V _ _ C d η t hn hd hd' he hc ht₀ ht'
    exact hq C hn hd (by linarith) (he.trans hr₁) hc ht₀ (ht'.trans hr₁)
  exact ⟨σ,hσ,fun s => enumeration_of_cut s hx hy hσ (hr₁.trans hr')⟩

#print axioms enumeration_from_install

end DLP.PaperD.Below
end

-- END CHECK
