import Response
import MixedGibbs
import R16ReserveDeletion
import R10DeletionLoadDefect
import Mathlib.Tactic

noncomputable section
namespace DLP.Prescription
open Classical Finset SimpleGraph TypedTriangle ComplexIncidence R10 Response
open Published.Lee Round16
variable {V : Type} [Fintype V]

def ends {C : Complex V} (e : UnorderedEdge C) := e.val.toFinset

lemma two {C : Complex V} (i : UnorderedEdge C) : (ends i).card = 2 := by
  rcases i with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : C.graph.Adj u v := mem_edgeFinset.mp he
    simpa only [ends,Sym2.toFinset_mk_eq] using Finset.card_pair huv.ne

lemma linear (C : Complex V) (i j : UnorderedEdge C) (hne : i ≠ j) :
    ∑ t, unorderedMatrix C i t * unorderedMatrix C j t ≤ 1 := by
  let S := univ.filter fun t : Face C => i.val ∈ triEdges t.val ∧ j.val ∈ triEdges t.val
  have hl : S.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro t ht u hu
    obtain ⟨a,b⟩ := (mem_filter.mp ht).2
    obtain ⟨c,d⟩ := (mem_filter.mp hu).2
    exact Subtype.ext (eq_of_two_edges (C.face_valid _ t.property).card_eq
      (C.face_valid _ u.property).card_eq (fun h => hne (Subtype.ext h)) a b c d)
  calc
    _ = ∑ _t ∈ S, (1 : ℝ) := by
      unfold S
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      by_cases hi : i.val ∈ triEdges t.val <;> by_cases hj : j.val ∈ triEdges t.val <;>
        simp [unorderedMatrix,hi,hj]
    _ ≤ 1 := by simpa using (show (S.card : ℝ) ≤ 1 by exact_mod_cast hl)

lemma no_disjoint (C : Complex V) (i j : UnorderedEdge C)
    (hd : Disjoint (ends i) (ends j)) (t : Face C) :
    unorderedMatrix C i t * unorderedMatrix C j t = 0 := by
  have sub (e : UnorderedEdge C) (he : e.val ∈ triEdges t.val) : ends e ⊆ t.val := by
    rcases e with ⟨e,h⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨a,b,_⟩ := mem_triEdges.mp he
      simp only [ends,Sym2.toFinset_mk_eq]
      exact insert_subset a (singleton_subset_iff.mpr b)
  by_cases hi : i.val ∈ triEdges t.val
  · by_cases hj : j.val ∈ triEdges t.val
    · have h := card_le_card (union_subset (sub i hi) (sub j hj))
      rw [card_union_of_disjoint hd,two,two,(C.face_valid _ t.property).card_eq] at h
      omega
    · simp [unorderedMatrix,hj]
  · simp [unorderedMatrix,hi]

-- vertex incidence

def R (C : Complex V) (i : UnorderedEdge C) (v : V) : ℝ :=
  if v ∈ ends i then 1 else 0

lemma degree_sum (C : Complex V) (v : V) : ∑ i, R C i v = C.degree v := by
  have hh : (C.graph.edgeFinset.filter (fun e => v ∈ e)) =
      (C.nbrs v).image (fun w => s(v,w)) := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro h
        obtain ⟨he,hs⟩ := mem_filter.mp h
        have hxy : C.graph.Adj x y := mem_edgeFinset.mp he
        rcases Sym2.mem_iff.mp hs with rfl | rfl
        · exact mem_image.mpr ⟨_,C.mem_nbrs.mpr hxy,rfl⟩
        · exact mem_image.mpr ⟨_,C.mem_nbrs.mpr hxy.symm,Sym2.eq_swap⟩
      · intro h
        obtain ⟨w,hw,e⟩ := mem_image.mp h
        rw [← e]
        exact mem_filter.mpr ⟨mem_edgeFinset.mpr (C.mem_nbrs.mp hw),by simp⟩
  have inj : Set.InjOn (fun w => s(v,w)) (↑(C.nbrs v) : Set V) := by
    intro x _ y _ h
    exact (Sym2.eq_iff.mp h).elim And.right (fun h => h.2.trans h.1)
  calc
    _ = ∑ e ∈ C.graph.edgeFinset, if v ∈ e then (1:ℝ) else 0 := by
      rw [← sum_attach C.graph.edgeFinset]
      simp only [R,ends,Sym2.mem_toFinset,attach_eq_univ]
    _ = C.degree v := by rw [← sum_filter,hh,sum_const,card_image_of_injOn inj]; simp [Complex.degree]

lemma vertex_sum (C : Complex V) (f : V → ℝ) (u v : V) (he : s(u,v) ∈ C.graph.edgeFinset) :
    ∑ w, R C ⟨s(u,v),he⟩ w*f w = f u+f v := by
  have huv : C.graph.Adj u v := mem_edgeFinset.mp he
  simp only [R,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [show (univ.filter fun w => w ∈ ends (C:=C) ⟨s(u,v),he⟩) = {u,v} by
    ext w; simp [ends],sum_pair huv.ne]

lemma link_sum (C : Complex V) (u v : V) (he : s(u,v) ∈ C.graph.edgeFinset) :
    ∑ t, unorderedMatrix C ⟨s(u,v),he⟩ t = ((C.link u v).card : ℝ) := by
  let a : Edge C := ⟨(u,v),mem_edgeFinset.mp he⟩
  have h := unordered_load C (fun _ => 1) a
  rw [Incidence.load_const,degree_eq_link_card] at h
  simp only [mul_one] at h
  exact h

-- spectral comparison

lemma ends_inj (C : Complex V) : Function.Injective (ends (C:=C)) := by
  rintro ⟨e,he⟩ ⟨f,hf⟩ h
  apply Subtype.ext
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      have hab : C.graph.Adj a b := mem_edgeFinset.mp he
      have hac : a = c ∨ a = d := by
        apply Sym2.mem_iff.mp
        apply Sym2.mem_toFinset.mp
        rw [show s(c,d).toFinset = s(a,b).toFinset from h.symm]
        simp
      have hbc : b = c ∨ b = d := by
        apply Sym2.mem_iff.mp
        apply Sym2.mem_toFinset.mp
        rw [show s(c,d).toFinset = s(a,b).toFinset from h.symm]
        simp
      apply Sym2.eq_iff.mpr
      grind

lemma row_one {I T : Type} [Fintype I] [Fintype T] (A : I → T → ℝ) (i : I) :
    ∑ j, gram univ A (fun _ => 1) i j = ∑ t, A i t * (∑ j, A j t) := by
  simp only [gram,one_mul,mul_sum]
  rw [sum_comm]

lemma spectral (C : Complex V) {d₁ d₂ s : ℝ} (hd : C.Dense d₁ d₂)
    (hreg : 4*d₁+3*d₂ ≤ 1-s) (x : UnorderedEdge C → ℝ) :
    s*C.order * (∑ i, (x i)^2) ≤ ∑ t, (pull (unorderedMatrix C) x t)^2 := by
  let G := gram univ (unorderedMatrix C) (fun _ => 1)
  let B := gram univ (R C) (fun _ => 1)
  have hpsd (y : UnorderedEdge C → ℝ) : 0 ≤ ∑ i, y i*act B y i := by
    unfold B
    rw [gram_form]
    exact sum_nonneg fun _ _ => by positivity
  have off (i j : UnorderedEdge C) (hij : i ≠ j) : G i j ≤ B i j := by
    have hn (v : V) : 0 ≤ R C i v * R C j v := by
      unfold R
      split_ifs <;> norm_num
    simp only [G,B,gram,one_mul]
    by_cases h : Disjoint (ends i) (ends j)
    · simp only [no_disjoint C i j h,sum_const_zero]
      exact sum_nonneg fun v _ => hn v
    · obtain ⟨v,a,b⟩ := Finset.not_disjoint_iff.mp h
      refine (linear C i j hij).trans ?_
      simpa only [R,ite_eq_left a,ite_eq_left b,one_mul] using
        (single_le_sum (f:=fun v => R C i v * R C j v) (fun v _ => hn v) (mem_univ v))
  have rows (i : UnorderedEdge C) : s*C.order ≤ ∑ j, (G i j - B i j) := by
    unfold G B
    rw [sum_sub_distrib,row_one (unorderedMatrix C) i,row_one (R C) i]
    simp only [unordered_column_sum,degree_sum,← sum_mul]
    rcases i with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [vertex_sum,link_sum]
      have hi : C.degree u + C.degree v - C.order ≤ ((C.common u v).card : ℝ) :=
        card_inter_lower (C.nbrs u) (C.nbrs v)
      have hm : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card :=
        by exact_mod_cast C.missing_card_add_link u v
      linarith only [hi,hm,hd.degree u,hd.degree v,hd.missing u v (mem_edgeFinset.mp he),
        mul_le_mul_of_nonneg_right hreg C.order_nonneg]
  have h := row_gap G B (fun _ _ => by simp [G,gram,mul_comm])
    (fun _ _ => by simp [B,gram,mul_comm]) hpsd off rows x
  unfold G at h
  rw [gram_form univ (unorderedMatrix C) (fun _ => 1) x] at h
  simpa only [one_mul] using h

-- prescriptions

variable {C : Complex V}

def used (P : Finset (Face C)) := P.biUnion fun t => triEdges t.val

def Packing (P : Finset (Face C)) : Prop :=
  (P : Set (Face C)).Pairwise fun t u => Disjoint (triEdges t.val) (triEdges u.val)

def residual (P : Finset (Face C)) :=
  restrictGraph C (C.graph.deleteEdges (↑(used P) : Set (Sym2 V)))

lemma subfaces (P : Finset (Face C)) : (residual P).faces ⊆ C.faces :=
  fun _ h => ((mem_restrictGraph_faces C _ _).mp h).1

lemma subedges (t : Face C) : triEdges t.val ⊆ C.graph.edgeFinset := by
  have ha := (TypedEncoding.isAllowed_iff C t.val).mpr t.property
  exact fun _ h => mem_edgeFinset.mpr (mem_filter.mp (triEdges_subset_edges ha h)).2

lemma face_pull (q : Sym2 V → ℝ) (t : Face C) :
    pull (unorderedMatrix C) (fun i => q i.val) t = ∑ e ∈ triEdges t.val, q e := by
  calc
    _ = ∑ e ∈ C.graph.edgeFinset, if e ∈ triEdges t.val then q e else 0 := by
      rw [← sum_attach]
      simp only [pull,attach_eq_univ,unorderedMatrix,ite_mul,one_mul,zero_mul]
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (subedges t)]

def UnitLoad (C : Complex V) (w : Face C → ℝ) : Prop :=
  ∀ i, ∑ t, unorderedMatrix C i t*w t = 1

lemma price_sum {w : Face C → ℝ} (hw : UnitLoad C w) (q : Sym2 V → ℝ) :
    ∑ t, w t*(∑ e ∈ triEdges t.val, q e) = ∑ e ∈ C.graph.edgeFinset, q e := by
  simp only [← face_pull,pull,mul_sum]
  rw [sum_comm,← sum_attach C.graph.edgeFinset q,attach_eq_univ]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = (∑ t, unorderedMatrix C i t*w t)*q i.val := by
      rw [sum_mul]
      exact sum_congr rfl fun t _ => by ring
    _ = _ := by rw [hw,one_mul]

lemma pack_sum {P : Finset (Face C)} (hP : Packing P)
    (he : (residual P).graph.edgeFinset = C.graph.edgeFinset \ used P)
    {w : Face C → ℝ} {p : Face (residual P) → ℝ}
    (hw : UnitLoad C w) (hp : UnitLoad (residual P) p) (q : Sym2 V → ℝ) :
    (∑ t, p t*(∑ e ∈ triEdges t.val,q e)) + (∑ t ∈ P, ∑ e ∈ triEdges t.val,q e) =
      ∑ t, w t*(∑ e ∈ triEdges t.val,q e) := by
  have hs : used P ⊆ C.graph.edgeFinset := by
    intro e h
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp h
    exact subedges t ht
  rw [price_sum hw,price_sum hp,he,← sum_biUnion hP]
  exact sum_sdiff hs

lemma mass_eq {P : Finset (Face C)} (hP : Packing P)
    (he : (residual P).graph.edgeFinset = C.graph.edgeFinset \ used P)
    {w : Face C → ℝ} {p : Face (residual P) → ℝ}
    (hw : UnitLoad C w) (hp : UnitLoad (residual P) p) :
    ∑ t, p t = (∑ t, w t) - P.card := by
  have h := pack_sum hP he hw hp (fun _ => 1)
  have tri {D : Complex V} (t : Face D) : (triEdges t.val).card = 3 :=
    card_triEdges_three (D.face_valid _ t.property).card_eq
  simp only [sum_const,tri,nsmul_eq_mul,Nat.cast_ofNat,mul_one,← sum_mul] at h
  linarith

-- stationarity

def entropy {D : Complex V} (w : Face D → ℝ) := -(∑ t, w t*Real.log (w t))

def prices (r : UnorderedEdge C → ℝ) (e : Sym2 V) : ℝ :=
  if h : e ∈ C.graph.edgeFinset then r ⟨e,h⟩ else 0

lemma log_price {w : Face C → ℝ} {r : UnorderedEdge C → ℝ}
    (hn : 0 < C.order) (hw : ∀ t, 0 < w t)
    (hr : ∀ t, Real.log (C.order*w t) = pull (unorderedMatrix C) r t) (t : Face C) :
    ∑ e ∈ triEdges t.val, prices r e = Real.log C.order + Real.log (w t) := by
  rw [← face_pull,← Real.log_mul hn.ne' (hw t).ne',hr]
  have h : (fun i : UnorderedEdge C => prices r i.val) = r := by
    funext i
    simp [prices,i.property]
  rw [h]

lemma stationarity {P : Finset (Face C)} (hP : Packing P)
    (he : (residual P).graph.edgeFinset = C.graph.edgeFinset \ used P)
    {w : Face C → ℝ} {p : Face (residual P) → ℝ} {r : UnorderedEdge C → ℝ}
    (hn : 0 < C.order) (hw : ∀ t, 0 < w t)
    (hw' : UnitLoad C w) (hp : UnitLoad (residual P) p)
    (hr : ∀ t, Real.log (C.order*w t) = pull (unorderedMatrix C) r t) :
    -(∑ t, p t * Real.log (restrictFaceWeights (subfaces P) w t)) =
      entropy w + ∑ t ∈ P, Real.log (w t) := by
  have h := pack_sum hP he hw' hp (prices r)
  have ht (t : Face (residual P)) :
      ∑ e ∈ triEdges t.val, prices r e =
        Real.log C.order + Real.log (restrictFaceWeights (subfaces P) w t) :=
    log_price hn hw hr ⟨t.val,subfaces P t.property⟩
  simp only [ht,log_price hn hw hr,mul_add,sum_add_distrib,← sum_mul,sum_const,
    nsmul_eq_mul,mass_eq hP he hw' hp] at h
  unfold entropy
  linarith only [h]

lemma log_ratio {P : Finset (Face C)}
    {w : Face C → ℝ} {p : Face (residual P) → ℝ} {r : UnorderedEdge C → ℝ}
    {r' : UnorderedEdge (residual P) → ℝ}
    (hn : 0 < C.order) (hw : ∀ t, 0 < w t) (hp : ∀ t, 0 < p t)
    (hr : ∀ t, Real.log (C.order*w t) = pull (unorderedMatrix C) r t)
    (hr' : ∀ t, Real.log (C.order*p t) = pull (unorderedMatrix (residual P)) r' t)
    (t : Face (residual P)) :
    pull (unorderedMatrix (residual P)) (fun i => r' i - prices r i.val) t =
      Real.log (p t / restrictFaceWeights (subfaces P) w t) := by
  have hu : 0 < restrictFaceWeights (subfaces P) w t := hw _
  have ht := log_price hn hw hr ⟨t.val,subfaces P t.property⟩
  change (∑ e ∈ triEdges t.val,prices r e) =
    Real.log C.order + Real.log (restrictFaceWeights (subfaces P) w t) at ht
  have hsub (A : UnorderedEdge (residual P) → Face (residual P) → ℝ)
      (x y : UnorderedEdge (residual P) → ℝ) :
      pull A (fun i => x i-y i) t = pull A x t - pull A y t := by
    simp only [pull,mul_sub,sum_sub_distrib]
  rw [hsub (unorderedMatrix (residual P)) r' (fun i => prices r i.val),
    ← hr',face_pull,ht,Real.log_mul hn.ne' (hp t).ne',
    Real.log_div (hp t).ne' hu.ne']
  ring

-- lost loads

def loss (P : Finset (Face C)) (v : V) : ℝ := (C.nbrs v \ (residual P).nbrs v).card

def defect (P : Finset (Face C)) (w : Face C → ℝ) (i : UnorderedEdge (residual P)) :=
  1 - push univ (unorderedMatrix (residual P)) (restrictFaceWeights (subfaces P) w) i

lemma defect_eq (P : Finset (Face C)) (w : Face C → ℝ)
    {p : Face (residual P) → ℝ} (hp : UnitLoad (residual P) p) :
    push univ (unorderedMatrix (residual P))
      (fun t => p t-restrictFaceWeights (subfaces P) w t) = defect P w := by
  funext i
  simp only [defect,push,mul_sub,sum_sub_distrib,hp i]

lemma local_loss (P : Finset (Face C)) {w : Face C → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ M) (h : UnitLoad C w)
    (u v : V) (he : s(u,v) ∈ (residual P).graph.edgeFinset) :
    |defect P w ⟨s(u,v),he⟩| ≤ M*(loss P u+loss P v) := by
  have huv : (residual P).graph.Adj u v := mem_edgeFinset.mp he
  have hg : (residual P).graph ≤ C.graph := fun _ _ h' => (deleteEdges_adj.mp h').1
  apply deletion_load_defect C (residual P) hg (subfaces P) w hM hw h u v huv
  have hs : (residual P).link u v ⊆ C.link u v :=
    fun _ ha => C.mem_link.mpr (subfaces P ((residual P).mem_link.mp ha))
  have hc : (((C.link u v) \ ((residual P).link u v)).card : ℝ) +
      ((residual P).link u v).card = (C.link u v).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  have hl : ((C.link u v).card : ℝ) - loss P u - loss P v ≤ ((residual P).link u v).card :=
    restrictGraph_link_lower C _ huv
  linarith only [hc,hl]

lemma loss_squares (P : Finset (Face C)) {w : Face C → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ M) (h : UnitLoad C w) :
    ∑ i, (defect P w i)^2 ≤ 2*M^2 * (C.order * ∑ v, (loss P v)^2) := by
  let J := residual P
  have hi (i : UnorderedEdge J) :
      (defect P w i)^2 ≤ 2*M^2 * ∑ v, R J i v * (loss P v)^2 := by
    rcases i with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [vertex_sum]
      apply (sq_le_sq.mpr ((local_loss P hM hw h u v he).trans (le_abs_self _))).trans
      nlinarith only [sq_nonneg (M*(loss P u-loss P v))]
  apply (sum_le_sum (fun i _ => hi i)).trans
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul,degree_sum]
  have hv : J.degree v ≤ C.order := by
    unfold Complex.degree Complex.order
    exact_mod_cast card_le_univ (J.nbrs v)
  exact mul_le_mul_of_nonneg_right hv (sq_nonneg _)

-- explicit constants

def potential (σ : ℝ) := mixed_uniformPotentialBound (9/(σ/8)) (globalPotentialFactor (σ/8))
def lower (σ : ℝ) := Real.exp (-6*potential σ)
def upper (σ : ℝ) := Real.exp (3*potential σ)
def coercivity (σ : ℝ) := lower σ * (σ/2)
def ratio (σ : ℝ) := 2*upper σ/coercivity σ
def radius (σ : ℝ) := min (σ/8) (coercivity σ/(12*total (ratio σ)*upper σ))
def remainder (σ : ℝ) := 36*total (ratio σ)*(upper σ)^3/(coercivity σ)^2

lemma constants {σ : ℝ} (hs : 0 < σ) :
    0 < coercivity σ ∧ 0 < ratio σ ∧ 0 < total (ratio σ) ∧ 0 < radius σ := by
  have hc : 0 < coercivity σ := by unfold coercivity lower; positivity
  have hk : 0 < ratio σ := by unfold ratio upper; positivity
  have ht : 0 < total (ratio σ) := by unfold total leak; positivity
  exact ⟨hc,hk,ht,lt_min (by positivity) (by unfold upper; positivity)⟩

lemma small {σ Δ n : ℝ} (hs : 0 < σ) (hn : 0 < n) (h : Δ ≤ radius σ*n) :
    3*(total (ratio σ)*((upper σ/n*(Δ+Δ))/coercivity σ)) ≤ 1/2 := by
  obtain ⟨hc,_,ht,_⟩ := constants hs
  have hW : 0 < upper σ := Real.exp_pos _
  have h' := h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h'
  field_simp
  linarith only [h']

def Optimum (D : Complex V) (w : Face D → ℝ) : Prop :=
  UnitLoad D w ∧ (∀ t, 0 < w t) ∧
    ∀ y : Face D → ℝ, (∀ t, 0 ≤ y t) → UnitLoad D y → entropy y ≤ entropy w

lemma optimum [Nonempty V] (D : Complex V) {d₁ d₂ σ : ℝ} (hd : D.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hs : 0 < σ) (hs1 : σ ≤ 1)
    (hr : 4*d₁+3*d₂ ≤ 1-σ/2) :
    ∃ (w : Face D → ℝ) (r : UnorderedEdge D → ℝ), Optimum D w ∧
      (∀ t, Real.log (D.order*w t) = pull (unorderedMatrix D) r t) ∧
      ∀ t, lower σ/D.order ≤ w t ∧ w t ≤ upper σ/D.order := by
  obtain ⟨w,r,hl,hm,hg,hb,_⟩ := mixed_optimum D hd h₁ h₂ (σ:=σ/8)
    (by positivity) (by linarith) Fintype.card_pos (by linarith)
  have hn := D.order_pos (Classical.choice ‹Nonempty V›)
  refine ⟨w,r,⟨hl,fun t => lt_of_lt_of_le (div_pos (Real.exp_pos _) hn) (hb t).1,?_⟩,hg,hb⟩
  intro y hy hy'
  simpa only [Real.negMulLog,neg_mul,sum_neg_distrib,entropy] using hm y hy hy'

-- main result

def blocks (D : Complex V) : ℝ := (D.graph.edgeFinset.card : ℝ)/3

lemma mass_blocks {w : Face C → ℝ} (h : UnitLoad C w) : ∑ t, w t = blocks C := by
  have hh := price_sum h (fun _ => 1)
  have tri (t : Face C) : (triEdges t.val).card = 3 :=
    card_triEdges_three (C.face_valid _ t.property).card_eq
  simp only [sum_const,tri,nsmul_eq_mul,Nat.cast_ofNat,mul_one,← sum_mul] at hh
  unfold blocks
  linarith only [hh]

def phi {D : Complex V} (w : Face D → ℝ) := entropy w - 2*blocks D

def lost (P : Finset (Face C)) (w : Face C → ℝ) :=
  (∑ t, w t) - ∑ t, restrictFaceWeights (subfaces P) w t

lemma lost_eq (P : Finset (Face C)) (w : Face C → ℝ) :
    lost P w = ∑ t : Face C with t.val ∉ (residual P).faces, w t := by
  let f : Face (residual P) ↪ Face C :=
    ⟨fun t => ⟨t.val,subfaces P t.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : Face C => a.val) h)⟩
  have hf : univ.map f = univ.filter (fun t : Face C => t.val ∈ (residual P).faces) := by
    ext t
    simp only [mem_map,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro h
      exact ⟨⟨t.val,h⟩,rfl⟩
  have h := sum_filter_add_sum_filter_not univ
    (fun t : Face C => t.val ∈ (residual P).faces) w
  rw [← hf,sum_map] at h
  unfold lost
  rw [← h]
  exact add_sub_cancel_left _ _

def normal (D : Complex V) (u : Face D → ℝ) (y : UnorderedEdge D → ℝ) :=
  push univ (unorderedMatrix D) (fun t => u t * pull (unorderedMatrix D) y t)

lemma normal_injective [Nonempty V] {D : Complex V} {d₁ d₂ s : ℝ}
    (hd : D.Dense d₁ d₂) (hs : 0 < s) (hr : 4*d₁+3*d₂ ≤ 1-s)
    {u : Face D → ℝ} (hu : ∀ t, 0 < u t) : Function.Injective (normal D u) := by
  intro x y h
  let z (i : UnorderedEdge D) := x i - y i
  have hz (i) : normal D u z i = 0 := by
    have hi := congrFun h i
    simp only [normal,push,pull,z,mul_sub,sum_sub_distrib] at hi ⊢
    exact sub_eq_zero.mpr hi
  have hg := gram_form univ (unorderedMatrix D) u z
  rw [gram_act univ (unorderedMatrix D) u z] at hg
  change (∑ i, z i * normal D u z i) = _ at hg
  simp only [hz,mul_zero,sum_const_zero] at hg
  have ht (t) : pull (unorderedMatrix D) z t = 0 := by
    have ht' := (sum_eq_zero_iff_of_nonneg
      (fun t _ => mul_nonneg (hu t).le (sq_nonneg _))).mp hg.symm t (mem_univ t)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ht').resolve_left (hu t).ne')
  have hg' := spectral D hd hr z
  simp only [ht,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero] at hg'
  have hn := D.order_pos (Classical.choice ‹Nonempty V›)
  have hz' := nonpos_of_mul_nonpos_right hg' (mul_pos hs hn)
  funext i
  have hi : z i ^ 2 ≤ 0 :=
    (single_le_sum (f:=fun j => z j^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hz'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

lemma error_scale {n κ W H Δ S : ℝ} (hn : 0 < n) (hk : 0 < κ) :
    9*(H*((W/n*(Δ+Δ))/κ))*((2*(W/n)^2*(n*S))/κ) =
      (36*H*W^3/κ^2)*Δ/n^2*S := by
  field_simp
  ring

/-- The finite second-order formula for a prescribed packing. All constants
depend only on the slack. Both optima and the correction are constructed. -/
theorem packing_response [Nonempty V] (C : Complex V) {d₁ d₂ σ Δ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hs : 0 < σ)
    (hr : 4*d₁+3*d₂ ≤ 1-σ)
    (P : Finset (Face C)) (hP : Packing P)
    (hΔ : ∀ v, (((used P).filter (fun e => v ∈ e)).card : ℝ) ≤ Δ)
    (hsparse : Δ ≤ radius σ*C.order) :
    ∃ (w : Face C → ℝ) (p : Face (residual P) → ℝ) (y : UnorderedEdge (residual P) → ℝ),
      Optimum C w ∧ Optimum (residual P) p ∧
      normal (residual P) (restrictFaceWeights (subfaces P) w) y = defect P w ∧
      Function.Injective (normal (residual P) (restrictFaceWeights (subfaces P) w)) ∧
      |(phi p - phi w - ∑ t ∈ P, Real.log (w t)) -
        (3*P.card-lost P w-(∑ i, defect P w i*y i)/2)| ≤
        remainder σ * Δ / C.order^2 * ∑ v, (loss P v)^2 := by
  let J := residual P
  have hn := C.order_pos (Classical.choice ‹Nonempty V›)
  have hΔ0 : 0 ≤ Δ := (Nat.cast_nonneg _).trans (hΔ (Classical.choice ‹Nonempty V›))
  have hs1 : σ ≤ 1 := by linarith only [hr,h₁,h₂]
  have hdel : Δ ≤ σ/8*C.order :=
    hsparse.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le)
  obtain ⟨_,_,he,hnbr,_⟩ := reserve_deletion_geometry C (used P) hΔ
  have hj : J.Dense (d₁+σ/8) d₂ :=
    dense_after_reserve_deletion C (used P) hd (fun v => (hΔ v).trans hdel)
  have hreg : 4*(d₁+σ/8)+3*d₂ ≤ 1-σ/2 := by linarith only [hr]
  obtain ⟨w,r,hw,hrw,bw⟩ := optimum C hd h₁ h₂ hs hs1 (by linarith only [hr,hs])
  obtain ⟨p,r',hp,hrp,bp⟩ := optimum J hj (by positivity) h₂ hs hs1 hreg
  let u := restrictFaceWeights (subfaces P) w
  let A := unorderedMatrix J
  let θ (i : UnorderedEdge J) := r' i - prices r i.val
  let M := upper σ/C.order
  have hW : 0 < upper σ := Real.exp_pos _
  have hM : 0 ≤ M := (div_pos hW hn).le
  obtain ⟨hc,hk,ht,_⟩ := constants hs
  have ha := div_pos (show 0 < lower σ from Real.exp_pos _) hn
  have gap (x : UnorderedEdge J → ℝ) :
      coercivity σ * (∑ i, (x i)^2) ≤ lower σ/C.order*(∑ t, (pull A x t)^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (spectral J hj hreg x) ha.le)
    change _ ≤ lower σ/C.order * (σ/2*C.order * _)
    unfold coercivity
    exact le_of_eq (by field_simp)
  have bounds (t : Face J) : lower σ/C.order ≤ min (p t) (u t) ∧
      max (p t) (u t)/coercivity σ ≤ ratio σ/(2*C.order) := by
    have hu : lower σ/C.order ≤ u t ∧ u t ≤ M := bw ⟨t.val,subfaces P t.property⟩
    refine ⟨le_min (bp t).1 hu.1,?_⟩
    apply (div_le_div_of_nonneg_right (max_le (bp t).2 hu.2) hc.le).trans
    change upper σ/C.order/coercivity σ ≤ _
    unfold ratio
    exact le_of_eq (by field_simp)
  have hm := mass_eq hP he hw.1 hp.1
  rw [mass_blocks hw.1] at hm
  have hu : ∑ t, u t = blocks C - lost P w := by
    unfold lost
    rw [mass_blocks hw.1,sub_sub_cancel]
  have hwM (t) : 0 ≤ w t ∧ w t ≤ M := ⟨(hw.2.1 t).le,(bw t).2⟩
  have hz (i : UnorderedEdge J) : |defect P w i| ≤ M*(Δ+Δ) := by
    rcases i with ⟨e,he'⟩
    induction e using Sym2.ind with
    | _ a b =>
      exact (local_loss P hM hwM hw.1 a b he').trans
        (mul_le_mul_of_nonneg_left (add_le_add (hnbr a) (hnbr b)) hM)
  have nn (i : UnorderedEdge J) (t : Face J) : 0 ≤ A i t := by
    unfold A unorderedMatrix
    split <;> norm_num
  obtain ⟨y,hy,_,hresp⟩ := incidence_response (ends (C:=J)) (ends_inj J) two hn
    univ A nn (fun t _ => unordered_column_sum J t) (linear J)
    (fun i j h t _ => no_disjoint J i j h t)
    _ _ _ (M*(Δ+Δ)) ha hk.le hc (by positivity) gap p u θ (defect P w)
    (entropy w) (∑ t ∈ P, Real.log (w t)) (blocks C) P.card (lost P w)
    (fun t _ => bounds t) hm hu (stationarity hP he hn hw.2.1 hw.1 hp.1 hrw)
    (fun t _ => log_ratio (P:=P) hn hw.2.1 hp.2.1 hrw hrp t)
    (defect_eq P w hp.1) hz (small hs hn hsparse)
  have hinj : Function.Injective (normal J u) :=
    normal_injective hj (by positivity) hreg (fun t => hw.2.1 ⟨t.val,subfaces P t.property⟩)
  refine ⟨w,p,y,hw,hp,hy,hinj,?_⟩
  have hb : blocks J = blocks C - P.card := (mass_blocks hp.1).symm.trans hm
  unfold phi
  rw [hb]
  apply hresp.trans
  unfold remainder
  rw [← error_scale hn hc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (loss_squares P hM hwM hw.1) hc.le) (by positivity)

end DLP.Prescription

#print axioms DLP.Prescription.two
#print axioms DLP.Prescription.linear
#print axioms DLP.Prescription.no_disjoint
#print axioms DLP.Prescription.degree_sum
#print axioms DLP.Prescription.vertex_sum
#print axioms DLP.Prescription.link_sum
#print axioms DLP.Prescription.ends_inj
#print axioms DLP.Prescription.row_one
#print axioms DLP.Prescription.spectral
#print axioms DLP.Prescription.subfaces
#print axioms DLP.Prescription.subedges
#print axioms DLP.Prescription.face_pull
#print axioms DLP.Prescription.price_sum
#print axioms DLP.Prescription.pack_sum
#print axioms DLP.Prescription.mass_eq
#print axioms DLP.Prescription.log_price
#print axioms DLP.Prescription.stationarity
#print axioms DLP.Prescription.log_ratio
#print axioms DLP.Prescription.defect_eq
#print axioms DLP.Prescription.local_loss
#print axioms DLP.Prescription.loss_squares
#print axioms DLP.Prescription.constants
#print axioms DLP.Prescription.small
#print axioms DLP.Prescription.optimum
#print axioms DLP.Prescription.mass_blocks
#print axioms DLP.Prescription.lost_eq
#print axioms DLP.Prescription.normal_injective
#print axioms DLP.Prescription.error_scale
#print axioms DLP.Prescription.packing_response
