module
public import Mathlib.Tactic
public import Inactive

open Finset Classical
noncomputable section
namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

/- Quantitative clipping. The unit of a clipped row entry is 6Y.
   All inequalities are homogeneous, including when Y = 0. -/
@[expose] public def clipped (φ w : Sym2 V → ℝ) (u v : V) : ℝ :=
  if C.graph.Adj u v then min (6*cubeMass C w) (C.order * starSlack C φ w s(u,v)) else 0

@[expose] public def rowTotal (φ w : Sym2 V → ℝ) (u : V) :=
  ∑ z, clipped C φ w u z

@[expose] public def shortfall (w : Sym2 V → ℝ) (u : V) :=
  max 0 (cubeMass C w - C.order * level C w u)

@[expose] public def clipLoss (φ w : Sym2 V → ℝ) :=
  ∑ u, ∑ v ∈ C.nbrs u, (C.order * starSlack C φ w s(u,v) - clipped C φ w u v)

@[expose] public def missingBoth (u v : V) :=
  C.order - (((C.nbrs u) ∪ (C.nbrs v)).card : ℝ)

@[expose] public def faceError (φ w : Sym2 V → ℝ) (u v : V) :=
  ∑ z, |clipped C φ w u z + clipped C φ w v z -
    (if z ∈ C.link u v then 6*cubeMass C w else 0)|

@[expose] public def rowDist (φ w : Sym2 V → ℝ) (u v : V) :=
  let g := fun (a : ℝ) => min a (6*cubeMass C w-a)
  ∑ z, |g (clipped C φ w u z) - g (clipped C φ w v z)|

@[expose] public def pairCost (φ w : Sym2 V → ℝ) (d₁ d₂ : ℝ) (u v : V) :=
  faceError C φ w u v + 6*cubeMass C w*(((C.link u v).card : ℝ)-(1-2*d₁-d₂)*C.order)

@[expose] public def activeLoss (φ w : Sym2 V → ℝ) (d₁ d₂ : ℝ) :=
  (∑ u, ∑ v ∈ C.nbrs u, sampleMass C w s(u,v) *
    pairCost C φ w d₁ d₂ u v) / 2

omit [DecidableEq V] in
private lemma clip_level {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u : V) :
    0 ≤ level C w u := pow_nonneg (sum_nonneg fun _ _ => hw _) 3

omit [DecidableEq V] in
private lemma clip_range {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) (u v : V) :
    0 ≤ clipped C φ w u v ∧ clipped C φ w u v ≤ 6*cubeMass C w := by
  have hy : 0 ≤ cubeMass C w := sum_nonneg fun i _ => clip_level C hw i
  unfold clipped
  split
  · rename_i h
    exact ⟨le_min (by positivity) (mul_nonneg C.order_nonneg (hs u v h)),min_le_left _ _⟩
  · exact ⟨le_rfl,by positivity⟩

omit [DecidableEq V] in
private lemma short_sum (w : Sym2 V → ℝ) :
    2*(∑ u, shortfall C w u) = levelError C w := by
  have h (u : V) : 2 * shortfall C w u =
      |C.order * level C w u - cubeMass C w| + cubeMass C w - C.order * level C w u := by
    unfold shortfall
    rcases le_total (C.order * level C w u) (cubeMass C w) with h|h
    · rw [max_eq_right (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [max_eq_left (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [mul_sum]
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum]
  change levelError C w + C.order*cubeMass C w - C.order*cubeMass C w = _
  ring

private lemma miss_bounds {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {u v : V} (huv : C.graph.Adj u v) :
    0 ≤ missingBoth C u v ∧
    (1-2*d₁-d₂)*C.order + missingBoth C u v ≤ ((C.link u v).card : ℝ) := by
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ _)),?_⟩
  have h : (((C.nbrs u) ∪ (C.nbrs v)).card : ℝ) + (C.common u v).card =
      C.degree u + C.degree v := by
    unfold Complex.common Complex.degree
    exact_mod_cast card_union_add_card_inter (C.nbrs u) (C.nbrs v)
  have h' : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card := by
    exact_mod_cast C.missing_card_add_link u v
  unfold missingBoth
  linarith only [h,h',hd.degree u,hd.degree v,hd.missing u v huv]

private lemma clip_triangle {φ w : Sym2 V → ℝ} (hφ : C.Covered φ)
    (hw : ∀ e, 0 ≤ w e) (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {u v z : V} (ht : C.Tri u v z) :
    6*cubeMass C w ≤ clipped C φ w u v + clipped C φ w u z + clipped C φ w v z +
      2*(shortfall C w u + shortfall C w v + shortfall C w z) := by
  obtain ⟨a,b,c⟩ := C.tri_adj ht
  have low (i : V) : cubeMass C w - C.order * level C w i ≤ shortfall C w i := le_max_right _ _
  have pos (i : V) : 0 ≤ shortfall C w i := le_max_left _ _
  have aux (i j : V) (h : C.graph.Adj i j) :
      clipped C φ w i j = 6*cubeMass C w ∨
      clipped C φ w i j = C.order*(level C w i+level C w j+φ s(i,j)) := by
    unfold clipped
    rw [ite_eq_left h]
    exact min_choice _ _
  have p := (clip_range C hw hs u v).1
  have q := (clip_range C hw hs u z).1
  have r := (clip_range C hw hs v z).1
  rcases aux u v a with h|h
  · linarith [pos u,pos v,pos z]
  rcases aux u z b with i|i
  · linarith [pos u,pos v,pos z]
  rcases aux v z c with j|j
  · linarith [pos u,pos v,pos z]
  linarith only [h,i,j,low u,low v,low z,mul_nonneg C.order_nonneg (hφ u v z ht)]

/-- Comparison for any present pair. The term n H_uv vanishes on active pairs. -/
public theorem pair_clipping (d₁ d₂ : ℝ)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    (u v : V) :
    pairCost C φ w d₁ d₂ u v ≤
      rowTotal C φ w u + rowTotal C φ w v - 6*cubeMass C w*((1-2*d₁-d₂)*C.order) +
      4*C.order*(shortfall C w u+shortfall C w v) + 2*levelError C w +
      2*C.order*clipped C φ w u v := by
  let H := clipped C φ w
  let A (z : V) := if z ∈ C.link u v then 6*cubeMass C w else 0
  let e := shortfall C w
  have ha : ∑ z, A z = ((C.link u v).card : ℝ) * (6*cubeMass C w) := by
    unfold A
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have point (z : V) : |H u z + H v z - A z| ≤
      H u z + H v z - A z + (4*(e u+e v)+2*H u v) + 4*e z := by
    have p : 0 ≤ H u v := (clip_range C hw hs u v).1
    have ep (i : V) : 0 ≤ e i := le_max_left _ _
    refine abs_le.mpr ⟨?_,by linarith [ep u,ep v,ep z]⟩
    unfold A
    split
    · rename_i h
      have t := clip_triangle C hφ hw hs (C.mem_link.mp h)
      unfold H e
      linarith only [t]
    have q : 0 ≤ H u z := (clip_range C hw hs u z).1
    have r : 0 ≤ H v z := (clip_range C hw hs v z).1
    linarith [ep u,ep v,ep z]
  have h := sum_le_sum (s := univ) fun z _ => point z
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,ha,
    sum_const,nsmul_eq_mul,card_univ,← mul_sum] at h
  change faceError C φ w u v ≤ rowTotal C φ w u + rowTotal C φ w v -
    ((C.link u v).card : ℝ)*(6*cubeMass C w) +
    C.order*(4*(shortfall C w u + shortfall C w v)+2*clipped C φ w u v) +
    4*(∑ z, shortfall C w z) at h
  unfold pairCost
  linarith only [h,short_sum C w]

private lemma fold_distance {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ M) (hb' : b ≤ M) (t : ℝ) (ht : t = 0 ∨ t = M) :
    |min a (M-a) - min b (M-b)| ≤ |a+b-t| := by
  have p := le_abs_self (a+b-t)
  have q := neg_le_abs (a+b-t)
  rcases ht with ht|ht <;> rw [abs_le] <;>
    rcases min_choice a (M-a) with e|e <;>
    rcases min_choice b (M-b) with f|f <;>
    constructor <;> linarith [min_le_left a (M-a),min_le_right a (M-a),
      min_le_left b (M-b),min_le_right b (M-b)]

/-- The folded distance and the error in the sum of two rows are
    controlled by the same face error, even for a nonactive pair. -/
public theorem row_control {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) (u v : V) :
    rowDist C φ w u v ≤ faceError C φ w u v ∧
    |rowTotal C φ w u + rowTotal C φ w v - ((C.link u v).card : ℝ)*(6*cubeMass C w)| ≤
      faceError C φ w u v := by
  constructor
  · refine sum_le_sum fun z _ => ?_
    obtain ⟨p,q⟩ := clip_range C hw hs u z
    obtain ⟨r,s⟩ := clip_range C hw hs v z
    exact fold_distance p r q s _ (by split <;> simp)
  · let A (z : V) := if z ∈ C.link u v then 6*cubeMass C w else 0
    have ha : ∑ z, A z = ((C.link u v).card : ℝ) * (6*cubeMass C w) := by
      unfold A
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    unfold rowTotal
    rw [← ha,← sum_add_distrib,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _

omit [DecidableEq V] in
private lemma reverse_rows (g : V → V → ℝ) :
    (∑ u, ∑ v ∈ C.nbrs u, g v u) = ∑ u, ∑ v ∈ C.nbrs u, g u v := by
  simp only [Complex.nbrs,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : C.graph.Adj u v
  · simp [h,h.symm]
  simp [h,show ¬ C.graph.Adj v u from fun he => h he.symm]

omit [DecidableEq V] in
private lemma sum_clipped (φ w : Sym2 V → ℝ) (d₁ : ℝ) :
    (∑ u, rowTotal C φ w u) + clipLoss C φ w =
    2*C.order*((1-d₁)*C.order*cubeMass C w + degreeLoss C w d₁ + edgeTotal C φ) := by
  have hr (u : V) : rowTotal C φ w u =
      ∑ v ∈ C.nbrs u, clipped C φ w u v := by
    unfold rowTotal
    rw [Complex.nbrs,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : C.graph.Adj u v <;> simp [clipped,h]
  have total : (∑ u, rowTotal C φ w u) + clipLoss C φ w =
      C.order * (∑ u, ∑ v ∈ C.nbrs u, (level C w u + level C w v + φ s(u,v))) := by
    unfold clipLoss
    simp_rw [hr]
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [add_sub_cancel]
    rfl
  have h : (∑ u, ∑ _v ∈ C.nbrs u, level C w u) =
      (1-d₁)*C.order*cubeMass C w + degreeLoss C w d₁ := by
    unfold cubeMass degreeLoss
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_const,nsmul_eq_mul]
    change C.degree u * level C w u =
      (1-d₁)*C.order*level C w u + level C w u * excess C d₁ u
    unfold excess
    ring
  rw [total]
  simp only [sum_add_distrib]
  rw [reverse_rows C (fun i _ => level C w i),h]
  unfold edgeTotal
  ring

omit [DecidableEq V] in
public theorem price_recovery (φ w : Sym2 V → ℝ) :
    (∑ u, ∑ v ∈ C.nbrs u,
      |C.order*φ s(u,v) - (clipped C φ w u v - 2*cubeMass C w)|) ≤
      clipLoss C φ w + 2*C.order*levelError C w := by
  let e := fun u => |C.order*level C w u - cubeMass C w|
  have h := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := C.nbrs u)
    fun v hv => show |C.order*φ s(u,v) - (clipped C φ w u v - 2*cubeMass C w)| ≤
      (C.order*starSlack C φ w s(u,v)-clipped C φ w u v) + (e u+e v) from by
        have h : clipped C φ w u v ≤ C.order*starSlack C φ w s(u,v) := by
          rw [clipped,ite_eq_left (C.mem_nbrs.mp hv)]
          exact min_le_right _ _
        have t : starSlack C φ w s(u,v) = level C w u + level C w v + φ s(u,v) := rfl
        rw [t] at h ⊢
        unfold e
        apply abs_le.mpr
        constructor <;> linarith [le_abs_self (C.order*level C w u-cubeMass C w),
          le_abs_self (C.order*level C w v-cubeMass C w),
          neg_le_abs (C.order*level C w u-cubeMass C w),
          neg_le_abs (C.order*level C w v-cubeMass C w)]
  have he : (∑ u, ∑ _v ∈ C.nbrs u, e u) ≤ C.order*levelError C w := by
    unfold levelError
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (abs_nonneg _)
  simp only [sum_add_distrib] at h
  rw [reverse_rows C (fun i _ => e i)] at h
  unfold clipLoss
  linarith only [h,he]

private lemma centered_row {n Y f y U : ℝ} (hn : 0 ≤ n) (hy : 0 ≤ y) (hY : 0 ≤ Y)
    (h0 : 0 ≤ U) (h1 : U ≤ 6*n*Y) :
    n*(f*(U+4*n*max 0 (Y-n*y))) ≤
      Y*U + 5*n*Y*|n*y-Y| + n*Y*(n*y-Y) + 5*n^2*Y*(|f-y|+(f-y)) := by
  have he : 0 ≤ max 0 (Y-n*y) := le_max_left _ _
  have ht : max 0 (Y-n*y) ≤ Y := max_le hY (sub_le_self _ (mul_nonneg hn hy))
  have hu : U+4*n*max 0 (Y-n*y) ≤ 10*n*Y := by
    linarith only [h1,mul_le_mul_of_nonneg_left ht hn]
  have hf : n*(f-y)*(U+4*n*max 0 (Y-n*y)) ≤ 5*n^2*Y*(|f-y|+(f-y)) := by
    rcases le_total y f with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hn (sub_nonneg.mpr h))]
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr h)) (show 0 ≤ U+4*n*max 0 (Y-n*y) by positivity)]
  rcases le_total Y (n*y) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rw [max_eq_left (sub_nonpos.mpr h)] at hf ⊢
    linarith only [hf,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h)]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  rw [max_eq_right (sub_nonneg.mpr h)] at hf ⊢
  linarith only [hf,mul_nonneg (sub_nonneg.mpr h) h0,mul_nonneg hn (sq_nonneg (Y-n*y))]

private def rowCharge (φ w : Sym2 V → ℝ) (u : V) :=
  rowTotal C φ w u + 4*C.order*shortfall C w u

omit [DecidableEq V] in
private lemma integrate_rows {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) :
    C.order * (∑ u, fairMass C w u * rowCharge C φ w u) ≤
      cubeMass C w * (∑ u, rowTotal C φ w u) +
      5*C.order*cubeMass C w*levelError C w + 10*C.order^2*cubeMass C w*variation C w := by
  have hY : 0 ≤ cubeMass C w := sum_nonneg fun i _ => clip_level C hw i
  have hU (u : V) : rowTotal C φ w u ≤ 6*C.order*cubeMass C w := by
    have h := sum_le_sum (s := univ) fun z _ => (clip_range C hw hs u z).2
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    change rowTotal C φ w u ≤ C.order*(6*cubeMass C w) at h
    linarith only [h]
  have h := sum_le_sum (s := univ) fun u _ =>
    centered_row (f := fairMass C w u) C.order_nonneg (clip_level C hw u) hY
      (sum_nonneg fun z _ => (clip_range C hw hs u z).1) (hU u)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,fair_total,
    sum_const,nsmul_eq_mul,card_univ] at h
  change C.order*(∑ u, fairMass C w u * rowCharge C φ w u) ≤
    cubeMass C w * (∑ u, rowTotal C φ w u) +
    5*C.order*cubeMass C w*levelError C w +
    C.order*cubeMass C w*(C.order*cubeMass C w - C.order*cubeMass C w) +
    5*C.order^2*cubeMass C w*((∑ u, |fairMass C w u - starLoad C w u ^ 3|) +
      (cubeMass C w - cubeMass C w)) at h
  unfold variation
  linarith only [h]

private lemma integrate_active (d₁ d₂ : ℝ)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0) :
    activeLoss C φ w d₁ d₂ ≤ 2*(∑ u, fairMass C w u * rowCharge C φ w u) +
    cubeMass C w*(2*levelError C w - 6*cubeMass C w*((1-2*d₁-d₂)*C.order)) := by
  let W := rowCharge C φ w
  let μ := sampleMass C w
  let A := 2*levelError C w - 6*cubeMass C w*((1-2*d₁-d₂)*C.order)
  let g (u v : V) := μ s(u,v) * W u
  have point (u v : V) (h : C.graph.Adj u v) :
      μ s(u,v)*pairCost C φ w d₁ d₂ u v ≤
        g u v + g v u + μ s(u,v)*A := by
    unfold g
    rw [show s(v,u) = s(u,v) from Sym2.eq_swap]
    by_cases hzero : w s(u,v) = 0
    · have hz : μ s(u,v) = 0 := by simp [μ,sampleMass,hzero]
      simp [hz]
    have hp : 0 ≤ μ s(u,v) := mul_nonneg (hw _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hc : clipped C φ w u v = 0 := by
      have hy : 0 ≤ cubeMass C w := sum_nonneg fun i _ => clip_level C hw i
      rw [clipped,ite_eq_left h,(mul_eq_zero.mp (hk u v h).2).resolve_left hzero,mul_zero,
        min_eq_right (by positivity)]
    have hi := pair_clipping C d₁ d₂ hφ hw (fun i j a => (hk i j a).1) u v
    rw [hc] at hi
    unfold A W rowCharge
    linarith only [mul_le_mul_of_nonneg_left hi hp]
  have h := sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := C.nbrs u) fun v hv => point u v (C.mem_nbrs.mp hv)
  simp only [sum_add_distrib,← sum_mul] at h
  rw [reverse_rows C g] at h
  have hg : (∑ u, ∑ v ∈ C.nbrs u, g u v) = 2*(∑ u, fairMass C w u * W u) := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold g
    rw [← sum_mul,← mul_assoc]
    unfold fairMass
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  rw [hg] at h
  have hm : (∑ u, ∑ v ∈ C.nbrs u, μ s(u,v)) = 2*cubeMass C w := by
    have t : (∑ u, ∑ v ∈ C.nbrs u, μ s(u,v))/2 = cubeMass C w := sample_total C w
    linarith
  rw [hm] at h
  unfold A W μ at h
  unfold activeLoss
  linarith only [h]

/-- Joint budget for the active face error, common nonneighbors and clipping.
    Centering the row estimate reduces the coefficient of the level error to 12. -/
public theorem clipping_budget {d₁ d₂ σ : ℝ}
    (hr : 4*d₁+3*d₂+σ ≤ 1) {φ w : Sym2 V → ℝ} (hφ : C.Covered φ)
    (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0) :
    C.order*activeLoss C φ w d₁ d₂ + 2*cubeMass C w*clipLoss C φ w ≤
    C.order*cubeMass C w*(4*degreeLoss C w d₁ + 2*budget C φ w σ +
      20*C.order*variation C w + 12*levelError C w) := by
  have h1 := integrate_active C d₁ d₂ hφ hw hk
  have h2 := integrate_rows C hw (φ := φ) fun i j h => (hk i j h).1
  have h3 := congrArg (fun t => cubeMass C w * t) (sum_clipped C φ w d₁)
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left h1 C.order_nonneg,h2,h3,
    mul_le_mul_of_nonneg_right hr (sq_nonneg (C.order*cubeMass C w))]

/-- The cost in the budget controls both row statistics and the number of
    common nonneighbors. Here the density assumption first enters. -/
public theorem pair_control {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {u v : V} (huv : C.graph.Adj u v) :
    faceError C φ w u v + 6*cubeMass C w*missingBoth C u v ≤ pairCost C φ w d₁ d₂ u v ∧
    rowDist C φ w u v ≤ pairCost C φ w d₁ d₂ u v ∧
    |rowTotal C φ w u + rowTotal C φ w v - 6*cubeMass C w*((1-2*d₁-d₂)*C.order)| ≤
      pairCost C φ w d₁ d₂ u v := by
  obtain ⟨hp,hq⟩ := miss_bounds C hd huv
  obtain ⟨ha,hb⟩ := row_control C hw hs u v
  have hy : 0 ≤ cubeMass C w := sum_nonneg fun i _ => clip_level C hw i
  have hr := mul_le_mul_of_nonneg_left hq hy
  have hk := mul_nonneg hy hp
  unfold pairCost
  refine ⟨by linarith only [hr],by linarith only [hr,hk,ha],?_⟩
  obtain ⟨h1,h2⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [hr,hk,h1],by linarith only [h2]⟩

public theorem losses_nonneg {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    0 ≤ activeLoss C φ w d₁ d₂ ∧ 0 ≤ clipLoss C φ w := by
  have hy : 0 ≤ cubeMass C w := sum_nonneg fun i _ => clip_level C hw i
  constructor
  · unfold activeLoss
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v hv => ?_) (by norm_num)
    have hl := C.link_card_lower hd (C.mem_nbrs.mp hv)
    exact mul_nonneg (mul_nonneg (hw _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg (by positivity) (sub_nonneg.mpr hl)))
  · unfold clipLoss
    refine sum_nonneg fun u _ => sum_nonneg fun v hv => sub_nonneg.mpr ?_
    rw [clipped,ite_eq_left (C.mem_nbrs.mp hv)]
    exact min_le_right _ _

/-- All conclusions use one and the same symmetric optimizer. -/
public theorem near_slope_clipping {d₁ d₂ σ θ τ : ℝ} (hd : C.Dense d₁ d₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hs : 0 < σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (hp0 : 0 < redMass C φ)
    (ht : 0 < θ) (hτ : 8*θ ≤ τ) (hτ1 : τ ≤ 1) (hsmall : 945*σ ≤ θ^10*τ)
    (hprice : (2+13*τ)*edgeTotal C φ ≤ σ*(2*redMass C φ+edgeTotal C φ)) :
    ∃ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) ∧
      (∀ u v, ¬ C.graph.Adj u v → w s(u,v) = 0) ∧
      (∀ b : Sym2 V → ℝ, (∀ e, 0 ≤ b e) → originalPotential C φ b ≤ originalPotential C φ w) ∧
      (∀ u v, C.graph.Adj u v →
        0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0) ∧
      0 < cubeMass C w ∧
      variation C w ≤ θ*cubeMass C w ∧
      τ*levelError C w ≤ 64*θ*C.order*cubeMass C w ∧
      τ*activeLoss C φ w d₁ d₂ ≤ 794*θ*C.order*(cubeMass C w)^2 ∧
      τ*clipLoss C φ w ≤ 397*θ*C.order^2*cubeMass C w ∧
      τ*(∑ u, ∑ v ∈ C.nbrs u,
        |C.order*φ s(u,v) - (clipped C φ w u v - 2*cubeMass C w)|) ≤
          525*θ*C.order^2*cubeMass C w := by
  obtain ⟨_,_,_,w,hw,off,opt,hk,hy,hv,_,hj,_⟩ :=
    near_slope_uniform C hd hd₁ hd₂ hs hr hφ hp0 ht hτ hτ1 hsmall hprice
  have htau : 0 < τ := by linarith
  have hst : σ ≤ θ := by
    have hpow : θ^10 ≤ θ^1 := pow_le_pow_of_le_one ht.le (by linarith) (by decide)
    linarith only [hs,hsmall,hpow,mul_le_of_le_one_right (pow_nonneg ht.le 10) hτ1]
  have hp : redMass C φ ≤ C.order*cubeMass C w := by
    have h := price_mass_bound C hd hφ hw hk
    change 2*redMass C φ ≤ _ at h
    have h1 : (1+d₂)*cubeMass C w + 2*variation C w ≤ 2*cubeMass C w := by
      linarith only [hv,mul_le_mul_of_nonneg_right
        (show 1+d₂+2*θ ≤ 2 by linarith) hy.le]
    linarith only [h,mul_le_mul_of_nonneg_left h1 C.order_nonneg]
  have hn := pos_of_mul_pos_left (hp0.trans_le hp) hy.le
  have ha : 0 ≤ remainder C w := by
    unfold remainder edgeTotal
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_) (by norm_num)
    exact mul_nonneg (hw _) (by simp only [edgeDefect, Sym2.lift_mk]; positivity)
  have hdg : degreeLoss C w d₁ ≤ budget C φ w σ := by
    unfold budget
    linarith only [degree_budget C hd hs.le hr hφ hw hk,mul_nonneg hn.le ha]
  have hΔ : 0 ≤ edgeTotal C φ := by
    have h0 : 0 ≤ degreeLoss C w d₁ := sum_nonneg fun u _ =>
      mul_nonneg (clip_level C hw u) (sub_nonneg.mpr (hd.degree u))
    unfold budget at hdg
    linarith only [h0,hdg,mul_pos hs (mul_pos hn hy)]
  have hb : budget C φ w σ ≤ θ*C.order*cubeMass C w := by
    unfold budget
    linarith only [hprice,mul_nonneg (show 0 ≤ 13*τ-σ by linarith) hΔ,
      mul_le_mul_of_nonneg_left hp hs.le,mul_le_mul_of_nonneg_right hst (mul_pos hn hy).le]
  have hcost : τ*(4*degreeLoss C w d₁ + 2*budget C φ w σ +
      20*C.order*variation C w + 12*levelError C w) ≤ 794*θ*C.order*cubeMass C w := by
    linarith only [hj,mul_le_mul_of_nonneg_left (hdg.trans hb) htau.le,
      mul_le_mul_of_nonneg_left hb htau.le,mul_le_mul_of_nonneg_left hv (mul_pos htau hn).le,
      mul_le_mul_of_nonneg_right hτ1 (mul_pos ht (mul_pos hn hy)).le]
  have h := mul_le_mul_of_nonneg_left (clipping_budget C hr hφ hw hk) htau.le
  have h' := mul_le_mul_of_nonneg_left hcost (mul_pos hn hy).le
  obtain ⟨h1,h2⟩ := losses_nonneg C (φ := φ) hd hw
  have hl : τ*clipLoss C φ w ≤ 397*θ*C.order^2*cubeMass C w := by
    apply le_of_mul_le_mul_left _ hy
    linarith only [h,h',mul_nonneg (mul_pos htau hn).le h1]
  refine ⟨w,hw,off,opt,hk,hy,hv,hj,?_,hl,?_⟩
  · apply le_of_mul_le_mul_left _ hn
    linarith only [h,h',mul_nonneg (mul_pos htau hy).le h2]
  · linarith only [hl,mul_le_mul_of_nonneg_left (price_recovery C φ w) htau.le,
      mul_le_mul_of_nonneg_left hj hn.le]

/- A quantitative rectangle argument, with no passage to a subsequence. -/
private def Joint (M t a b : ℝ) (P Q : Prop) :=
  (P ∨ Q) ∧ (a+b ≤ t ∨ (P ∧ Q ∧ |a+b-M| ≤ t))

private lemma cross_arm {M t a b d : ℝ} {P Q R : Prop} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hg : min a (M-a) ≤ t)
    (h₁ : Joint M t a b P Q) (h₂ : Joint M t d b R Q)
    (h : ¬ (P ∧ R ∧ a ≤ 3*t ∧ d ≤ 3*t)) : Q ∧ b ≤ 3*t := by
  by_cases hp : P
  · by_cases hr : R
    · by_cases hq : Q
      · refine ⟨hq,?_⟩
        rcases h₁.2 with i|⟨_,_,i⟩
        · linarith
        rcases h₂.2 with j|⟨_,_,j⟩
        · linarith
        obtain ⟨i₁,i₂⟩ := abs_le.mp i
        obtain ⟨j₁,j₂⟩ := abs_le.mp j
        rcases min_le_iff.mp hg with le|le
        · exact False.elim (h ⟨hp,hr,by linarith,by linarith⟩)
        linarith
      have i := h₁.2.resolve_right (fun x => hq x.2.1)
      have j := h₂.2.resolve_right (fun x => hq x.2.1)
      exact False.elim (h ⟨hp,hr,by linarith,by linarith⟩)
    exact ⟨h₂.1.resolve_left hr,by linarith [h₂.2.resolve_right (fun x => hr x.1)]⟩
  exact ⟨h₁.1.resolve_left hp,by linarith [h₁.2.resolve_right (fun x => hp x.1)]⟩

omit [DecidableEq V] in
private lemma clip_comm (φ w : Sym2 V → ℝ) (u v : V) :
    clipped C φ w u v = clipped C φ w v u := by
  unfold clipped
  rw [show s(u,v)=s(v,u) from Sym2.eq_swap]
  by_cases h : C.graph.Adj u v
  · simp [h,h.symm]
  simp [h,show ¬ C.graph.Adj v u from fun he => h he.symm]

@[expose] public def thirdError (φ w : Sym2 V → ℝ) (u v z : V) :=
  |clipped C φ w u z + clipped C φ w v z -
    (if z ∈ C.link u v then 6*cubeMass C w else 0)|

private lemma joint_of_link (φ w : Sym2 V → ℝ) {u v z : V} {t : ℝ}
    (hp : C.graph.Adj u z ∨ C.graph.Adj v z)
    (h : thirdError C φ w u v z ≤ t) :
    Joint (6*cubeMass C w) t (clipped C φ w u z) (clipped C φ w v z)
      (C.graph.Adj u z) (C.graph.Adj v z) := by
  refine ⟨hp,?_⟩
  unfold thirdError at h
  split at h
  · rename_i hz
    exact Or.inr ⟨(C.tri_adj (C.mem_link.mp hz)).2.1,(C.tri_adj (C.mem_link.mp hz)).2.2,h⟩
  rw [sub_zero] at h
  exact Or.inl ((le_abs_self _).trans h)

private lemma joint_rev {M t a b : ℝ} {P Q : Prop} (h : Joint M t a b P Q) :
    Joint M t b a Q P := by
  refine ⟨h.1.symm,?_⟩
  rw [add_comm b a]
  exact h.2.imp_right fun x => ⟨x.2.1,x.1,x.2.2⟩

/-- Across two pairs, either diagonal supplies two present small entries.
    The four adjacency disjunctions exclude a common nonneighbor. -/
public theorem small_diagonal {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {u v i j : V} {t : ℝ} (ht : 0 ≤ t)
    (hg : min (clipped C φ w u i) (6*cubeMass C w - clipped C φ w u i) ≤ t)
    (p : C.graph.Adj u i ∨ C.graph.Adj v i) (q : C.graph.Adj u j ∨ C.graph.Adj v j)
    (r : C.graph.Adj i u ∨ C.graph.Adj j u) (s : C.graph.Adj i v ∨ C.graph.Adj j v)
    (a : thirdError C φ w u v i ≤ t) (b : thirdError C φ w u v j ≤ t)
    (c : thirdError C φ w i j u ≤ t) (d : thirdError C φ w i j v ≤ t) :
    (C.graph.Adj u i ∧ C.graph.Adj v j ∧ clipped C φ w u i ≤ 3*t ∧ clipped C φ w v j ≤ 3*t) ∨
    (C.graph.Adj u j ∧ C.graph.Adj v i ∧ clipped C φ w u j ≤ 3*t ∧ clipped C φ w v i ≤ 3*t) := by
  have h₁ := joint_of_link C φ w p a
  have h₂ := joint_rev (joint_of_link C φ w q b)
  have h₃ := joint_of_link C φ w r c
  have h₄ := joint_rev (joint_of_link C φ w s d)
  rw [clip_comm C φ w i u,clip_comm C φ w j u,C.graph.adj_comm i u,C.graph.adj_comm j u] at h₃
  rw [clip_comm C φ w i v,clip_comm C φ w j v,C.graph.adj_comm i v,C.graph.adj_comm j v] at h₄
  by_cases h : C.graph.Adj u i ∧ C.graph.Adj v j ∧
      clipped C φ w u i ≤ 3*t ∧ clipped C φ w v j ≤ 3*t
  · exact Or.inl h
  have l := cross_arm ht (clip_range C hw hs u i).1 (clip_range C hw hs v i).1 (clip_range C hw hs v j).1 hg h₁ h₄ h
  have m := cross_arm ht (clip_range C hw hs u i).1 (clip_range C hw hs u j).1 (clip_range C hw hs v j).1 hg h₃ h₂ h
  exact Or.inr ⟨m.1,l.1,m.2,l.2⟩

omit [DecidableEq V] in
private lemma row_triangle (φ w : Sym2 V → ℝ) (u i j : V) :
    rowDist C φ w u i ≤ rowDist C φ w u j + rowDist C φ w i j := by
  unfold rowDist
  dsimp only
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  let g (x : V) := min (clipped C φ w x z) (6*cubeMass C w-clipped C φ w x z)
  change |g u-g i| ≤ |g u-g j| + |g i-g j|
  rw [abs_sub_comm (g i) (g j)]
  exact abs_sub_le _ _ _

/-- A finite replacement for the compactness step in the two-pair argument.
    The two pairs need not be independent and need not have positive weight. -/
public theorem rectangle_bound {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {u v i j : V} (huv : C.graph.Adj u v) (hij : C.graph.Adj i j)
    {t : ℝ} (ht : 0 ≤ t)
    (hg : min (clipped C φ w u i) (6*cubeMass C w - clipped C φ w u i) ≤ t)
    (p : C.graph.Adj u i ∨ C.graph.Adj v i) (q : C.graph.Adj u j ∨ C.graph.Adj v j)
    (r : C.graph.Adj i u ∨ C.graph.Adj j u) (s : C.graph.Adj i v ∨ C.graph.Adj j v)
    (a : thirdError C φ w u v i ≤ t) (b : thirdError C φ w u v j ≤ t)
    (c : thirdError C φ w i j u ≤ t) (d : thirdError C φ w i j v ≤ t) :
    rowDist C φ w u i ≤ pairCost C φ w d₁ d₂ u v + 2*pairCost C φ w d₁ d₂ i j +
      4*C.order*(shortfall C w u+shortfall C w v+shortfall C w i+shortfall C w j) +
      4*levelError C w + 12*C.order*t := by
  let D := rowDist C φ w
  let U := rowTotal C φ w
  let e := shortfall C w
  let Q := 6*cubeMass C w*((1-2*d₁-d₂)*C.order)
  have small (x y : V) (h : C.graph.Adj x y) (ht' : clipped C φ w x y ≤ 3*t) :
      D x y ≤ U x + U y - Q + 4*C.order*(e x+e y) + 2*levelError C w + 6*C.order*t := by
    have h1 := (pair_control C hd hw hs h).2.1
    have h2 := pair_clipping C d₁ d₂ hφ hw hs x y
    unfold D U Q e
    linarith only [h1,h2,mul_le_mul_of_nonneg_left ht' C.order_nonneg]
  have nn (x y : V) : 0 ≤ rowDist C φ w x y := sum_nonneg fun z _ => abs_nonneg _
  have top := (abs_le.mp (pair_control C hd hw hs huv).2.2).2
  have top' := (abs_le.mp (pair_control C hd hw hs hij).2.2).2
  have he := (pair_control C hd hw hs hij).2.1
  rcases small_diagonal C hw hs ht hg p q r s a b c d with ⟨x,y,h,k⟩|⟨x,y,h,k⟩
  · have h1 := small _ _ x h
    have h2 := small _ _ y k
    unfold D U Q e at h1 h2
    linarith only [h1,h2,top,top',nn v j,nn i j,he]
  have h1 := small _ _ x h
  have h2 := small _ _ y k
  unfold D U Q e at h1 h2
  linarith only [h1,h2,top,top',nn v i,he,row_triangle C φ w u i j]

@[expose] public def crossCost (φ w : Sym2 V → ℝ) (u v z : V) :=
  thirdError C φ w u v z + if C.graph.Adj u z ∨ C.graph.Adj v z then 0 else 6*cubeMass C w

@[expose] public def rowExcess (φ w : Sym2 V → ℝ) (u i : V) :=
  max 0 (rowDist C φ w u i - 12*C.order*min (clipped C φ w u i)
    (6*cubeMass C w-clipped C φ w u i))

private def pairCharge (φ w : Sym2 V → ℝ) (d₁ d₂ : ℝ) (u v : V) :=
  2*pairCost C φ w d₁ d₂ u v + 4*C.order*(shortfall C w u + shortfall C w v) +
    2*levelError C w

omit [DecidableEq V] in
private lemma excess_range {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) (u i : V) :
    0 ≤ rowExcess C φ w u i ∧ rowExcess C φ w u i ≤ 6*C.order*cubeMass C w := by
  have hy : 0 ≤ cubeMass C w := sum_nonneg fun k _ => clip_level C hw k
  have hn := C.order_nonneg
  have hg (x y : V) : 0 ≤ min (clipped C φ w x y) (6*cubeMass C w-clipped C φ w x y) ∧
      min (clipped C φ w x y) (6*cubeMass C w-clipped C φ w x y) ≤ 6*cubeMass C w := by
    obtain ⟨a,b⟩ := clip_range C hw hs x y
    exact ⟨le_min a (sub_nonneg.mpr b),(min_le_left _ _).trans b⟩
  refine ⟨le_max_left _ _,max_le (by positivity) ((sub_le_self _
    (mul_nonneg (by positivity) (hg u i).1)).trans ?_)⟩
  calc
    rowDist C φ w u i ≤ ∑ _z : V, 6*cubeMass C w := by
      refine sum_le_sum fun z _ => abs_le.mpr ?_
      obtain ⟨a,b⟩ := hg u z
      obtain ⟨c,d⟩ := hg i z
      constructor <;> linarith
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; unfold Complex.order; ring

private lemma cross_range {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) (u v z : V) :
    0 ≤ crossCost C φ w u v z ∧ crossCost C φ w u v z ≤ 12*cubeMass C w := by
  have hy : 0 ≤ cubeMass C w := sum_nonneg fun k _ => clip_level C hw k
  obtain ⟨a,b⟩ := clip_range C hw hs u z
  obtain ⟨c,d⟩ := clip_range C hw hs v z
  unfold crossCost
  split
  · rw [add_zero]
    unfold thirdError
    refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
    split <;> constructor <;> linarith
  · rename_i h
    obtain ⟨hu,hv⟩ := not_or.mp h
    have hz : z ∉ C.link u v := fun hm => hu (C.tri_adj (C.mem_link.mp hm)).2.1
    unfold thirdError
    rw [show clipped C φ w u z = 0 by simp [clipped,hu],
      show clipped C φ w v z = 0 by simp [clipped,hv]]
    simp only [hz,↓reduceIte,add_zero,sub_zero,abs_zero,zero_add]
    constructor <;> linarith

private lemma cross_sum {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {u v : V} (huv : C.graph.Adj u v) :
    (∑ z, crossCost C φ w u v z) ≤ pairCost C φ w d₁ d₂ u v := by
  have h (z : V) : (if C.graph.Adj u z ∨ C.graph.Adj v z then 0 else 6*cubeMass C w) =
      6*cubeMass C w - (if z ∈ C.nbrs u ∪ C.nbrs v then 6*cubeMass C w else 0) := by
    simp only [mem_union,Complex.mem_nbrs]
    split <;> simp
  unfold crossCost
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  have h1 := (pair_control C hd hw hs huv).1
  unfold missingBoth at h1
  change faceError C φ w u v + (C.order*(6*cubeMass C w) -
    (((C.nbrs u ∪ C.nbrs v).card : ℝ) * (6*cubeMass C w))) ≤ _
  linarith only [h1]

private lemma rectangle_cost {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {u v i j : V} (huv : C.graph.Adj u v) (hij : C.graph.Adj i j) :
    rowExcess C φ w u i ≤ pairCharge C φ w d₁ d₂ u v + pairCharge C φ w d₁ d₂ i j +
      12*C.order*(crossCost C φ w u v i + crossCost C φ w u v j +
        crossCost C φ w i j u + crossCost C φ w i j v) := by
  let g := min (clipped C φ w u i) (6*cubeMass C w-clipped C φ w u i)
  let T := crossCost C φ w u v i + crossCost C φ w u v j +
        crossCost C φ w i j u + crossCost C φ w i j v
  have cp (x y z : V) := (cross_range C hw hs x y z).1
  have pp (x y : V) (h : C.graph.Adj x y) : 0 ≤ pairCost C φ w d₁ d₂ x y :=
    le_trans (show 0 ≤ rowDist C φ w x y from sum_nonneg fun _ _ => abs_nonneg _)
      (pair_control C hd hw hs h).2.1
  have pc (x y : V) (h : C.graph.Adj x y) : 0 ≤ pairCharge C φ w d₁ d₂ x y := by
    have hn := C.order_nonneg
    have h1 := pp x y h
    have he (z : V) : 0 ≤ shortfall C w z := le_max_left _ _
    have hx := he x
    have hy := he y
    have hj : 0 ≤ levelError C w := sum_nonneg fun _ _ => abs_nonneg _
    unfold pairCharge
    positivity
  have nt : 0 ≤ T := add_nonneg (add_nonneg (add_nonneg (cp u v i) (cp u v j))
    (cp i j u)) (cp i j v)
  have hn := C.order_nonneg
  have hu := pc u v huv
  have hi := pc i j hij
  change rowExcess C φ w u i ≤ _ + 12*C.order*T
  by_cases ht : 6*cubeMass C w ≤ T
  · linarith only [hu,hi,(excess_range C hw hs u i).2,mul_nonneg hn nt,
      mul_le_mul_of_nonneg_left ht hn]
  have hh (x y z : V) (h : crossCost C φ w x y z ≤ T) :
      (C.graph.Adj x z ∨ C.graph.Adj y z) ∧ thirdError C φ w x y z ≤ g+T := by
    have hg : 0 ≤ g := le_min (clip_range C hw hs u i).1
      (sub_nonneg.mpr (clip_range C hw hs u i).2)
    unfold crossCost at h
    split at h
    · exact ⟨by assumption,by linarith⟩
    have he : 0 ≤ thirdError C φ w x y z := abs_nonneg _
    linarith
  have ha := cp u v i
  have hb := cp u v j
  have hc := cp i j u
  have hd' := cp i j v
  obtain ⟨p,a⟩ := hh u v i (by unfold T; linarith)
  obtain ⟨q,b⟩ := hh u v j (by unfold T; linarith)
  obtain ⟨r,c⟩ := hh i j u (by unfold T; linarith)
  obtain ⟨s,d⟩ := hh i j v (by unfold T; linarith)
  have hg : 0 ≤ g := le_min (clip_range C hw hs u i).1
    (sub_nonneg.mpr (clip_range C hw hs u i).2)
  have h := rectangle_bound C hd hφ hw hs huv hij (add_nonneg hg nt)
    (le_add_of_nonneg_right nt) p q r s a b c d
  refine max_le (by positivity) ?_
  change rowDist C φ w u i - 12*C.order*g ≤ _
  unfold pairCharge
  linarith only [h,pp u v huv]

/- Two independent oriented samples. No independence between the two
   endpoints of an individual sample is used. -/
private def av (w : Sym2 V → ℝ) (F : V → V → ℝ) :=
  (∑ u, ∑ v ∈ C.nbrs u, sampleMass C w s(u,v)*F u v)/2

omit [DecidableEq V] in
private lemma av_le {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) {F G : V → V → ℝ}
    (h : ∀ u v, C.graph.Adj u v → F u v ≤ G u v) : av C w F ≤ av C w G := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (h u v (C.mem_nbrs.mp hv)) ?_) (by norm_num)
  exact mul_nonneg (hw _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

omit [DecidableEq V] in
private lemma av_add (w : Sym2 V → ℝ) (F G : V → V → ℝ) :
    av C w (fun u v => F u v + G u v) = av C w F + av C w G := by
  simp only [av,mul_add,sum_add_distrib,add_div]

omit [DecidableEq V] in
private lemma av_mul (w : Sym2 V → ℝ) (k : ℝ) (F : V → V → ℝ) :
    av C w (fun u v => k * F u v) = k * av C w F := by
  unfold av
  rw [← mul_div_assoc]
  simp only [mul_sum]
  refine congrArg (· / 2) (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_)
  ring

omit [DecidableEq V] in
private lemma av_left (w : Sym2 V → ℝ) (f : V → ℝ) :
    av C w (fun u _ => f u) = ∑ u, fairMass C w u*f u := by
  simp only [av,← sum_mul, fairMass,starLoad,div_mul_eq_mul_div,← sum_div]

omit [DecidableEq V] in
private lemma av_right (w : Sym2 V → ℝ) (f : V → ℝ) :
    av C w (fun _ v => f v) = ∑ u, fairMass C w u*f u := by
  rw [← av_left]
  unfold av
  rw [← reverse_rows C (fun u v => sampleMass C w s(u,v)*f u)]
  refine congrArg (· / 2) (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_)
  rw [show s(u,v)=s(v,u) from Sym2.eq_swap]

omit [DecidableEq V] in
private lemma av_const (w : Sym2 V → ℝ) (k : ℝ) :
    av C w (fun _ _ => k) = cubeMass C w*k := by
  rw [av_left C w (fun _ => k),← sum_mul,fair_total]

omit [DecidableEq V] in
private lemma av_swap (w : Sym2 V → ℝ) (F : V → V → V → V → ℝ) :
    av C w (fun u v => av C w (fun i j => F u v i j)) =
    av C w (fun i j => av C w (fun u v => F u v i j)) := by
  have expand (g : V → V → ℝ) : av C w g =
      ∑ u, ∑ v, (if C.graph.Adj u v then sampleMass C w s(u,v)/2 else 0)*g u v := by
    simp only [av,Complex.nbrs,sum_filter,sum_div]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases h : C.graph.Adj u v <;> simp [h,div_mul_eq_mul_div]
  simp only [expand,mul_sum]
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

omit [DecidableEq V] in
private lemma fair_window (w : Sym2 V → ℝ) (f : V → ℝ) {M : ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ M) :
    |C.order*(∑ i, fairMass C w i*f i) - cubeMass C w*(∑ i, f i)| ≤
      M * (C.order * variation C w + levelError C w/2) := by
  let a (u : V) := C.order*fairMass C w u - cubeMass C w
  have ha : ∑ u, a u = 0 := by
    unfold a
    rw [sum_sub_distrib,← mul_sum,fair_total,sum_const,card_univ,nsmul_eq_mul]
    exact sub_self _
  have eqn : C.order*(∑ i, fairMass C w i*f i) - cubeMass C w*(∑ i, f i) =
      ∑ i, a i * (f i - M/2) := by
    simp only [mul_sub,sum_sub_distrib]
    rw [← sum_mul,ha,zero_mul,sub_zero,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold a
    ring
  rw [eqn]
  have h (i : V) : |a i * (f i - M/2)| ≤
      (C.order*|fairMass C w i-level C w i| + |C.order*level C w i-cubeMass C w|)*(M/2) := by
    have h1 : |a i| ≤ C.order*|fairMass C w i-level C w i| +
        |C.order*level C w i-cubeMass C w| := by
      unfold a
      rw [show C.order*|fairMass C w i-level C w i| =
        |C.order*fairMass C w i-C.order*level C w i| by
          rw [← mul_sub,abs_mul,abs_of_nonneg C.order_nonneg]]
      exact abs_sub_le _ _ _
    have h2 : |f i-M/2| ≤ M/2 := abs_le.mpr ⟨by linarith [(hf i).1],by linarith [(hf i).2]⟩
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [← sum_mul,sum_add_distrib,← mul_sum]
  unfold variation levelError level
  exact le_of_eq (by ring)

private lemma cross_average {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) :
    av C w (fun u v => av C w (fun i j =>
      12*C.order*(crossCost C φ w u v i + crossCost C φ w u v j))) ≤
    24*cubeMass C w*activeLoss C φ w d₁ d₂ +
      288*(cubeMass C w)^2*(C.order*variation C w+levelError C w/2) := by
  let Y := cubeMass C w
  let Z := C.order*variation C w+levelError C w/2
  let T := crossCost C φ w
  have hy : 0 ≤ Y := sum_nonneg fun k _ => clip_level C hw k
  have h (u v : V) (h : C.graph.Adj u v) :
      av C w (fun i j => 12*C.order*(T u v i + T u v j)) ≤
      24*Y*pairCost C φ w d₁ d₂ u v + 288*Y*Z := by
    have h1 := (abs_le.mp (fair_window C w (T u v) (M := 12*Y)
      (cross_range C hw hs u v))).2
    have h2 := mul_le_mul_of_nonneg_left (cross_sum C hd hw hs h) hy
    rw [av_mul,av_add,av_left C w (T u v),av_right C w (T u v)]
    unfold T at h1 ⊢
    unfold Y at h1 h2 ⊢
    unfold Z
    linarith only [h1,h2]
  have ht := av_le C hw h
  rw [av_add,av_mul,av_const] at ht
  change _ ≤ 24*Y*activeLoss C φ w d₁ d₂ + Y*(288*Y*Z) at ht
  unfold Y Z T at ht
  linarith only [ht]

private lemma charge_average (φ : Sym2 V → ℝ) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (d₁ d₂ : ℝ) :
    av C w (pairCharge C φ w d₁ d₂) ≤ 2*activeLoss C φ w d₁ d₂ +
      8*cubeMass C w*(C.order*variation C w + levelError C w/2) +
      6*cubeMass C w*levelError C w := by
  have hy : 0 ≤ cubeMass C w := sum_nonneg fun k _ => clip_level C hw k
  have he (u : V) : 0 ≤ shortfall C w u ∧ shortfall C w u ≤ cubeMass C w :=
    ⟨le_max_left _ _,max_le hy (sub_le_self _ (mul_nonneg C.order_nonneg (clip_level C hw u)))⟩
  have h := (abs_le.mp (fair_window C w _ he)).2
  unfold pairCharge
  rw [av_add,av_add,av_const,av_mul,av_mul,av_add,av_left C w (shortfall C w),
    av_right C w (shortfall C w)]
  change 2*activeLoss C φ w d₁ d₂ + _ + _ ≤ _
  linarith only [h,congrArg (fun t => cubeMass C w*t) (short_sum C w)]

/-- The product-law estimate retains all dependence within each active pair. -/
public theorem rectangle_average {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) :
    (∑ u, fairMass C w u * ∑ i, fairMass C w i * rowExcess C φ w u i) ≤
      52*cubeMass C w*activeLoss C φ w d₁ d₂ +
      592*(cubeMass C w)^2*(C.order*variation C w+levelError C w/2) +
      12*(cubeMass C w)^2*levelError C w := by
  let B := pairCharge C φ w d₁ d₂
  let T := crossCost C φ w
  let F (u v i j : V) := 12*C.order*(T u v i + T u v j)
  let R := rowExcess C φ w
  have h (u v : V) (a : C.graph.Adj u v) (i j : V) (b : C.graph.Adj i j) :
      R u i ≤ B u v + B i j + F u v i j + F i j u v := by
    unfold B F R T
    linarith only [rectangle_cost C hd hφ hw hs a b]
  have ha := av_le C hw fun u v a => av_le C hw (h u v a)
  have mid (u v : V) :
      av C w (fun i j => B u v + B i j + F u v i j + F i j u v) =
      cubeMass C w*B u v + av C w B + av C w (F u v) +
        av C w (fun i j => F i j u v) := by rw [av_add,av_add,av_add,av_const]
  have rev := av_swap C w F
  simp_rw [mid,av_left C w (R _)] at ha
  rw [av_left,av_add,av_add,av_add,av_const,av_mul,← rev] at ha
  have hb := mul_le_mul_of_nonneg_left (charge_average C φ hw d₁ d₂)
    (show 0 ≤ cubeMass C w from sum_nonneg fun k _ => clip_level C hw k)
  unfold R B F T at ha
  linarith only [ha,hb,cross_average C hd hw hs]

omit [DecidableEq V] in
private lemma unweight_pairs {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (F : V → V → ℝ) {M : ℝ} (hF : ∀ u i, 0 ≤ F u i ∧ F u i ≤ M) :
    (cubeMass C w)^2*(∑ u, ∑ i, F u i) ≤
      C.order^2*(∑ u, fairMass C w u * ∑ i, fairMass C w i * F u i) +
      2*C.order*cubeMass C w*M*(C.order*variation C w + levelError C w/2) := by
  let G (u : V) := ∑ i, F u i
  let Z := C.order*variation C w + levelError C w/2
  have hn := C.order_nonneg
  have hy : 0 ≤ cubeMass C w := sum_nonneg fun k _ => clip_level C hw k
  have hf (u : V) : 0 ≤ fairMass C w u :=
    div_nonneg (sum_nonneg fun v _ => mul_nonneg (hw _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)
  have hg (u : V) : 0 ≤ G u ∧ G u ≤ C.order*M := by
    refine ⟨sum_nonneg fun i _ => (hF u i).1,?_⟩
    have h := sum_le_sum (s := univ) fun i _ => (hF u i).2
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    exact h
  have h := (abs_le.mp (fair_window C w G hg)).1
  have t (u : V) : cubeMass C w*(fairMass C w u*G u) ≤
      C.order*(fairMass C w u * ∑ i, fairMass C w i * F u i) + M*Z*fairMass C w u := by
    unfold G Z
    linarith only [mul_le_mul_of_nonneg_left
      (abs_le.mp (fair_window C w (F u) (hF u))).1 (hf u)]
  have s := sum_le_sum (s := univ) fun u _ => t u
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,fair_total] at s
  unfold G at h s
  unfold Z at s
  linarith only [mul_le_mul_of_nonneg_left h hy,mul_le_mul_of_nonneg_left s hn]

/-- Uniform-vertex form of the two-pair bound, without exceptional sets. -/
public theorem uniform_rectangles {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) :
    (cubeMass C w)^2*(∑ u, ∑ i, rowExcess C φ w u i) ≤
      C.order^2*(52*cubeMass C w*activeLoss C φ w d₁ d₂ +
        (cubeMass C w)^2*(604*C.order*variation C w + 314*levelError C w)) := by
  have hu := unweight_pairs C hw _
    (excess_range C hw hs)
  linarith only [hu,mul_le_mul_of_nonneg_left (rectangle_average C hd hφ hw hs)
    (sq_nonneg C.order)]

/-- Quantitative form of MEDIO (5), in the units of the clipped entries. -/
public theorem uniform_row_excess {d₁ d₂ θ τ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    (ht : 0 ≤ θ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hy : 0 < cubeMass C w)
    (hv : variation C w ≤ θ*cubeMass C w)
    (hj : τ*levelError C w ≤ 64*θ*C.order*cubeMass C w)
    (ha : τ*activeLoss C φ w d₁ d₂ ≤ 794*θ*C.order*(cubeMass C w)^2) :
    τ*(∑ u, ∑ i, rowExcess C φ w u i) ≤ 61988*θ*C.order^3*cubeMass C w := by
  have hn := C.order_nonneg
  have h := uniform_rectangles C hd hφ hw hs
  have hV : τ*variation C w ≤ θ*cubeMass C w :=
    (mul_le_mul_of_nonneg_left hv hτ).trans (mul_le_of_le_one_left (by positivity) hτ1)
  apply le_of_mul_le_mul_left _ (pow_pos hy 2)
  linarith only [mul_le_mul_of_nonneg_left h hτ,
    mul_le_mul_of_nonneg_left hV (show 0 ≤ C.order^3*(cubeMass C w)^2 by positivity),
    mul_le_mul_of_nonneg_left hj (show 0 ≤ C.order^2*(cubeMass C w)^2 by positivity),
    mul_le_mul_of_nonneg_left ha (show 0 ≤ C.order^2*cubeMass C w by positivity)]

/- SATURACION §3. All price totals below are normalized by n², and each
   edge is counted once. The input estimates are explicit finite inequalities. -/
namespace TripartiteCost

/-- In the exceptional star, m is the least shifted price, l the low mass
    and C the cross-class link mass. The correction applies when m < -1. -/
public theorem star_bound {m l W C ε : ℝ} (hm : m ≤ 1/2)
    (hW : 2-l/2+m*(l-1)+2*max 0 (-1-m)*max 0 (l-1) ≤ W+ε)
    (hC : C ≤ 3-max 0 (l-1)+ε) :
    3/2*(C-2) ≤ W+5/2*ε ∧
    (1 ≤ l → 3/2*(2-l)+|1+m| *(l-1) ≤ W+ε) := by
  rcases le_total 1 l with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)] at hW hC
    have g : 3/2*(2-l)+|1+m| *(l-1) ≤ W+ε := by
      rcases le_total (-1) m with a|a
      · rw [max_eq_left (by linarith : -1-m ≤ 0)] at hW
        rw [abs_of_nonneg (by linarith : 0 ≤ 1+m)]
        linarith only [hW]
      rw [max_eq_right (by linarith : 0 ≤ -1-m)] at hW
      rw [abs_of_nonpos (by linarith : 1+m ≤ 0)]
      linarith only [hW]
    exact ⟨by linarith [mul_nonneg (abs_nonneg (1+m)) (sub_nonneg.mpr h)],fun _ => g⟩
  rw [max_eq_left (sub_nonpos.mpr h)] at hW hC
  have hmin : 3/2 ≤ W+ε := by
    linarith only [hW,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) (sub_nonpos.mpr h)]
  refine ⟨by linarith,?_⟩
  intro hh
  rw [le_antisymm h hh]
  linarith only [hmin]

public theorem star_rigidity {m l W ε : ℝ} (hl : 1 ≤ l) (hu : l ≤ 2+ε)
    (hg : 3/2*(2-l)+|1+m| *(l-1) ≤ W+ε) (he : W+5/2*ε ≤ 3/4) (hp : 0 ≤ ε) :
    3/2 ≤ l ∧ |1+m| ≤ 2*(W+5/2*ε) := by
  have h : 3/2 ≤ l := by linarith [mul_nonneg (abs_nonneg (1+m)) (sub_nonneg.mpr hl)]
  exact ⟨h,by linarith [mul_nonneg (abs_nonneg (1+m)) (sub_nonneg.mpr h)]⟩

/-- The final balance, conditional on the core, star and extension counts.
    The single error ε can dominate the separate errors in these estimates. -/
public theorem balance {x σ b A H h S D W Z L Δ K c κ η ε : ℝ}
    (hx : 0 ≤ x) (hσ : 0 ≤ σ) (hb : 0 ≤ b) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hs : 0 ≤ S) (hd : 0 ≤ D) (he : 0 ≤ ε)
    (hη : 0 < η) (hu : η ≤ 1/8) (hk : 0 < κ)
    (hkη : κ ≤ η) (hkA : κ*K ≤ 1/36) (hkc : κ ≤ 2*η*c)
    (hcore : -x+3*b+A/36+H+S+W/3 ≤ Δ+ε)
    (hstar : 3/2*Z ≤ W+ε) (hstable : c*D ≤ W+ε)
    (hext : σ+4*x ≤ 6*h+6*b+Z+ε)
    (hheavy : 3*h ≤ H+ε)
    (hfit : L ≤ K*A+H+S+D/3+ε)
    (herr : 5*ε ≤ κ*(x+L+σ)) :
    (1/2-2*η)*σ ≤ Δ := by
  have hlam : 0 ≤ 1/2-η := by linarith
  have hmix : (1/2-η)*Z + κ*D/3 ≤ W/3+ε/3 := by
    linarith only [mul_le_mul_of_nonneg_left hstar hlam,
      mul_le_mul_of_nonneg_left hstable hη.le,mul_le_mul_of_nonneg_right hkc hd]
  have hcost : (1/2-η)*σ + κ*(x+L) ≤ Δ+5*ε := by
    linarith only [hcore,hmix,mul_le_mul_of_nonneg_left hext hlam,
      mul_le_mul_of_nonneg_left hheavy hlam,mul_le_mul_of_nonneg_left hfit hk.le,
      mul_le_mul_of_nonneg_right hkA ha,
      mul_le_mul_of_nonneg_right (show κ ≤ 1-4*η by linarith) hx,
      mul_le_mul_of_nonneg_right (show κ ≤ 2*η by linarith) hh,
      mul_le_mul_of_nonneg_right (show κ ≤ 1 by linarith) hs,
      mul_nonneg hη.le hb,
      mul_le_mul_of_nonneg_right (show κ ≤ 1 by linarith) he,
      mul_nonneg hη.le he,he]
  linarith only [hcost,herr,mul_le_mul_of_nonneg_right hkη hσ]

/-- The denominator retains its finite error instead of being set to 2/3. -/
public theorem ratio_bound {P Δ σ η : ℝ} (hσ : 0 ≤ σ) (hη : 0 ≤ η) (hu : η ≤ 1/8)
    (hden : 2*P+Δ ≤ 2/3+η) (hΔ : (1/2-2*η)*σ ≤ Δ) :
    (3/4-5*η)*σ*(2*P+Δ) ≤ Δ := by
  have ht : 0 ≤ 3/4-5*η := by linarith
  linarith only [mul_le_mul_of_nonneg_left hden (mul_nonneg ht hσ),
    hΔ,mul_nonneg hη hσ,mul_nonneg (sq_nonneg η) hσ]

end TripartiteCost

@[expose] public def badRows (φ w : Sym2 V → ℝ) (η α : ℝ) (u : V) :=
  univ.filter fun i =>
    min (clipped C φ w u i) (6*cubeMass C w - clipped C φ w u i) ≤ 6*cubeMass C w*η ∧
    6*C.order*cubeMass C w*α ≤ rowDist C φ w u i

omit [DecidableEq V] in
private lemma count_rows (φ w : Sym2 V → ℝ) (η α : ℝ) :
    6*C.order*cubeMass C w*(α-12*η)*(∑ u, ((badRows C φ w η α u).card : ℝ)) ≤
      ∑ u, ∑ i, rowExcess C φ w u i := by
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans (b := ∑ i ∈ badRows C φ w η α u, rowExcess C φ w u i) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left _ _))
  refine sum_le_sum fun i hi => le_trans ?_ (le_max_right _ _)
  obtain ⟨hg,hD⟩ := (mem_filter.mp hi).2
  linarith only [hD,mul_le_mul_of_nonneg_left hg C.order_nonneg]

/-- Finite form of MEDIO (5) derived directly from the dual price hypothesis.
    The count includes all ordered pairs, even nonedges and diagonal pairs. -/
public theorem near_slope_rectangles {d₁ d₂ σ θ τ : ℝ} (hd : C.Dense d₁ d₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hs : 0 < σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (hp0 : 0 < redMass C φ)
    (ht : 0 < θ) (hτ : 8*θ ≤ τ) (hτ1 : τ ≤ 1) (hsmall : 945*σ ≤ θ^10*τ)
    (hprice : (2+13*τ)*edgeTotal C φ ≤ σ*(2*redMass C φ+edgeTotal C φ)) :
    ∃ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) ∧
      (∀ b : Sym2 V → ℝ, (∀ e, 0 ≤ b e) → originalPotential C φ b ≤ originalPotential C φ w) ∧
      (∀ u v, C.graph.Adj u v →
        0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0) ∧
      0 < cubeMass C w ∧
      τ*activeLoss C φ w d₁ d₂ ≤ 794*θ*C.order*(cubeMass C w)^2 ∧
      ∀ η α : ℝ, 6*τ*(α-12*η)*(∑ u, ((badRows C φ w η α u).card : ℝ)) ≤
        61988*θ*C.order^2 := by
  obtain ⟨w,hw,_,opt,hk,hy,hv,hj,ha,_⟩ :=
    near_slope_clipping C hd hd₁ hd₂ hs hr hφ hp0 ht hτ hτ1 hsmall hprice
  refine ⟨w,hw,opt,hk,hy,ha,?_⟩
  intro η α
  have hn := pos_of_mul_pos_left (hp0.trans_le
    (show redMass C φ ≤ C.order*((1+d₂)*cubeMass C w + 2 * variation C w) from by
      have h := price_mass_bound C hd hφ hw hk
      change 2*redMass C φ ≤ _ at h
      linarith only [hp0,h])) (by
        have h : 0 ≤ variation C w := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
        positivity)
  have htau : 0 ≤ τ := by linarith
  have hu := uniform_row_excess C hd hφ hw (fun i j h => (hk i j h).1) ht.le htau hτ1 hy hv hj ha
  apply le_of_mul_le_mul_left _ (mul_pos hn hy)
  linarith only [hu,mul_le_mul_of_nonneg_left (count_rows C φ w η α) htau]

end DLP.LiuBridge

#print axioms DLP.LiuBridge.clip_level
#print axioms DLP.LiuBridge.clip_range
#print axioms DLP.LiuBridge.short_sum
#print axioms DLP.LiuBridge.miss_bounds
#print axioms DLP.LiuBridge.clip_triangle
#print axioms DLP.LiuBridge.pair_clipping
#print axioms DLP.LiuBridge.fold_distance
#print axioms DLP.LiuBridge.row_control
#print axioms DLP.LiuBridge.reverse_rows
#print axioms DLP.LiuBridge.sum_clipped
#print axioms DLP.LiuBridge.price_recovery
#print axioms DLP.LiuBridge.centered_row
#print axioms DLP.LiuBridge.integrate_rows
#print axioms DLP.LiuBridge.integrate_active
#print axioms DLP.LiuBridge.clipping_budget
#print axioms DLP.LiuBridge.pair_control
#print axioms DLP.LiuBridge.losses_nonneg
#print axioms DLP.LiuBridge.near_slope_clipping
#print axioms DLP.LiuBridge.cross_arm
#print axioms DLP.LiuBridge.clip_comm
#print axioms DLP.LiuBridge.joint_of_link
#print axioms DLP.LiuBridge.joint_rev
#print axioms DLP.LiuBridge.small_diagonal
#print axioms DLP.LiuBridge.row_triangle
#print axioms DLP.LiuBridge.rectangle_bound
#print axioms DLP.LiuBridge.excess_range
#print axioms DLP.LiuBridge.cross_range
#print axioms DLP.LiuBridge.cross_sum
#print axioms DLP.LiuBridge.rectangle_cost
#print axioms DLP.LiuBridge.av_le
#print axioms DLP.LiuBridge.av_add
#print axioms DLP.LiuBridge.av_mul
#print axioms DLP.LiuBridge.av_left
#print axioms DLP.LiuBridge.av_right
#print axioms DLP.LiuBridge.av_const
#print axioms DLP.LiuBridge.av_swap
#print axioms DLP.LiuBridge.fair_window
#print axioms DLP.LiuBridge.cross_average
#print axioms DLP.LiuBridge.charge_average
#print axioms DLP.LiuBridge.rectangle_average
#print axioms DLP.LiuBridge.unweight_pairs
#print axioms DLP.LiuBridge.uniform_rectangles
#print axioms DLP.LiuBridge.uniform_row_excess
#print axioms DLP.LiuBridge.TripartiteCost.star_bound
#print axioms DLP.LiuBridge.TripartiteCost.star_rigidity
#print axioms DLP.LiuBridge.TripartiteCost.balance
#print axioms DLP.LiuBridge.TripartiteCost.ratio_bound
#print axioms DLP.LiuBridge.count_rows
#print axioms DLP.LiuBridge.near_slope_rectangles
-- FINAL-CLIPPING

