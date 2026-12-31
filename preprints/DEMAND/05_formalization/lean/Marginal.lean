module
public import Mathlib.Tactic
public import DLP.LocalCounts
import all WeightedCheck
import all Quartic
public import Projection

open Finset Classical Filter FractionalTripartite
noncomputable section
namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

/- Quantitative endpoint estimates for the active-edge law of MEDIO §1.
   All masses are unnormalized, so the zero case does not require a convention. -/

@[expose] public def excess (d₁ : ℝ) (u : V) : ℝ :=
  C.degree u - (1 - d₁) * C.order

@[expose] public def fairMass (w : Sym2 V → ℝ) (u : V) : ℝ :=
  starLoad C (sampleMass C w) u / 2

@[expose] public def variation (w : Sym2 V → ℝ) : ℝ :=
  (∑ u, |fairMass C w u - starLoad C w u ^ 3|) / 2

@[expose] public def remainder (w : Sym2 V → ℝ) : ℝ :=
  edgeTotal C (fun e => w e * edgeDefect C w e)

@[expose] public def cubeMass (w : Sym2 V → ℝ) : ℝ :=
  ∑ u, starLoad C w u ^ 3

omit [DecidableEq V] in
private lemma star_nn {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u : V) :
    0 ≤ starLoad C w u := sum_nonneg fun _ _ => hw _

omit [DecidableEq V] in
public theorem fair_total (w : Sym2 V → ℝ) :
    (∑ u, fairMass C w u) = cubeMass C w := by
  unfold fairMass
  rw [← sum_div]
  exact sample_total C w

omit [DecidableEq V] in
public theorem weighted_endpoint (w : Sym2 V → ℝ) (u : V) :
    ∑ v ∈ C.nbrs u, w s(u,v) * starLoad C w u ^ 2 = starLoad C w u ^ 3 := by
  rw [← sum_mul]
  change starLoad C w u * starLoad C w u ^ 2 = _
  ring

private lemma young_gap {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    2*t^3*|b^2-a^2| ≤ 3*t^4*(a^2+b^2) + (max a b)^2*(|a-b|/max a b)^4 := by
  let U := max a b
  let g := |a-b|/U
  have hu : 0 ≤ U := le_trans ha (le_max_left _ _)
  have h1 : U^2 ≤ a^2+b^2 := by
    unfold U
    rcases max_choice a b with h|h <;> rw [h] <;> nlinarith [sq_nonneg a,sq_nonneg b]
  have hg : U*g = |a-b| := by
    rcases hu.eq_or_lt with h|h
    · have h2 := le_max_left a b
      have h3 := le_max_right a b
      rw [← h,zero_mul,show a=b by unfold U at h; linarith,sub_self,abs_zero]
    exact mul_div_cancel₀ _ h.ne'
  have hd : |b^2-a^2| ≤ 2*U^2*g := by
    rw [abs_sub_comm, sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha hb),mul_comm (a+b)]
    calc
      |a-b| * (a+b) ≤ |a-b| * (2*U) := mul_le_mul_of_nonneg_left
        (by unfold U; linarith [le_max_left a b,le_max_right a b]) (abs_nonneg _)
      _ = 2*U^2*g := by rw [← hg]; ring
  have hy : 4*t^3*g ≤ 3*t^4+g^4 := by
    linarith only [show 0 ≤ (g-t)^2*((g+t)^2+2*t^2) by positivity]
  change _ ≤ _ + U^2*g^4
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*t^3 by positivity),
    mul_le_mul_of_nonneg_left hy (sq_nonneg U),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3*t^4 by positivity)]

omit [DecidableEq V] in
private lemma row_variation {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {t : ℝ} (ht : 0 ≤ t) (u : V) :
    4*t^3*|fairMass C w u - starLoad C w u ^ 3| ≤
    3*t^4*starLoad C (sampleMass C w) u +
      starLoad C (fun e => w e * edgeDefect C w e) u := by
  have row : fairMass C w u - starLoad C w u ^ 3 =
      ∑ v ∈ C.nbrs u, w s(u,v) * (starLoad C w v ^ 2 - starLoad C w u ^ 2) / 2 := by
    unfold fairMass
    rw [← weighted_endpoint C w u]
    unfold starLoad
    rw [sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro v _
    simp only [sampleMass,Sym2.lift_mk,starLoad]
    ring
  rw [row]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  simp only [starLoad, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [abs_div,abs_mul,abs_of_nonneg (hw _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul_of_nonneg_left
    (young_gap (star_nn C hw u) (star_nn C hw v) ht) (hw s(u,v))
  simp only [edgeDefect,sampleMass,Sym2.lift_mk,starLoad] at h ⊢
  linarith only [h]

omit [DecidableEq V] in
public theorem variation_young {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {t : ℝ} (ht : 0 ≤ t) :
    4*t^3*variation C w ≤ 3*t^4*cubeMass C w + remainder C w := by
  have h := sum_le_sum (s := univ) (fun u _ => row_variation C hw ht u)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  rw [show cubeMass C w = edgeTotal C (sampleMass C w) from (sample_total C w).symm]
  unfold variation remainder edgeTotal
  simp only [starLoad] at h ⊢
  linarith only [h]

omit [DecidableEq V] in
public theorem variation_bound {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hy : 0 < cubeMass C w) :
    variation C w ^ 4 ≤ cubeMass C w ^ 3 * remainder C w := by
  let t := variation C w / cubeMass C w
  have ht : 0 ≤ t := by unfold t variation; positivity
  have he : t * cubeMass C w = variation C w := div_mul_cancel₀ _ hy.ne'
  have h1 := variation_young C hw ht
  rw [← he] at h1 ⊢
  have h2 : t^4*cubeMass C w ≤ remainder C w := by linarith only [h1]
  linarith only [mul_le_mul_of_nonneg_left h2 (pow_nonneg hy.le 3)]

/-- Unnormalized mass of active pairs with a relative gap at least ε. -/
@[expose] public def tailMass (w : Sym2 V → ℝ) (ε : ℝ) : ℝ :=
  (∑ u, ∑ v ∈ C.nbrs u,
    if ε * max (starLoad C w u) (starLoad C w v) ≤ |starLoad C w u-starLoad C w v|
    then sampleMass C w s(u,v) else 0) / 2

private lemma tail_scalar {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (h : ε * max a b ≤ |a-b|) :
    ε^4*(a^2+b^2) ≤ 2*((max a b)^2*(|a-b|/max a b)^4) := by
  have hu : 0 ≤ max a b := ha.trans (le_max_left _ _)
  rcases hu.eq_or_lt with hz|hp
  · have a0 : a = 0 := by linarith [le_max_left a b]
    have b0 : b = 0 := by linarith [le_max_right a b]
    simp [a0,b0]
  have h1 := pow_le_pow_left₀ he ((le_div_iff₀ hp).mpr h) 4
  have h2 : a^2+b^2 ≤ 2*(max a b)^2 := by
    linarith [pow_le_pow_left₀ ha (le_max_left a b) 2,
      pow_le_pow_left₀ hb (le_max_right a b) 2]
  linarith only [mul_le_mul_of_nonneg_left h2 (pow_nonneg he 4),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg (max a b))]

omit [DecidableEq V] in
public theorem tail_bound {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ε : ℝ} (he : 0 ≤ ε) : ε^4 * tailMass C w ε ≤ 2 * remainder C w := by
  unfold tailMass remainder edgeTotal
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [mul_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  split
  · rename_i h
    have h1 := mul_le_mul_of_nonneg_left (tail_scalar (star_nn C hw u) (star_nn C hw v)
      he h) (hw s(u,v))
    simp only [sampleMass,edgeDefect,Sym2.lift_mk]
    linarith only [h1]
  · rw [mul_zero]
    simp only [edgeDefect,Sym2.lift_mk]
    exact mul_nonneg (by norm_num) (mul_nonneg (hw _) (by positivity))

omit [DecidableEq V] in
public theorem fair_test (w : Sym2 V → ℝ) (f : V → ℝ)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) :
    |(∑ u, fairMass C w u * f u) - ∑ u, starLoad C w u ^ 3 * f u| ≤
      variation C w := by
  let d (u : V) := fairMass C w u - starLoad C w u ^ 3
  have hz : ∑ u, d u = 0 := by
    simp only [d, sum_sub_distrib,fair_total,cubeMass,sub_self]
  have h : |∑ u, d u * (f u - 1/2)| ≤ (∑ u, |d u|) / 2 := by
    rw [sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
    rw [abs_mul,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;>
      linarith [(hf u).1,(hf u).2])) (abs_nonneg _)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul,hz,zero_mul,sub_zero] at h
  simpa only [d,sub_mul,sum_sub_distrib,variation] using h


end DLP.LiuBridge

namespace O6

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

/-- Keep a separate lower bound at each endpoint in the Liu counting step. -/
private lemma variable_penalty {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hc : G.Circulation x) {n : ℝ} (f : V → ℝ)
    (hQ : ∀ e, n/2 ≤ G.edgeLoad (fun _ => 1) e)
    (ht : ∀ e, 2*f (G.tail e) ≤ 3*G.edgeLoad (fun _ => 1) e)
    (hh : ∀ e, 2*f (G.head e) ≤ 3*G.edgeLoad (fun _ => 1) e) :
    let d := G.tailSum x
    (∑ v, d v^3 * (2*f v)) + n/864 * activeSum G x ≤
      ∑ v, d v^3 * G.vertexLoad (weight G x) v := by
  intro d
  have count : (∑ v, d v^3 * G.vertexLoad (weight G x) v) =
      ∑ e, localCost G x e * G.edgeLoad (fun _ => 1) e := by
    rw [G.finish_vertexLoad, G.finish_edgeLoad]
    apply sum_congr rfl
    intro t _
    rw [one_mul]
    exact cancel G hx t
  have base : (∑ v, d v^3 * (2*f v)) =
      ∑ e, x e * (f (G.tail e)*d (G.tail e)^2 + f (G.head e)*d (G.head e)^2) := by
    simp_rw [mul_add, sum_add_distrib]
    rw [← G.sum_tail x (fun v => f v*d v^2), ← G.sum_head x (fun v => f v*d v^2),
        ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [← hc v]
    change d v^3*(2*f v) = d v*(f v*d v^2)+d v*(f v*d v^2)
    ring
  rw [count,base]
  unfold activeSum
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h := arc_estimate (σ := 0) (a := d (G.tail e)) (b := d (G.head e))
    (D := f (G.tail e)) (F := f (G.head e)) (hQ e) (by simpa using ht e)
      (by simpa using hh e)
  unfold localCost
  unfold d at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h (hx e)]

/-- The two nonnegative remainders are the unused capacity on slack arcs and
    the weighted sum of face prices. This only needs complementary slackness. -/
private lemma slack_budget (bal : G.Circulation (fun _ => 1))
    {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hc : G.Circulation x)
    (p : E → ℝ) (hp : ∀ t, 0 ≤ ∑ i, p (G.edge t i))
    (hk : ∀ e, let s := G.tailSum x (G.tail e)^3 + G.tailSum x (G.head e)^3 + p e
               0 ≤ s ∧ x e * s = 0) :
    let y := fun v => G.tailSum x v ^ 3
    let L := G.edgeLoad (weight G x)
    let s := fun e => y (G.tail e) + y (G.head e) + p e
    (∑ v, y v * G.vertexLoad (weight G x) v) +
      (∑ e, (2 - L e) * s e) / 2 + (∑ e, p e * L e) / 2 =
      (∑ v, y v * (2 * G.tailSum (fun _ => 1) v)) + ∑ e, p e ∧
    (∀ e, 0 ≤ (2 - L e)*s e) ∧ 0 ≤ ∑ e, p e * L e := by
  intro y L s
  have pair (a : E → ℝ) (hb : G.Circulation a) :
      ∑ e, a e * s e = 2 * (∑ v, y v * G.tailSum a v) + ∑ e, p e * a e := by
    simp only [s, mul_add,sum_add_distrib]
    rw [← G.sum_tail a y,← G.sum_head a y]
    simp_rw [← show ∀ v, G.tailSum a v = G.headSum a v from hb, mul_comm (G.tailSum a _) _,mul_comm (a _) (p _)]
    ring
  have one := pair _ bal
  simp only [one_mul,mul_one] at one
  have bl : G.Circulation L := by
    intro v
    unfold L
    rw [G.tail_edgeLoad,G.head_edgeLoad]
  have wt := pair L bl
  simp only [L,G.tail_edgeLoad] at wt
  refine ⟨?_,?_,?_⟩
  · simp only [sub_mul,sum_sub_distrib,← mul_sum, L]
    simp_rw [show ∀ a b : ℝ, a*(2*b)=2*(a*b) from fun _ _ => by ring,← mul_sum]
    linarith only [one,wt]
  · intro e
    have h : 0 ≤ s e ∧ x e*s e = 0 := hk e
    rcases mul_eq_zero.mp h.2 with he|he
    · exact mul_nonneg (sub_nonneg.mpr (zero_load G hx hc e he)) h.1
    simp [he]
  · unfold L
    rw [G.finish_edgeLoad]
    exact sum_nonneg fun t _ => mul_nonneg (weight_nn G hx _) (hp t)

end O6

namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)


-- Private projection helpers replayed verbatim from Projection.lean.
private abbrev Sheet := Fin 3 × Arc C
private def up (w : Sym2 V → ℝ) (e : Sheet C) : ℝ := w s(e.2.val.1,e.2.val.2)
private def flipArc : Arc C ≃ Arc C where
  toFun a := ⟨(a.val.2,a.val.1),a.property.symm⟩
  invFun a := ⟨(a.val.2,a.val.1),a.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma up_bal (w : Sym2 V → ℝ) : (liftGraph C).Circulation (up C w) := by
  rintro ⟨i,u⟩
  let r : Sheet C ≃ Sheet C := (Equiv.subRight (1 : Fin 3)).prodCongr (flipArc C)
  unfold DirectedTriangles.tailSum DirectedTriangles.headSum
  apply Fintype.sum_equiv r
  intro a
  simp [r,liftGraph,up,flipArc,show s(a.2.val.2,a.2.val.1) = s(a.2.val.1,a.2.val.2)
    from Sym2.eq_swap]

private lemma up_star (w : Sym2 V → ℝ) (p : Fin 3 × V) :
    (liftGraph C).tailSum (up C w) p = starLoad C w p.2 := by
  rcases p with ⟨i,u⟩
  unfold DirectedTriangles.tailSum
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [liftGraph, up, Prod.mk.injEq, ite_and, sum_ite_eq', mem_univ, ite_true]
  rw [sum_arc C (fun v z => if v = u then w s(v,z) else 0), sum_comm]
  unfold starLoad Complex.nbrs
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single u]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

omit [DecidableEq V] in
private lemma up_sum (w : Sym2 V → ℝ) :
    ∑ e, up C w e = 6 * edgeTotal C w := by
  unfold up edgeTotal
  rw [Fintype.sum_prod_type]
  simp only [sum_arc C (fun u v => w s(u,v)),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [Complex.nbrs,sum_filter]
  norm_num
  ring

private def ends (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => f u + f v, by intro u v; exact add_comm _ _⟩

private lemma endpoint_test {x : Sheet C → ℝ} (hx : (liftGraph C).Circulation x)
    (f : V → ℝ) :
    ∑ e, x e * up C (ends f) e =
      2 * ∑ v, (liftGraph C).tailSum x v * f v.2 := by
  let G := liftGraph C
  let F : Fin 3 × V → ℝ := fun v => f v.2
  have h : (∑ v, G.headSum x v * F v) = ∑ v, G.tailSum x v * F v := by
    apply sum_congr rfl
    intro v _
    rw [← show G.tailSum x v = G.headSum x v from hx v]
  change _ = 2 * (∑ v, G.tailSum x v * F v)
  rw [two_mul]
  conv_rhs => rhs; rw [← h]
  rw [G.sum_tail,G.sum_head,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [← mul_add]
  rfl

omit [DecidableEq V] in
private lemma three (f : V → ℝ) :
    (∑ v : Fin 3 × V, f v.2) = 3 * ∑ u, f u := by
  rw [Fintype.sum_prod_type]
  simp

omit [DecidableEq V] in
private lemma six (φ w : Sym2 V → ℝ) :
    (∑ e, up C φ e * up C w e) = 6 * edgeTotal C (fun a => φ a * w a) :=
  up_sum C (fun a => φ a * w a)

private lemma links {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {u v : V} (huv : C.graph.Adj u v) :
    C.order/2 ≤ ((C.link u v).card : ℝ) ∧
    2*C.degree u + σ*C.order ≤ 3*((C.link u v).card : ℝ) := by
  have hi : C.degree u + C.degree v - C.order ≤ ((C.common u v).card : ℝ) :=
    card_inter_lower (C.nbrs u) (C.nbrs v)
  have he : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card :=
    by exact_mod_cast C.missing_card_add_link u v
  constructor <;> linarith only [hi,he, hd.degree u, hd.degree v, hd.missing u v huv,
    mul_le_mul_of_nonneg_right hr C.order_nonneg, Nat.cast_nonneg (α := ℝ) (C.missing u v).card,
    mul_nonneg hs C.order_nonneg]

private lemma occ_count (e : Sheet C) :
    ((C.link e.2.val.1 e.2.val.2).card : ℝ) ≤
      (liftGraph C).edgeLoad (fun _ => 1) e := by
  rw [DirectedTriangles.edgeLoad_occ]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,← Nat.card_eq_fintype_card]
  exact occ_lower C e

-- End of projection helpers.

@[expose] public def degreeLoss (w : Sym2 V → ℝ) (d₁ : ℝ) : ℝ :=
  ∑ u, starLoad C w u ^ 3 * excess C d₁ u

private lemma link_excess {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hr : 4*d₁ + 3*d₂ + σ ≤ 1) {u v : V} (huv : C.graph.Adj u v) :
    2*C.degree u + σ*C.order + excess C d₁ u ≤ 3*((C.link u v).card : ℝ) := by
  have hi : C.degree u + C.degree v - C.order ≤ ((C.common u v).card : ℝ) :=
    card_inter_lower (C.nbrs u) (C.nbrs v)
  have he : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card :=
    by exact_mod_cast C.missing_card_add_link u v
  unfold excess
  linarith only [hi,he,hd.degree v,hd.missing u v huv,
    mul_le_mul_of_nonneg_right hr C.order_nonneg]

/-- Keep the degree excess and the quartic term simultaneously.
    Works for every complementary weighting, without resampling an optimizer. -/
public theorem degree_budget {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v) * starSlack C φ w s(u,v) = 0) :
    degreeLoss C w d₁ + C.order*(σ*cubeMass C w + remainder C w/432) ≤
      2 * edgeTotal C φ := by
  let G := liftGraph C
  let x := up C w
  let D := G.tailSum (fun _ => 1)
  let f (v : Fin 3 × V) := D v + (σ*C.order + excess C d₁ v.2)/2
  have hx : ∀ e, 0 ≤ x e := fun _ => hw _
  have hc : G.Circulation x := up_bal C w
  have hQ (e : Sheet C) : C.order/2 ≤ G.edgeLoad (fun _ => 1) e :=
    (links C hd hs hr e.2.property).1.trans (occ_count C e)
  have ht (e : Sheet C) : 2*f (G.tail e) ≤ 3*G.edgeLoad (fun _ => 1) e := by
    unfold f D G
    rw [out_degree C]
    change 2*(C.degree e.2.val.1 + (σ*C.order+excess C d₁ e.2.val.1)/2) ≤ _
    linarith only [link_excess C hd hr e.2.property,occ_count C e]
  have hh (e : Sheet C) : 2*f (G.head e) ≤ 3*G.edgeLoad (fun _ => 1) e := by
    unfold f D G
    rw [out_degree C]
    change 2*(C.degree e.2.val.2 + (σ*C.order+excess C d₁ e.2.val.2)/2) ≤ _
    have h := link_excess C hd hr e.2.property.symm
    rw [C.link_comm] at h
    linarith only [h,occ_count C e]
  have hp (t : Cycle C) : 0 ≤ ∑ i, up C φ (G.edge t i) := by
    rw [Fin.sum_univ_three]
    change 0 ≤ φ s(t.val 0,t.val 1) + φ s(t.val 1,t.val 2) + φ s(t.val 2,t.val 0)
    rw [show s(t.val 2,t.val 0) = s(t.val 0,t.val 2) from Sym2.eq_swap]
    linarith [hφ _ _ _ t.property]
  have ks (e : Sheet C) :
      let s := G.tailSum x (G.tail e)^3 + G.tailSum x (G.head e)^3 + up C φ e
      0 ≤ s ∧ x e * s = 0 := by
    unfold G x
    simp only [up_star]
    exact hk _ _ e.2.property
  have low := O6.variable_penalty G hx hc f hQ ht hh
  obtain ⟨eqn,hn,hb⟩ := O6.slack_budget G (balance C) hx hc (up C φ) hp ks
  have high := sum_nonneg (s := univ) (fun e _ => hn e)
  have ac : O6.activeSum G x = 6 * remainder C w := by
    unfold O6.activeSum G x
    simp_rw [up_star]
    exact six C w (edgeDefect C w)
  have count :
      (∑ v, G.tailSum x v ^ 3 * (2*f v)) =
      (∑ v, G.tailSum x v ^ 3 * (2*D v)) +
      3*(σ*C.order*cubeMass C w + degreeLoss C w d₁) := by
    have ex := three (fun u => starLoad C w u ^ 3 * (σ*C.order + excess C d₁ u))
    have ex' : (∑ v : Fin 3 × V, starLoad C w v.2 ^ 3 * (σ*C.order + excess C d₁ v.2)) =
        3*(σ*C.order*cubeMass C w + degreeLoss C w d₁) := by
      rw [ex]
      simp only [mul_add,sum_add_distrib,← sum_mul,cubeMass,degreeLoss]
      ring
    rw [← ex',← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    unfold f x G
    rw [up_star]
    ring
  dsimp only at low eqn
  rw [count,ac] at low
  rw [up_sum C φ] at eqn
  unfold D at low
  linarith only [low,eqn,high,hb]


private lemma endpoint_sum (b : Sym2 V → ℝ) (f : V → ℝ) :
    edgeTotal C (fun e => b e * ends f e) = ∑ u, starLoad C b u * f u := by
  have h := endpoint_test C (up_bal C b) f
  rw [six] at h
  simp_rw [up_star] at h
  rw [three (fun u => starLoad C b u * f u)] at h
  linarith

omit [DecidableEq V] in
private lemma edge_mono {b c : Sym2 V → ℝ}
    (h : ∀ u v, C.graph.Adj u v → b s(u,v) ≤ c s(u,v)) :
    edgeTotal C b ≤ edgeTotal C c := by
  unfold edgeTotal
  exact div_le_div_of_nonneg_right (sum_le_sum fun u _ => sum_le_sum fun v hv =>
    h u v (C.mem_nbrs.mp hv)) (by norm_num)

omit [DecidableEq V] in
private lemma active_red {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {u v : V} (h : C.graph.Adj u v)
    (hk : w s(u,v) * starSlack C φ w s(u,v) = 0)
    (hp : 0 < w s(u,v)) : φ s(u,v) < 0 := by
  have ha : 0 < starLoad C w u :=
    hp.trans_le (single_le_sum (f := fun z => w s(u,z)) (fun _ _ => hw _) (C.mem_nbrs.mpr h))
  have hz := (mul_eq_zero.mp hk).resolve_left hp.ne'
  change starLoad C w u ^ 3 + starLoad C w v ^ 3 + φ s(u,v) = 0 at hz
  linarith only [hz,pow_pos ha 3,pow_nonneg (star_nn C hw v) 3]

private lemma red_weighted {φ w : Sym2 V → ℝ}
    (hk : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) :
    edgeTotal C (fun e => max (-φ e) 0) ≤ ∑ u, starLoad C w u ^ 3 * C.redDegree φ u := by
  let b (e : Sym2 V) : ℝ := if φ e < 0 then 1 else 0
  let y (u : V) := starLoad C w u ^ 3
  have row (u : V) : starLoad C b u = C.redDegree φ u := by
    simp [starLoad,b,Complex.redDegree,Complex.redNbrs]
  calc
    _ ≤ edgeTotal C (fun e => b e * ends y e) := by
      apply edge_mono
      intro u v h
      change max (-φ s(u,v)) 0 ≤ (if φ s(u,v) < 0 then 1 else 0) * (y u + y v)
      have hu : 0 ≤ y u + y v + φ s(u,v) := hk u v h
      split <;> apply max_le <;> linarith
    _ = _ := by
      rw [endpoint_sum]
      apply sum_congr rfl
      intro u _
      rw [row,mul_comm]

private lemma red_fair {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v → w s(u,v)*starSlack C φ w s(u,v) = 0) :
    2 * (∑ u, fairMass C w u * C.redDegree φ u) ≤ (1+d₂)*C.order*cubeMass C w := by
  let b := sampleMass C w
  let r := C.redDegree φ
  let R := (1+d₂)*C.order
  have h : edgeTotal C (fun e => b e * ends r e) ≤ edgeTotal C (fun e => R * b e) := by
    apply edge_mono
    intro u v huv
    change b s(u,v) * (r u + r v) ≤ R * b s(u,v)
    rcases (hw s(u,v)).eq_or_lt with hz|hp
    · simp [b,sampleMass,← hz]
    have hn : 0 ≤ b s(u,v) := mul_nonneg hp.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [mul_comm R]
    exact mul_le_mul_of_nonneg_left (C.redDegree_add_le φ hd hφ huv
      (active_red C hw huv (hk u v huv) hp)) hn
  have he : edgeTotal C (fun e => R * b e) = R * cubeMass C w := by
    rw [show cubeMass C w = edgeTotal C b from (sample_total C w).symm]
    unfold edgeTotal
    simp only [← mul_sum]
    ring
  rw [endpoint_sum, he] at h
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  change 2*(starLoad C b u / 2 * r u) = _
  ring

/-- The red-price bound (4), with the actual TV loss before taking fourth roots. -/
public theorem price_mass_bound {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v) * starSlack C φ w s(u,v) = 0) :
    2 * edgeTotal C (fun e => max (-φ e) 0) ≤
      C.order * ((1+d₂)*cubeMass C w + 2 * variation C w) := by
  have h1 := red_weighted C (φ := φ) (w := w) fun u v h => (hk u v h).1
  have h2 := red_fair C hd hφ hw fun u v h => (hk u v h).2
  let r := C.redDegree φ
  have h3 : (∑ u, starLoad C w u ^ 3 * r u) - (∑ u, fairMass C w u * r u) ≤
      C.order * variation C w := by
    have hz : ∑ u, (starLoad C w u ^ 3 - fairMass C w u) = 0 := by
      rw [sum_sub_distrib,fair_total]; exact sub_self _
    have h : (∑ u, (starLoad C w u ^ 3 - fairMass C w u) * (r u - C.order/2)) ≤
        ∑ u, |fairMass C w u - starLoad C w u ^ 3| * (C.order/2) := by
      apply sum_le_sum
      intro u _
      rw [abs_sub_comm]
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr (by unfold r; constructor <;>
        linarith [C.redDegree_nonneg φ u,C.redDegree_lt_order φ u])
    simp only [mul_sub, sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero] at h
    simp only [sub_mul,sum_sub_distrib] at h
    unfold variation
    linarith only [h]
  unfold r at h3
  linarith only [h1,h2,h3]

end DLP.LiuBridge

namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

private lemma budget_algebra {P Δ Y A W n σ K t : ℝ}
    (hn : 0 ≤ n) (ha : 0 ≤ A) (hs : 0 ≤ σ) (ht : 0 < t)
    (hk : 0 ≤ K) (hscale : 216*σ ≤ K*t^3)
    (hP : 2*P ≤ n*((K-3*t/2)*Y + 2*W))
    (hD : n*(σ*Y + A/432) ≤ 2*Δ)
    (hW : 4*t^3*W ≤ 3*t^4*Y + A) :
    σ*P ≤ K*Δ := by
  apply le_of_mul_le_mul_left _ (show 0 < t^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hP (show 0 ≤ σ*t^3 by positivity),
    mul_le_mul_of_nonneg_left hD (show 0 ≤ K*t^3 by positivity),
    mul_le_mul_of_nonneg_left hW (show 0 ≤ n*σ by positivity),
    mul_le_mul_of_nonneg_left hscale (show 0 ≤ n*A by positivity)]

/-- The free parameter t may be chosen by the scalar inequality alone. -/
public theorem slope_budget {d₁ d₂ σ t : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1) (ht : 0 < t)
    (hk : 0 < 1+d₂+3*t/2) (hscale : 216*σ ≤ (1+d₂+3*t/2)*t^3)
    (φ : Sym2 V → ℝ) (hφ : C.Covered φ) :
    σ * edgeTotal C (fun e => max (-φ e) 0) ≤ (1+d₂+3*t/2)*edgeTotal C φ := by
  obtain ⟨w,hw,_,_,ks,h⟩ := projected_quartic C hd hs hr φ hφ
  have ha : 0 ≤ remainder C w := by
    unfold remainder edgeTotal
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_) (by norm_num)
    apply mul_nonneg (hw _)
    simp only [edgeDefect,Sym2.lift_mk]
    positivity
  apply budget_algebra C.order_nonneg ha hs ht hk.le hscale _ _ (variation_young C hw ht.le)
  · rw [add_sub_cancel_right]
    exact price_mass_bound C hd hφ hw ks
  · unfold cubeMass remainder
    linarith only [h]

omit [DecidableEq V] in
private lemma edge_scale (b : Sym2 V → ℝ) : edgeTotal C b = C.edgeSum b / 2 := by
  simp only [edgeTotal,Complex.nbrs,sum_filter,Complex.edgeSum]

/-- Simultaneous realization of arbitrary real edge demands on the original faces. -/
public theorem robust_quartic {d₁ d₂ σ t : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1) (ht : 0 < t)
    (hk : 0 < 1+d₂+3*t/2) (hscale : 216*σ ≤ (1+d₂+3*t/2)*t^3)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ σ/(2*(1+d₂)+3*t+σ)) :
    ∃ w : Finset V → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ C.faces → w T = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ T ∈ C.faces with u ∈ T ∧ v ∈ T, w T = b s(u,v) := by
  let K := 1+d₂+3*t/2
  have hK : 0 < K := hk
  apply C.weights_of_negative_dual (σ/K) (div_nonneg hs hK.le) _ b
  · intro u v huv
    rw [show σ/K/(2+σ/K) = σ/(2*(1+d₂)+3*t+σ) by
      rw [show 2*(1+d₂)+3*t+σ = 2*K+σ by unfold K; ring]
      have h2 : 0 < 2*K+σ := by positivity
      have h3 : 0 < 2+σ/K := by positivity
      field_simp]
    exact hb u v huv
  · intro φ hφ
    have h := slope_budget C hd hs hr ht hk hscale φ hφ
    rw [edge_scale,edge_scale] at h
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hK).mpr
    unfold K
    linarith only [h]

/-- The cutoff precedes the vertex type and the host. A single ε allows
    both σ ≤ ε and d₂ ≤ δ+ε. In particular δ=0 permits d₂ tending to zero. -/
public theorem uniform_slope {δ c : ℝ} (hd : 0 ≤ δ) (hc : 0 ≤ c)
    (h : 2*c*(1+δ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {U : Type*} [Fintype U] [DecidableEq U]
      (H : Complex U) {d₁ d₂ σ : ℝ}, H.Dense d₁ d₂ → 0 ≤ d₂ → d₂ ≤ δ+ε →
      0 ≤ σ → σ ≤ ε → 4*d₁+3*d₂+σ ≤ 1 →
      ∀ b : Sym2 U → ℝ, (∀ u v, H.graph.Adj u v → |b s(u,v)-1| ≤ c*σ) →
      ∃ w : Finset U → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ H.faces → w T = 0) ∧
        ∀ u v, H.graph.Adj u v →
          ∑ T ∈ H.faces with u ∈ T ∧ v ∈ T, w T = b s(u,v) := by
  let t := (1-2*c*(1+δ))/6
  have ht : 0 < t := by unfold t; linarith
  refine ⟨min t (t^3/216),lt_min ht (by positivity),?_⟩
  intro U _ _ H d₁ d₂ σ dens hd₂ hu hs hσ hr b hb
  have htσ := hσ.trans (min_le_left _ _)
  have hk : 216*σ ≤ (1+d₂+3*t/2)*t^3 := by
    linarith only [hσ.trans (min_le_right _ _),
      mul_nonneg (show 0 ≤ d₂+3*t/2 by positivity) (pow_nonneg ht.le 3)]
  apply robust_quartic H dens hs hr ht (by positivity) hk b
  intro u v huv
  refine (hb u v huv).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  have hd' : d₂ ≤ δ+t := hu.trans (add_le_add_right (min_le_left _ _) _)
  have hc1 : c ≤ 1 := by nlinarith [mul_nonneg hc hd]
  have h1 : c * (2*(1+d₂)+3*t+σ) ≤ 1 := by
    have he : 6*t = 1-2*c*(1+δ) := by unfold t; ring
    linarith only [mul_le_mul_of_nonneg_left hd' hc,
      mul_le_mul_of_nonneg_left htσ hc,mul_le_mul_of_nonneg_right hc1 ht.le,he]
  linarith only [mul_le_mul_of_nonneg_right h1 hs]

end DLP.LiuBridge

#print axioms DLP.LiuBridge.weighted_endpoint
#print axioms DLP.LiuBridge.fair_total
#print axioms DLP.LiuBridge.variation_bound
#print axioms DLP.LiuBridge.tail_bound
#print axioms DLP.LiuBridge.fair_test
#print axioms DLP.LiuBridge.degree_budget
#print axioms DLP.LiuBridge.price_mass_bound
#print axioms DLP.LiuBridge.variation_young
#print axioms DLP.LiuBridge.slope_budget
#print axioms DLP.LiuBridge.robust_quartic
#print axioms O6.variable_penalty
#print axioms O6.slack_budget
#print axioms DLP.LiuBridge.uniform_slope
-- FINAL-MARGINAL

