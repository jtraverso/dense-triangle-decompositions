module
public import Mathlib.Tactic
public import DLP.LocalCounts
import all WeightedCheck
import all Quartic

open Finset Classical Filter FractionalTripartite
noncomputable section
namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)
open Published

/-- Sum over the original unordered edges, with multiplicity one. -/
@[expose] public def edgeTotal (w : Sym2 V → ℝ) : ℝ :=
  (∑ u, ∑ v ∈ C.nbrs u, w s(u,v)) / 2

@[expose] public def starLoad (w : Sym2 V → ℝ) (u : V) : ℝ :=
  ∑ v ∈ C.nbrs u, w s(u,v)

@[expose] public def originalPotential (φ w : Sym2 V → ℝ) : ℝ :=
  edgeTotal C (fun e => -φ e * w e) - (∑ u, (starLoad C w u)^4)/4

@[expose] public def starSlack (φ w : Sym2 V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (starLoad C w u)^3 + (starLoad C w v)^3 + φ s(u,v), by
    intro u v
    dsimp only
    rw [show s(u,v) = s(v,u) from Sym2.eq_swap, add_comm ((starLoad C w u)^3)]⟩

/-- The branch at two vanishing loads has value zero by total division. -/
@[expose] public def edgeDefect (w : Sym2 V → ℝ) : Sym2 V → ℝ :=
  let a := starLoad C w
  Sym2.lift ⟨fun u v =>
    (max (a u) (a v))^2 * (|a u-a v|/max (a u) (a v))^4, by
      intro u v
      dsimp only
      rw [max_comm, abs_sub_comm]⟩

private abbrev Sheet := Fin 3 × Arc C
private def up (w : Sym2 V → ℝ) (e : Sheet C) : ℝ := w s(e.2.val.1,e.2.val.2)
private def price (φ : Sym2 V → ℝ) := up C (fun e => -φ e/2)

private def flipArc : Arc C ≃ Arc C where
  toFun a := ⟨(a.val.2,a.val.1),a.property.symm⟩
  invFun a := ⟨(a.val.2,a.val.1),a.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def down (x : Sheet C → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => if h : C.graph.Adj u v then
    ((∑ i, x (i,⟨(u,v),h⟩)) + ∑ i, x (i,⟨(v,u),h.symm⟩))/6 else 0, by
      intro u v
      dsimp only
      by_cases h : C.graph.Adj u v
      · rw [dite_eq_left h, dite_eq_left h.symm, add_comm]
      · rw [dite_eq_right h, dite_eq_right (fun hv => h hv.symm)]⟩

omit [Fintype V] [DecidableEq V] in
private lemma down_val (x : Sheet C → ℝ) (a : Arc C) :
    down C x s(a.val.1,a.val.2) =
    ((∑ i, x (i,a)) + ∑ i, x (i,flipArc C a))/6 := by
  rcases a with ⟨⟨u,v⟩,h⟩
  simp [down,h,flipArc]

omit [Fintype V] [DecidableEq V] in
private lemma down_nn {x : Sheet C → ℝ} (hx : ∀ e, 0 ≤ x e) :
    ∀ e, 0 ≤ down C x e := by
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [down, Sym2.lift_mk]
    split
    · exact div_nonneg (add_nonneg (sum_nonneg fun _ _ => hx _)
        (sum_nonneg fun _ _ => hx _)) (by norm_num)
    · exact le_rfl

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

omit [DecidableEq V] in
private lemma pair_test (x : Sheet C → ℝ) (f : Sym2 V → ℝ) :
    ∑ e, x e * up C f e = ∑ e, up C (down C x) e * up C f e := by
  let F (a : Arc C) := (∑ i, x (i,a)) * f s(a.val.1,a.val.2)
  have hrev : ∑ a, F a = ∑ a, F (flipArc C a) :=
    Fintype.sum_equiv (flipArc C) _ _ (fun _ => rfl)
  have h1 : ∑ e, x e * up C f e = ∑ a, F a := by
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro a _
    unfold F
    rw [sum_mul]
    rfl
  have h2 : ∑ e, up C (down C x) e * up C f e =
      ∑ a, (F a + F (flipArc C a))/2 := by
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl
    intro a _
    simp only [up,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,down_val,F]
    rw [show s((flipArc C a).val.1,(flipArc C a).val.2) = s(a.val.1,a.val.2)
      from Sym2.eq_swap]
    norm_num
    ring
  rw [h1,h2,← Finset.sum_div, sum_add_distrib,← hrev]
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

private lemma mean_load {x : Sheet C → ℝ} (hx : (liftGraph C).Circulation x)
    (f : V → ℝ) :
    ∑ v, (liftGraph C).tailSum x v * f v.2 =
    ∑ v : Fin 3 × V, starLoad C (down C x) v.2 * f v.2 := by
  have h := pair_test C x (ends f)
  rw [endpoint_test C hx,endpoint_test C (up_bal C _)] at h
  simp_rw [up_star] at h
  linarith

private lemma fourth_rigid {I : Type*} [Fintype I] (d a : I → ℝ)
    (h4 : (∑ i, d i ^ 4) ≤ ∑ i, a i ^ 4)
    (hm : (∑ i, d i * (a i)^3) = ∑ i, a i * (a i)^3) : d = a := by
  let g (i : I) := d i ^ 4 + 3 * a i ^ 4 - 4 * (d i * a i ^ 3)
  have fact (i : I) : g i = (d i-a i)^2*((d i+a i)^2+2*a i^2) := by unfold g; ring
  have hpos (i : I) : 0 ≤ g i := by rw [fact]; positivity
  have ht : ∑ i, g i ≤ 0 := by
    simp only [g, sum_sub_distrib, sum_add_distrib, ← mul_sum,hm,
      show ∀ i, a i*a i^3 = a i^4 from fun _ => by ring]
    linarith only [h4]
  funext i
  have hz := (single_le_sum (f := g) (fun j _ => hpos j) (mem_univ i)).trans ht
  rw [fact] at hz
  by_contra h
  have hp : 0 < (d i-a i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hs : 0 < (d i+a i)^2 + 2*a i^2 := by
    nlinarith only [hp, sq_nonneg (d i+2*a i), sq_nonneg (d i+3*a i)]
  exact (not_lt_of_ge hz) (mul_pos hp hs)

private def optimal (φ : Sym2 V → ℝ) (x : Sheet C → ℝ) :=
  ∀ y, (∀ e, 0 ≤ y e) → (liftGraph C).Circulation y →
    (liftGraph C).potential (price C φ) y ≤ (liftGraph C).potential (price C φ) x

omit [DecidableEq V] in
private lemma linear_test (φ : Sym2 V → ℝ) (x : Sheet C → ℝ) :
    ∑ e, price C φ e * x e = ∑ e, price C φ e * up C (down C x) e := by
  simpa only [price, mul_comm] using pair_test C x (fun e => -φ e/2)

/-- Symmetrization need not fix the arc weights. It fixes the star loads. -/
private lemma rigid_load {φ : Sym2 V → ℝ} {x : Sheet C → ℝ}
    (hx : ∀ e, 0 ≤ x e) (hc : (liftGraph C).Circulation x) (hm : optimal C φ x) :
    (liftGraph C).tailSum x = fun v => starLoad C (down C x) v.2 := by
  have h := hm (up C (down C x)) (fun e => down_nn C hx _) (up_bal C _)
  unfold DirectedTriangles.potential at h
  rw [linear_test C φ x] at h
  simp_rw [up_star] at h
  apply fourth_rigid
  · linarith only [h]
  · exact mean_load C hc (fun u => starLoad C (down C x) u ^ 3)

private lemma symmetric_max {φ : Sym2 V → ℝ} {x : Sheet C → ℝ}
    (hx : ∀ e, 0 ≤ x e) (hc : (liftGraph C).Circulation x) (hm : optimal C φ x) :
    optimal C φ (up C (down C x)) := by
  intro y hy hb
  apply (hm y hy hb).trans
  unfold DirectedTriangles.potential
  rw [linear_test C φ x, rigid_load C hx hc hm]
  simp_rw [up_star]
  exact le_rfl

omit [DecidableEq V] in
private lemma three (f : V → ℝ) :
    (∑ v : Fin 3 × V, f v.2) = 3 * ∑ u, f u := by
  rw [Fintype.sum_prod_type]
  simp

omit [DecidableEq V] in
private lemma six (φ w : Sym2 V → ℝ) :
    (∑ e, up C φ e * up C w e) = 6 * edgeTotal C (fun a => φ a * w a) :=
  up_sum C (fun a => φ a * w a)

omit [DecidableEq V] in
private lemma price_sum (φ : Sym2 V → ℝ) :
    -(∑ e, price C φ e) = 3 * edgeTotal C φ := by
  change -(∑ e, -up C φ e / 2) = _
  rw [← sum_div, sum_neg_distrib,up_sum]
  ring

private lemma potential_count (φ w : Sym2 V → ℝ) :
    (liftGraph C).potential (price C φ) (up C w) = 3 * originalPotential C φ w := by
  unfold DirectedTriangles.potential originalPotential
  have lin : ∑ e, price C φ e * up C w e =
      (∑ e, up C (fun a => -φ a) e * up C w e)/2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro e _
    change -up C φ e / 2 * up C w e = -up C φ e * up C w e / 2
    ring
  rw [lin, six]
  simp_rw [up_star]
  rw [three (fun u => starLoad C w u ^ 4)]
  ring

private lemma active_count {φ : Sym2 V → ℝ} {x : Sheet C → ℝ}
    (hx : ∀ e, 0 ≤ x e) (hc : (liftGraph C).Circulation x) (hm : optimal C φ x) :
    O6.activeSum (liftGraph C) x =
      6 * edgeTotal C (fun e => down C x e * edgeDefect C (down C x) e) := by
  unfold O6.activeSum
  rw [rigid_load C hx hc hm]
  change (∑ e, x e * up C (edgeDefect C (down C x)) e) = _
  rw [pair_test C, six]

private lemma cubic_count {φ : Sym2 V → ℝ} {x : Sheet C → ℝ}
    (hx : ∀ e, 0 ≤ x e) (hc : (liftGraph C).Circulation x) (hm : optimal C φ x) :
    (∑ v, (liftGraph C).tailSum x v ^ 3) = 3 * ∑ u, starLoad C (down C x) u ^ 3 := by
  rw [rigid_load C hx hc hm]
  exact three (fun u => starLoad C (down C x) u ^ 3)

private lemma objective_max {φ w : Sym2 V → ℝ} (hm : optimal C φ (up C w)) :
    ∀ b : Sym2 V → ℝ, (∀ e, 0 ≤ b e) →
      originalPotential C φ b ≤ originalPotential C φ w := by
  intro b hb
  have h := hm (up C b) (fun e => hb _) (up_bal C b)
  rw [potential_count,potential_count] at h
  linarith

private lemma first_order {φ w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hm : optimal C φ (up C w))
    (f : Sym2 V → ℝ) (hf : ∀ e, w e = 0 → 0 ≤ f e) :
    0 ≤ ∑ e, up C f e * up C (starSlack C φ w) e := by
  let G := liftGraph C
  have hn : ∀ e, 0 ≤ up C w e := fun e => hw _
  have hr : ∀ e, up C w e = 0 → 0 ≤ up C f e := fun e => hf _
  have h := derivative_nonpos_of_eventually
      (G.potential_derivative (price C φ) (up C w) (up C f)) (by
    filter_upwards [eventually_nonneg_step hn hr] with s hs
    simp only [zero_mul,add_zero]
    apply hm _ hs
    intro v
    rw [G.tail_add_smul,G.head_add_smul]
    rw [show G.tailSum (up C w) v = G.headSum (up C w) v from up_bal C w v,
        show G.tailSum (up C f) v = G.headSum (up C f) v from up_bal C f v])
  unfold G at h
  simp_rw [up_star C w] at h
  have t := endpoint_test C (up_bal C f) (fun u => starLoad C w u ^ 3)
  have ht : (∑ e, up C f e * up C (starSlack C φ w) e) =
      (∑ e, up C f e * up C (ends (fun u => starLoad C w u ^ 3)) e) -
        2 * ∑ e, price C φ e * up C f e := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    change up C f e * (starLoad C w e.2.val.1 ^ 3 + starLoad C w e.2.val.2 ^ 3 +
      φ s(e.2.val.1,e.2.val.2)) =
      up C f e * (starLoad C w e.2.val.1 ^ 3 + starLoad C w e.2.val.2 ^ 3) -
      2 * (-φ s(e.2.val.1,e.2.val.2)/2 * up C f e)
    ring
  rw [ht,t]
  simp only [mul_comm ((starLoad C w _) ^ 3)] at h
  linarith only [h]

private lemma kkt {φ w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hm : optimal C φ (up C w))
    (u v : V) (huv : C.graph.Adj u v) :
    0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0 := by
  let s₀ := starSlack C φ w
  let f (e : Sym2 V) := if s₀ e < 0 then (1:ℝ) else -w e
  have hf (e) (he : w e = 0) : 0 ≤ f e := by unfold f; split <;> simp [he]
  have h := first_order C hw hm f hf
  have hn (e : Sym2 V) : f e * s₀ e ≤ 0 := by
    unfold f
    split
    · simp; linarith
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hw _)) (by linarith)
  let a : Sheet C := (0,⟨(u,v),huv⟩)
  have hh : 0 ≤ f s(u,v)*s₀ s(u,v) := by
    have ht := single_le_sum (s := univ) (f := fun e => -(up C f e * up C s₀ e))
      (fun e _ => neg_nonneg.mpr (hn _)) (mem_univ a)
    rw [sum_neg_distrib] at ht
    change -(f s(u,v)*s₀ s(u,v)) ≤ -(∑ e, up C f e * up C (starSlack C φ w) e) at ht
    linarith only [ht,h]
  change 0 ≤ s₀ s(u,v) ∧ w s(u,v)*s₀ s(u,v) = 0
  have hz := hn s(u,v)
  unfold f at hh hz
  split at hh
  · linarith
  · rename_i hnn
    simp only [hnn, ↓reduceIte] at hz
    exact ⟨le_of_not_gt hnn, by linarith⟩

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

private lemma lift_price {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (t : Cycle C) :
    (∑ i, price C φ ((liftGraph C).edge t i)) ≤ 0 := by
  rw [Fin.sum_univ_three]
  change -φ s(t.val 0,t.val 1)/2 + -φ s(t.val 1,t.val 2)/2 + -φ s(t.val 2,t.val 0)/2 ≤ 0
  rw [show s(t.val 2,t.val 0) = s(t.val 0,t.val 2) from Sym2.eq_swap]
  linarith [hφ _ _ _ t.property]

/-- The maximizer, complementary slackness and the quartic lower bound
    are all for the same nonnegative weighting of unordered edges. -/
public theorem projected_quartic {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    (φ : Sym2 V → ℝ) (hφ : C.Covered φ) :
    ∃ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) ∧
      (∀ u v, ¬ C.graph.Adj u v → w s(u,v) = 0) ∧
      (∀ b : Sym2 V → ℝ, (∀ e, 0 ≤ b e) →
        originalPotential C φ b ≤ originalPotential C φ w) ∧
      (∀ u v, C.graph.Adj u v →
        0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v) * starSlack C φ w s(u,v) = 0) ∧
      C.order/2 * (σ * (∑ u, starLoad C w u ^ 3) +
        edgeTotal C (fun e => w e * edgeDefect C w e) / 432) ≤ edgeTotal C φ := by
  let G := liftGraph C
  have hQ (e : Sheet C) : C.order/2 ≤ G.edgeLoad (fun _ => 1) e :=
    (links C hd hs hr e.2.property).1.trans (occ_count C e)
  have ht (e : Sheet C) : 2*G.tailSum (fun _ => 1) (G.tail e)+σ*C.order ≤
      3*G.edgeLoad (fun _ => 1) e := by
    rw [out_degree C]
    exact (links C hd hs hr e.2.property).2.trans
      (mul_le_mul_of_nonneg_left (occ_count C e) (by norm_num))
  have hh (e : Sheet C) : 2*G.tailSum (fun _ => 1) (G.head e)+σ*C.order ≤
      3*G.edgeLoad (fun _ => 1) e := by
    rw [out_degree C]
    have h := (links C hd hs hr e.2.property.symm).2
    rw [C.link_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (occ_count C e) (by norm_num))
  obtain ⟨x,hx,hc,hm,ineq⟩ := O6.quartic_dual G (balance C) hQ ht hh
    (price C φ) (lift_price C hφ)
  have hmax : optimal C φ x := hm
  have hu := symmetric_max C hx hc hmax
  refine ⟨down C x,down_nn C hx,?_,objective_max C hu,kkt C (down_nn C hx) hu,?_⟩
  · intro u v huv
    simp [down,huv]
  · unfold G at ineq
    rw [cubic_count C hx hc hmax,active_count C hx hc hmax,price_sum] at ineq
    linarith only [ineq]

end DLP.LiuBridge

#print axioms DLP.LiuBridge.rigid_load
#print axioms DLP.LiuBridge.symmetric_max
#print axioms DLP.LiuBridge.potential_count
#print axioms DLP.LiuBridge.active_count
#print axioms DLP.LiuBridge.cubic_count
#print axioms DLP.LiuBridge.kkt
#print axioms DLP.LiuBridge.projected_quartic
namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

/-- Total mass used to sample an unordered active edge. -/
@[expose] public def sampleMass (w : Sym2 V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => w s(u,v) * (starLoad C w u ^ 2 + starLoad C w v ^ 2), by
    intro u v
    dsimp only
    rw [show s(u,v) = s(v,u) from Sym2.eq_swap, add_comm ((starLoad C w u)^2)]⟩

public theorem sample_total (w : Sym2 V → ℝ) :
    edgeTotal C (sampleMass C w) = ∑ v, starLoad C w v ^ 3 := by
  have h := endpoint_test C (up_bal C w) (fun u => starLoad C w u ^ 2)
  rw [six] at h
  simp_rw [up_star] at h
  rw [three (fun u => starLoad C w u * starLoad C w u ^ 2)] at h
  have hfun : (fun e => w e * ends (fun u => starLoad C w u ^ 2) e) = sampleMass C w := by
    funext e
    induction e using Sym2.inductionOn with
    | _ u v => rfl
  rw [hfun] at h
  simp_rw [show ∀ v, starLoad C w v * starLoad C w v ^ 2 = starLoad C w v ^ 3
    from fun _ => by ring] at h
  linarith

public theorem normalized_bound (φ w : Sym2 V → ℝ) (σ : ℝ) (hw : ∀ e, 0 ≤ w e)
    (hsl : ∀ u v, C.graph.Adj u v →
        0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0)
    (hneg : ∃ u v, C.graph.Adj u v ∧ φ s(u,v) < 0)
    (h : C.order/2 * (σ * (∑ u, starLoad C w u ^ 3) +
        edgeTotal C (fun e => w e * edgeDefect C w e) / 432) ≤ edgeTotal C φ) :
    let Y := edgeTotal C (sampleMass C w)
    let Z := edgeTotal C (fun e => w e * edgeDefect C w e) / Y
    0 < Y ∧ C.order * Y / 2 * (σ + Z / 864) ≤ edgeTotal C φ := by
  intro Y Z
  have he : Y = ∑ u, starLoad C w u ^ 3 := sample_total C w
  have hn (u : V) : 0 ≤ starLoad C w u ^ 3 :=
    pow_nonneg (sum_nonneg fun _ _ => hw _) _
  have hy : 0 < Y := by
    obtain ⟨u,v,hv,hp⟩ := hneg
    have h1 := (hsl u v hv).1
    change 0 ≤ starLoad C w u ^ 3 + starLoad C w v ^ 3 + φ s(u,v) at h1
    rw [he]
    linarith only [h1,hp,single_le_sum (fun i _ => hn i) (mem_univ u),
      single_le_sum (fun i _ => hn i) (mem_univ v)]
  let A := edgeTotal C (fun e => w e * edgeDefect C w e)
  have hA : 0 ≤ A := by
    unfold A edgeTotal
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_) (by norm_num)
    apply mul_nonneg (hw _)
    simp only [edgeDefect,Sym2.lift_mk]
    positivity
  have hz : Y * Z = A := mul_div_cancel₀ _ hy.ne'
  rw [← he] at h
  change C.order/2 * (σ*Y + A/432) ≤ edgeTotal C φ at h
  refine ⟨hy, ?_⟩
  have hh : C.order * (Y * Z) = C.order * A := congrArg (fun a => C.order*a) hz
  linarith only [h,hh,mul_nonneg C.order_nonneg hA]

end DLP.LiuBridge

#print axioms DLP.LiuBridge.sample_total
#print axioms DLP.LiuBridge.normalized_bound
-- FINAL-PROJECTION

