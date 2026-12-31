module
public import Mathlib.Tactic
public import DLP.LocalCounts
import all WeightedCheck
import all Quartic
public import Projection
import all Marginal

open Finset Classical Filter FractionalTripartite
noncomputable section
namespace O6

/-- Symmetric relative separation of two cubic loads. Total division gives
    value zero if both loads vanish. -/
@[expose] public def sep (a b : ℝ) : ℝ := |a^3-b^3|/(a^3+b^3)

private lemma sep_comm (a b : ℝ) : sep a b = sep b a := by
  unfold sep
  rw [abs_sub_comm,add_comm]

private lemma ratio_distance {p : ℝ} (hp : 0 ≤ p) :
    |2 * ratio p - 1| ≤ 3/2 * |p-1| := by
  have hd : 0 < 1+3*p^2 := by positivity
  have h : 2 * ratio p - 1 = (p-1)*(4*p^2+p+1)/(1+3*p^2) := by
    unfold ratio
    field_simp
    ring
  rw [h,abs_div,abs_mul,abs_of_pos hd,abs_of_pos (show 0 < 4*p^2+p+1 by positivity)]
  apply (div_le_iff₀ hd).mpr
  linarith only [mul_nonneg (abs_nonneg (p-1)) (sq_nonneg (p-1))]

/-- The slack in the two scalar rates controls the relative cubic gap. -/
public theorem sep_rates {a b α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 < α) (hβ : 0 < β)
    (ea : α^3+3*a^2*α = 2*(a^3+b^3)) (eb : β^3+3*b^2*β = 2*(a^3+b^3)) :
    sep a b ^ 4 ≤ 27 * (2-a/α-b/β) := by
  have hs : 0 < a^3+b^3 := by
    linarith [show 0 < α^3+3*a^2*α by positivity]
  have he : sep a b = |2 * ratio (a/α) - 1| := by
    rw [rootRatio hα hs ea, show 2*(a^3/(a^3+b^3))-1 =
      (a^3-b^3)/(a^3+b^3) by field_simp; ring,abs_div,abs_of_pos hs]
    rfl
  rw [he]
  have h := pow_le_pow_left₀ (abs_nonneg _) (ratio_distance (div_nonneg ha hα.le)) 4
  rw [mul_pow] at h
  simp only [Even.pow_abs (show Even 4 from ⟨2,rfl⟩)] at h ⊢
  linarith only [h,ratio_quartic ha hb hα hβ ea eb]

/-- Keep the cubic-root equations from Liu's scalar construction. -/
private lemma separated_rates {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ a/α+b/β ≤ 2-sep a b ^ 4/27 ∧
      ∀ t : ℝ, 0 ≤ t → 3*α*(a^2+t^2) ≤ 2*(a^3+b^3+t^3) ∧
        3*β*(b^2+t^2) ≤ 2*(a^3+b^3+t^3) := by
  have hs : 0 < 2*(a^3+b^3) := by
    rcases ha.eq_or_lt with h|h
    · have h' : 0 < b := by linarith
      positivity
    · positivity
  obtain ⟨α,hα,ea⟩ := cubicRoot a _ hs
  obtain ⟨β,hβ,eb⟩ := cubicRoot b _ hs
  refine ⟨α,β,hα,hβ,by linarith only [sep_rates ha hb hα hβ ea eb],?_⟩
  intro t ht
  constructor
  · linarith only [ea,show 0 ≤ (t-α)^2*(2*t+α) by positivity]
  · linarith only [eb,show 0 ≤ (t-β)^2*(2*t+β) by positivity]

end O6

namespace FractionalTripartite.DirectedTriangles
open O6
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

/- Adapted from Qingyong Liu, zero_edge_bound (CC BY 4.0).
   We retain the unused capacity at the two roots. -/
private theorem separated_capacity {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hc : G.Circulation x) (e : E) (he : x e = 0) :
    G.edgeLoad (G.triangleWeight x (G.tailSum x)) e ≤
      2 - sep (G.tailSum x (G.head e)) (G.tailSum x (G.tail e)) ^ 4/27 := by
  let d := G.tailSum x
  let a := d (G.head e)
  let b := d (G.tail e)
  have hd (v : V) : 0 ≤ d v := G.tailSum_nonneg hx v
  let next (p : G.Occ e) := G.edge p.val.1 (p.val.2+1)
  let last (p : G.Occ e) := G.edge p.val.1 (p.val.2+2)
  have hnT (p : G.Occ e) : G.tail (next p) = G.head e := by
    dsimp [next]
    rw [G.tail_edge, ← G.head_edge, p.property]
  have hlH (p : G.Occ e) : G.head (last p) = G.tail e := by
    dsimp [last]
    rw [G.next_head, p.property]
  have hnH (p : G.Occ e) : G.head (next p) = G.vertex p.val.1 (p.val.2+2) := by
    dsimp [next]
    rw [G.head_edge]
    have hadd : ∀ j : Fin 3, j+1+1=j+2 := by decide
    rw [hadd]
  have hlT (p : G.Occ e) : G.tail (last p) = G.vertex p.val.1 (p.val.2+2) := G.tail_edge _ _
  have hnext : Function.Injective next := by
    intro p q h
    apply Subtype.ext
    apply G.completionUnique e p.property q.property
    simpa only [hnH] using congrArg G.head h
  have hlast : Function.Injective last := by
    intro p q h
    apply Subtype.ext
    apply G.completionUnique e p.property q.property
    simpa only [hlT] using congrArg G.tail h
  have hA : (∑ p : G.Occ e, x (next p)) ≤ a := by
    have h := sum_injected_le next hnext (fun j => if G.tail j = G.head e then x j else 0)
      (fun j => by split <;> simp_all)
    simpa [hnT, a, d, tailSum] using h
  have hB : (∑ p : G.Occ e, x (last p)) ≤ b := by
    have h := sum_injected_le last hlast (fun j => if G.head j = G.tail e then x j else 0)
      (fun j => by split <;> simp_all)
    simpa [hlH, b, d, hc (G.tail e), headSum] using h
  have hformula (p : G.Occ e) :
      G.triangleWeight x d p.val.1 =
        ((3/2 : ℝ) * (x (next p)*(a^2+(d (G.vertex p.val.1 (p.val.2+2)))^2) +
                      x (last p)*((d (G.vertex p.val.1 (p.val.2+2)))^2+b^2))) /
        (b^3+a^3+(d (G.vertex p.val.1 (p.val.2+2)))^3) := by
    unfold triangleWeight triangleCost cubeSum
    rw [rotate_three _ p.val.2, rotate_three _ p.val.2]
    simp only [arcCost]
    change (3/2 : ℝ) * _ / _ = _
    rw [p.property, he, zero_mul, zero_add, G.tail_edge, ← G.head_edge, p.property]
    rw [show G.edge p.val.1 (p.val.2+1) = next p from rfl,
        show G.edge p.val.1 (p.val.2+2) = last p from rfl]
    have hv : G.vertex p.val.1 p.val.2 = G.tail e := by
      rw [← G.tail_edge p.val.1 p.val.2, p.property]
    rw [hnH, hlT, hlH, hv]
  rw [G.edgeLoad_occ]
  by_cases hab : 0 < a+b
  · obtain ⟨α,β,hα,hβ,hbound,ht⟩ := separated_rates (hd _) (hd _) hab
    calc
      _ ≤ ∑ p : G.Occ e, (x (next p)/α + x (last p)/β) := by
        apply Finset.sum_le_sum
        intro p _
        rw [hformula]
        let t := d (G.vertex p.val.1 (p.val.2+2))
        change (3/2 : ℝ)*(x (next p)*(a^2+t^2)+x (last p)*(t^2+b^2)) /
          (b^3+a^3+t^3) ≤ _
        have ht0 : 0 ≤ t := hd _
        have ha0 : 0 ≤ a := hd _
        have hb0 : 0 ≤ b := hd _
        have hden : 0 < b^3+a^3+t^3 := by
          rcases (hd (G.head e)).eq_or_lt with h | h
          · have hb' : 0 < b := by change 0 = a at h; linarith
            positivity
          · change 0 < a at h
            positivity
        obtain ⟨ha,hb⟩ := ht t ht0
        have h₁ : (3/2 : ℝ)*(a^2+t^2)/(b^3+a^3+t^3) ≤ 1/α := by
          apply (div_le_div_iff₀ hden hα).2
          linarith only [ha, show (3/2 : ℝ)*(a^2+t^2)*α = (3*α*(a^2+t^2))/2 by ring]
        have h₂ : (3/2 : ℝ)*(t^2+b^2)/(b^3+a^3+t^3) ≤ 1/β := by
          apply (div_le_div_iff₀ hden hβ).2
          linarith only [hb, show (3/2 : ℝ)*(t^2+b^2)*β = (3*β*(b^2+t^2))/2 by ring]
        calc
          _ = x (next p)*((3/2 : ℝ)*(a^2+t^2)/(b^3+a^3+t^3)) +
                x (last p)*((3/2 : ℝ)*(t^2+b^2)/(b^3+a^3+t^3)) := by ring
          _ ≤ x (next p)*(1/α)+x (last p)*(1/β) := by gcongr <;> apply hx
          _ = _ := by ring
      _ = (∑ p : G.Occ e, x (next p))/α + (∑ p : G.Occ e, x (last p))/β := by
        simp [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ a/α+b/β := add_le_add (div_le_div_of_nonneg_right hA hα.le)
          (div_le_div_of_nonneg_right hB hβ.le)
      _ ≤ 2 - sep a b ^ 4/27 := hbound
  · have ha : 0 ≤ a := hd _
    have hb : 0 ≤ b := hd _
    have hzero : sep a b = 0 := by
      rw [show a = 0 by linarith, show b = 0 by linarith]
      simp [sep]
    have old := G.zero_edge_bound hx hc e he
    rw [G.edgeLoad_occ] at old
    change (∑ p : G.Occ e, G.triangleWeight x d p.val.1) ≤ 2 - sep a b ^ 4/27
    simpa [hzero] using old

end FractionalTripartite.DirectedTriangles

namespace O6
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

/-- The original, unaugmented multiplier leaves all of its slack
    available to compare the two ends of each inactive arc. -/
private lemma plain_penalty {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hc : G.Circulation x) {r : ℝ}
    (ht : ∀ e, 2*G.tailSum (fun _ => 1) (G.tail e)+r ≤ 3*G.edgeLoad (fun _ => 1) e)
    (hh : ∀ e, 2*G.tailSum (fun _ => 1) (G.head e)+r ≤ 3*G.edgeLoad (fun _ => 1) e) :
    let d := G.tailSum x
    (∑ v, d v^3*(2*G.tailSum (fun _ => 1) v)) + r*(∑ v, d v^3) ≤
      ∑ v, d v^3 * G.vertexLoad (G.triangleWeight x d) v := by
  intro d
  let f (v : V) := G.tailSum (fun _ => 1) v + r/2
  have count : (∑ v, d v^3 * G.vertexLoad (G.triangleWeight x d) v) =
      (3/2 : ℝ) * ∑ e, G.arcCost x d e * G.edgeLoad (fun _ => 1) e := by
    rw [G.finish_vertexLoad,G.finish_edgeLoad,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [one_mul]
    exact G.cost_cancel hx t
  have base : (∑ v, d v^3*(2*G.tailSum (fun _ => 1) v)) + r*(∑ v, d v^3) =
      ∑ e, x e * (f (G.tail e)*d (G.tail e)^2 + f (G.head e)*d (G.head e)^2) := by
    simp_rw [mul_add, sum_add_distrib]
    rw [← G.sum_tail x (fun v => f v*d v^2), ← G.sum_head x (fun v => f v*d v^2),
        ← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [← hc v]
    unfold f d
    ring
  rw [count,base,mul_sum]
  apply sum_le_sum
  intro e _
  have h : f (G.tail e)*d (G.tail e)^2 + f (G.head e)*d (G.head e)^2 ≤
      (3/2 : ℝ) * (d (G.tail e)^2 + d (G.head e)^2) * G.edgeLoad (fun _ => 1) e := by
    unfold f
    linarith only [mul_le_mul_of_nonneg_right (ht e) (sq_nonneg (d (G.tail e))),
      mul_le_mul_of_nonneg_right (hh e) (sq_nonneg (d (G.head e)))]
  unfold DirectedTriangles.arcCost
  linarith only [mul_le_mul_of_nonneg_left h (hx e)]

private lemma plain_budget (bal : G.Circulation (fun _ => 1))
    {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hc : G.Circulation x)
    {r : ℝ} (ht : ∀ e, 2*G.tailSum (fun _ => 1) (G.tail e)+r ≤ 3*G.edgeLoad (fun _ => 1) e)
    (hh : ∀ e, 2*G.tailSum (fun _ => 1) (G.head e)+r ≤ 3*G.edgeLoad (fun _ => 1) e)
    (p : E → ℝ) :
    let d := G.tailSum x
    let s := fun e => d (G.tail e)^3 + d (G.head e)^3 + p e
    let L := G.edgeLoad (G.triangleWeight x d)
    (∑ e, (2-L e)*s e) + (∑ e, p e*L e) +
      2*r*(∑ v, d v^3) ≤ 2*∑ e, p e := by
  intro d s L
  have pair (a : E → ℝ) (hb : G.Circulation a) :
      ∑ e, a e * s e = 2 * (∑ v, d v^3 * G.tailSum a v) + ∑ e, p e * a e := by
    simp only [s, mul_add,sum_add_distrib]
    rw [← G.sum_tail a (fun v => d v^3),← G.sum_head a (fun v => d v^3)]
    simp_rw [← show ∀ v, G.tailSum a v = G.headSum a v from hb,
      mul_comm (G.tailSum a _) _,mul_comm (a _) (p _)]
    ring
  have one := pair _ bal
  simp only [one_mul,mul_one] at one
  have bl : G.Circulation L := by
    intro v
    unfold L
    rw [G.tail_edgeLoad,G.head_edgeLoad]
  have wt := pair L bl
  have pen := plain_penalty G hx hc ht hh
  dsimp only at pen
  simp_rw [show ∀ a b : ℝ, a*(2*b)=2*(a*b) from fun _ _ => by ring,← mul_sum] at pen
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  rw [one,wt]
  simp only [L,G.tail_edgeLoad,d]
  linarith only [pen]

private lemma separated_sum (bal : G.Circulation (fun _ => 1))
    {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hc : G.Circulation x)
    {r : ℝ} (ht : ∀ e, 2*G.tailSum (fun _ => 1) (G.tail e)+r ≤ 3*G.edgeLoad (fun _ => 1) e)
    (hh : ∀ e, 2*G.tailSum (fun _ => 1) (G.head e)+r ≤ 3*G.edgeLoad (fun _ => 1) e)
    (p : E → ℝ) (hp : ∀ t, 0 ≤ ∑ i, p (G.edge t i))
    (hk : ∀ e, let s := G.tailSum x (G.tail e)^3 + G.tailSum x (G.head e)^3 + p e
               0 ≤ s ∧ x e * s = 0) :
    let d := G.tailSum x
    let s := fun e => d (G.tail e)^3 + d (G.head e)^3 + p e
    (∑ e, s e * sep (d (G.tail e)) (d (G.head e)) ^ 4) +
      54*r*(∑ v, d v^3) ≤ 54*∑ e, p e := by
  intro d s
  let L := G.edgeLoad (G.triangleWeight x d)
  have charge (e : E) : s e * sep (d (G.tail e)) (d (G.head e)) ^ 4 ≤
      27*((2-L e)*s e) := by
    have h : 0 ≤ s e ∧ x e * s e = 0 := hk e
    rcases mul_eq_zero.mp h.2 with h0|h0
    · have hl := G.separated_capacity hx hc e h0
      rw [sep_comm] at hl
      unfold L d
      linarith only [mul_le_mul_of_nonneg_right hl h.1]
    simp [h0]
  have tot := sum_le_sum (s := univ) fun e _ => charge e
  rw [← mul_sum] at tot
  have pos : 0 ≤ ∑ e, p e * L e := by
    unfold L
    rw [G.finish_edgeLoad]
    exact sum_nonneg fun t _ => mul_nonneg (G.triangleWeight_nonneg hx
      (G.tailSum_nonneg hx) _) (hp t)
  have h := plain_budget G bal hx hc ht hh p
  dsimp only at h
  linarith only [h,tot,pos]

end O6

namespace DLP.LiuBridge
open O6
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

@[expose] public def separationCost (φ w : Sym2 V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => starSlack C φ w s(u,v) *
    sep (starLoad C w u) (starLoad C w v) ^ 4, by
      intro u v
      dsimp only
      rw [show s(u,v) = s(v,u) from Sym2.eq_swap,sep_comm]⟩

/-- A bound on all present edges, regardless of the sign of the price.
    The same complementary weighting as in the projection may be used. -/
public theorem separation_budget {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v) * starSlack C φ w s(u,v) = 0) :
    edgeTotal C (separationCost C φ w) + 27*σ*C.order*(∑ u, starLoad C w u ^ 3) ≤
      54 * edgeTotal C φ := by
  let G := liftGraph C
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
  have hp (t : Cycle C) : 0 ≤ ∑ i, up C φ (G.edge t i) := by
    rw [Fin.sum_univ_three]
    change 0 ≤ φ s(t.val 0,t.val 1) + φ s(t.val 1,t.val 2) + φ s(t.val 2,t.val 0)
    rw [show s(t.val 2,t.val 0) = s(t.val 0,t.val 2) from Sym2.eq_swap]
    linarith [hφ _ _ _ t.property]
  have h := separated_sum G (balance C) (x := up C w) (fun _ => hw _) (up_bal C w)
    ht hh (up C φ) hp (by
      intro e
      unfold G
      simp only [up_star]
      exact hk _ _ e.2.property)
  simp only [G,up_star] at h
  change (∑ e, up C (separationCost C φ w) e) +
    54*(σ*C.order)*(∑ v : Fin 3 × V, starLoad C w v.2 ^ 3) ≤ 54*∑ e, up C φ e at h
  rw [up_sum,up_sum,three (fun u => starLoad C w u ^ 3)] at h
  linarith only [h]

/-- Slack carried by pairs whose cubic levels differ by at least ε times
    their sum. Only positive thresholds have a probabilistic interpretation. -/
@[expose] public def distantSlack (φ w : Sym2 V → ℝ) (ε : ℝ) : ℝ :=
  (∑ u, ∑ v ∈ C.nbrs u, if ε ≤ sep (starLoad C w u) (starLoad C w v)
    then starSlack C φ w s(u,v) else 0) / 2

omit [DecidableEq V] in
public theorem distant_bound {φ w : Sym2 V → ℝ}
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {ε : ℝ} (he : 0 ≤ ε) :
    ε^4 * distantSlack C φ w ε ≤ edgeTotal C (separationCost C φ w) := by
  unfold distantSlack edgeTotal
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [mul_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun v hv => ?_
  have hn := hs u v (C.mem_nbrs.mp hv)
  simp only [separationCost,Sym2.lift_mk]
  split
  · rename_i h
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he h 4) hn
  · rw [mul_zero]
    exact mul_nonneg hn (by positivity)

private def far (φ w : Sym2 V → ℝ) (ε : ℝ) (u z : V) :=
  if ε ≤ sep (starLoad C w u) (starLoad C w z) then starSlack C φ w s(u,z) else 0

private def bill (φ w : Sym2 V → ℝ) (ε : ℝ) (u v z : V) :=
  w s(u,v) / starLoad C w u * far C φ w ε u z

omit [DecidableEq V] in
private lemma far_nn {φ w : Sym2 V → ℝ} {ε : ℝ}
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {u z : V} (h : C.graph.Adj u z) : 0 ≤ far C φ w ε u z := by
  unfold far
  split
  · exact hs u z h
  · exact le_rfl

omit [DecidableEq V] in
private lemma star_pos {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {u v : V} (ha : C.graph.Adj u v) (hp : 0 < w s(u,v)) : 0 < starLoad C w u :=
  hp.trans_le (single_le_sum (f := fun z => w s(u,z)) (fun _ _ => hw _) (C.mem_nbrs.mpr ha))

private lemma bill_sum {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) (ε : ℝ) :
    (∑ u, ∑ v ∈ C.nbrs u, ∑ z ∈ C.link u v, bill C φ w ε u v z) ≤
      2*distantSlack C φ w ε := by
  unfold distantSlack
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply sum_le_sum
  intro u _
  let a := starLoad C w u
  have ha : 0 ≤ a := sum_nonneg fun _ _ => hw _
  change _ ≤ ∑ z ∈ C.nbrs u, far C φ w ε u z
  calc
    _ ≤ ∑ v ∈ C.nbrs u, ∑ z ∈ C.nbrs u, bill C φ w ε u v z := by
      apply sum_le_sum
      intro v _
      exact sum_le_sum_of_subset_of_nonneg
        (fun z hz => C.mem_nbrs.mpr (C.tri_adj (C.mem_link.mp hz)).2.1)
        (fun z hz _ => mul_nonneg (div_nonneg (hw _) ha) (far_nn C hs (C.mem_nbrs.mp hz)))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro z hz
      unfold bill
      rw [← sum_mul,← sum_div]
      change a/a * far C φ w ε u z ≤ _
      exact mul_le_of_le_one_left (far_nn C hs (C.mem_nbrs.mp hz))
        (by rcases ha.eq_or_lt with h|h
            · simp [← h]
            · exact (div_self h.ne').le)

omit [DecidableEq V] in
private lemma reverse_sum (f : V → V → ℝ) :
    (∑ u, ∑ v ∈ C.nbrs u, f v u) = ∑ u, ∑ v ∈ C.nbrs u, f u v := by
  simp only [Complex.nbrs,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : C.graph.Adj u v
  · simp [h,h.symm]
  simp [h,show ¬ C.graph.Adj v u from fun he => h he.symm]

private lemma pay {a b c x s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : 2*(a^3+b^3+c^3) ≤ s+t) :
    x*(a^2+b^2) ≤ x/a*s + x/b*t := by
  let U := max a b
  have hu : 0 < U := ha.trans_le (le_max_left _ _)
  have h1 : U*(a^2+b^2) ≤ s+t := by
    unfold U
    rcases max_choice a b with e|e
    · rw [e]
      have hab : b ≤ a := (le_max_right _ _).trans_eq e
      linarith only [h,pow_nonneg hb.le 3,pow_nonneg hc 3,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hab 2) ha.le]
    · rw [e]
      have hab : a ≤ b := (le_max_left _ _).trans_eq e
      linarith only [h,pow_nonneg ha.le 3,pow_nonneg hc 3,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 2) hb.le]
  calc
    _ ≤ x/U*(s+t) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hu).mpr
      linarith only [mul_le_mul_of_nonneg_left h1 hx]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hx ha (le_max_left _ _)) hs)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hx hb (le_max_right _ _)) ht)

private lemma third_payment {φ w : Sym2 V → ℝ} (hφ : C.Covered φ)
    (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v) * starSlack C φ w s(u,v) = 0)
    {u v z : V} (h : C.Tri u v z) :
    sampleMass C w s(u,v) ≤
      w s(u,v)/starLoad C w u * starSlack C φ w s(u,z) +
      w s(u,v)/starLoad C w v * starSlack C φ w s(v,z) := by
  obtain ⟨huv,huz,hvz⟩ := C.tri_adj h
  rcases (hw s(u,v)).eq_or_lt with hx|hx
  · simp [sampleMass,← hx]
  have hv := star_pos C hw huv.symm (by rw [Sym2.eq_swap]; exact hx)
  have hz : 0 ≤ starLoad C w z := sum_nonneg fun _ _ => hw _
  apply pay (star_pos C hw huv hx) hv hz hx.le (hk _ _ huz).1 (hk _ _ hvz).1
  have h0 := (mul_eq_zero.mp (hk _ _ huv).2).resolve_left hx.ne'
  simp only [starSlack,Sym2.lift_mk] at h0 ⊢
  linarith only [h0,hφ u v z h]

private lemma close_cube {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 < ε) (h : |a-b| < ε * max a b) :
    sep a b < 3*ε := by
  have h0 : 0 < max a b :=
    pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) he.le
  have h1 : (max a b)^3 ≤ a^3+b^3 := by
    rcases max_choice a b with e|e <;> rw [e] <;> linarith [pow_nonneg ha 3,pow_nonneg hb 3]
  have h2 : 0 ≤ a^2+a*b+b^2 := by positivity
  have h3 : a^2+a*b+b^2 ≤ 3*(max a b)^2 := by
    linarith only [pow_le_pow_left₀ ha (le_max_left a b) 2,
      pow_le_pow_left₀ hb (le_max_right a b) 2,sq_nonneg (a-b)]
  unfold sep
  apply (div_lt_iff₀ ((pow_pos h0 3).trans_le h1)).mpr
  rw [show a^3-b^3=(a-b)*(a^2+a*b+b^2) by ring,abs_mul,abs_of_nonneg h2]
  linarith only [mul_le_mul_of_nonneg_left h3 (abs_nonneg (a-b)),
    mul_lt_mul_of_pos_right h (pow_pos h0 2),mul_le_mul_of_nonneg_left h1 he.le]

private lemma close_through {a b c r t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : 0 < r) (ht : 0 < t) (hr1 : r ≤ 1) (ht1 : t ≤ 1)
    (hab : sep a b < r) (hbc : sep b c < t) : sep a c < r+t := by
  have h1 : |a^3-b^3| ≤ r*(a^3+b^3) := by
    rcases (show 0 ≤ a^3+b^3 by positivity).eq_or_lt with h|h
    · have : a^3=b^3 := by linarith [pow_nonneg ha 3,pow_nonneg hb 3]
      rw [← h, this,sub_self,abs_zero,mul_zero]
    exact ((div_lt_iff₀ h).mp hab).le
  have h2 : |b^3-c^3| ≤ t*(b^3+c^3) := by
    rcases (show 0 ≤ b^3+c^3 by positivity).eq_or_lt with h|h
    · have : b^3=c^3 := by linarith [pow_nonneg hb 3,pow_nonneg hc 3]
      rw [← h,this,sub_self,abs_zero,mul_zero]
    exact ((div_lt_iff₀ h).mp hbc).le
  unfold sep
  rcases (show 0 ≤ a^3+c^3 by positivity).eq_or_lt with h|h
  · rw [← h,div_zero]; positivity
  apply (div_lt_iff₀ h).mpr
  have cross (x y z r t : ℝ) (hr : 0 < r) (ht : 0 < t) (ht' : t ≤ 1)
      (hxy : x-y ≤ r*(x+y)) (hyz : y-z ≤ t*(y+z))
      (hxz : 0 < x+z) : x-z < (r+t)*(x+z) := by
    by_contra! bad
    have hp : 0 < x-z := lt_of_lt_of_le (by positivity) bad
    linarith only [mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left hyz (show 0 ≤ 1+r by positivity),mul_pos (mul_pos hr ht) hp,bad]
  have h3 := cross (c^3) (b^3) (a^3) t r ht hr hr1
    (by linarith [(abs_le.mp h2).1]) (by linarith [(abs_le.mp h1).1]) (by linarith)
  have h4 := cross (a^3) (b^3) (c^3) r t hr ht ht1
    (abs_le.mp h1).2 (abs_le.mp h2).2 h
  exact abs_lt.mpr ⟨by linarith only [h3],by linarith only [h4]⟩

/-- Unnormalized number of distant third vertices, averaged over the two
    orientations and weighted by the mass of the sampled edge. -/
@[expose] public def thirdTail (w : Sym2 V → ℝ) (δ : ℝ) :=
  (∑ u, ∑ v ∈ C.nbrs u, ∑ z ∈ C.link u v,
    if δ ≤ sep (starLoad C w u) (starLoad C w z)
    then sampleMass C w s(u,v) else 0) / 2

private def badPair (w : Sym2 V → ℝ) (ε : ℝ) (u v : V) :=
  if ε * max (starLoad C w u) (starLoad C w v) ≤ |starLoad C w u - starLoad C w v|
    then sampleMass C w s(u,v) else 0

omit [DecidableEq V] in
private lemma bad_nn {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (ε : ℝ) (u v : V) :
    0 ≤ badPair C w ε u v := by
  unfold badPair
  split
  · exact mul_nonneg (hw _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact le_rfl

private lemma third_split {φ w : Sym2 V → ℝ} (hφ : C.Covered φ)
    (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v) * starSlack C φ w s(u,v) = 0)
    {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1/4)
    {u v z : V} (h : C.Tri u v z) :
    (if 4*ε ≤ sep (starLoad C w u) (starLoad C w z) then sampleMass C w s(u,v) else 0) ≤
      badPair C w ε u v + (bill C φ w ε u v z + bill C φ w ε v u z) := by
  have hn (i : V) : 0 ≤ starLoad C w i := sum_nonneg fun _ _ => hw _
  have hs : ∀ i j, C.graph.Adj i j → 0 ≤ starSlack C φ w s(i,j) :=
    fun i j hij => (hk i j hij).1
  have hpos (i j : V) (hi : C.graph.Adj i z) : 0 ≤ bill C φ w ε i j z :=
    mul_nonneg (div_nonneg (hw _) (hn _)) (far_nn C hs hi)
  have h0 := add_nonneg (hpos u v (C.tri_adj h).2.1) (hpos v u (C.tri_adj h).2.2)
  split
  · rename_i hd
    by_cases hbad : ε * max (starLoad C w u) (starLoad C w v) ≤
        |starLoad C w u-starLoad C w v|
    · simpa only [badPair,hbad,↓reduceIte] using
        (le_add_of_nonneg_right h0 : sampleMass C w s(u,v) ≤ _)
    have hu : ε ≤ sep (starLoad C w u) (starLoad C w z) := by linarith
    have hv : ε ≤ sep (starLoad C w v) (starLoad C w z) := by
      by_contra! hlow
      have h' := close_through (hn u) (hn v) (hn z)
        (show 0 < 3*ε by positivity) he (by linarith) (by linarith)
        (close_cube (hn u) (hn v) he (lt_of_not_ge hbad)) hlow
      linarith only [h',hd]
    apply le_add_of_nonneg_of_le (bad_nn C hw ε u v)
    simp only [bill,far,hu,hv,↓reduceIte,show s(v,u)=s(u,v) from Sym2.eq_swap]
    exact third_payment C hφ hw hk h
  · exact add_nonneg (bad_nn C hw ε u v) h0

private lemma third_total {φ w : Sym2 V → ℝ} (hφ : C.Covered φ)
    (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v) * starSlack C φ w s(u,v) = 0)
    {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1/4) :
    thirdTail C w (4*ε) ≤ C.order * tailMass C w ε + 2*distantSlack C φ w ε := by
  let B := bill C φ w ε
  let F (u v : V) := ∑ z ∈ C.link u v, B u v z
  have hsum : (∑ u, ∑ v ∈ C.nbrs u, F u v) ≤ 2*distantSlack C φ w ε :=
    bill_sum C hw (fun u v h => (hk u v h).1) ε
  have ht : (∑ u, ∑ v ∈ C.nbrs u, ∑ z ∈ C.link u v,
      if 4*ε ≤ sep (starLoad C w u) (starLoad C w z) then sampleMass C w s(u,v) else 0)
      ≤ ∑ u, ∑ v ∈ C.nbrs u, (C.order*badPair C w ε u v + (F u v + F v u)) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    refine (sum_le_sum (s := C.link u v) (fun z hz =>
      third_split C hφ hw hk he hle (C.mem_link.mp hz))).trans ?_
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (bad_nn C hw ε u v)
      exact Nat.cast_le.mpr (card_le_univ _)
    · unfold F
      rw [C.link_comm v u]
  simp only [sum_add_distrib,← mul_sum] at ht
  rw [reverse_sum C F] at ht
  unfold thirdTail tailMass
  unfold badPair at ht
  linarith only [ht,hsum]

/-- Third-vertex concentration, with the first endpoint sampled by a fair
    orientation of an active pair. No independence within the pair is used. -/
public theorem third_budget {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v) * starSlack C φ w s(u,v) = 0)
    {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1/4) :
    ε^4 * thirdTail C w (4*ε) ≤
      918*(2*edgeTotal C φ - σ*C.order*(∑ u, starLoad C w u ^ 3)) := by
  have hg := degree_budget C hd hs hr hφ hw hk
  have h0 : 0 ≤ degreeLoss C w d₁ :=
    sum_nonneg fun u _ => mul_nonneg (pow_nonneg (star_nn C hw u) 3)
      (sub_nonneg.mpr (hd.degree u))
  have ha := mul_le_mul_of_nonneg_left (tail_bound C hw he.le) C.order_nonneg
  have hd1 := separation_budget C hd hs hr hφ hw hk
  have hd2 := distant_bound C (φ := φ) (w := w) (fun u v h => (hk u v h).1) he.le
  have hT := mul_le_mul_of_nonneg_left (third_total C hφ hw hk he hle) (pow_nonneg he.le 4)
  unfold cubeMass at hg
  linarith only [hg,h0,ha,hd1,hd2,hT]


/-- A center has more than half the vertices in its relative level neighborhood.
    This neighborhood is measured in the whole vertex set, not in the link. -/
@[expose] public def levelNeighbors (w : Sym2 V → ℝ) (δ : ℝ) (u : V) :=
  univ.filter (fun z => sep (starLoad C w u) (starLoad C w z) < δ)

@[expose] public def outside (w : Sym2 V → ℝ) (δ : ℝ) (u : V) : ℝ :=
  if ((levelNeighbors C w δ u).card : ℝ) ≤ C.order/2 then 1 else 0

omit [DecidableEq V] in
public theorem band_pair {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {u v : V} (hu : outside C w δ u = 0) (hv : outside C w δ v = 0) :
    sep (starLoad C w u) (starLoad C w v) < 2*δ := by
  have high (i : V) (h : outside C w δ i = 0) :
      C.order/2 < ((levelNeighbors C w δ i).card : ℝ) := by
    unfold outside at h
    split at h
    · norm_num at h
    · exact lt_of_not_ge (by assumption)
  let A := levelNeighbors C w δ u
  let B := levelNeighbors C w δ v
  have hc : 0 < ((A ∩ B).card : ℝ) := by
    have h := card_inter_lower A B
    change (A.card : ℝ) + B.card - C.order ≤ _ at h
    unfold A B at *
    linarith only [h,high u hu,high v hv]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A ∩ B).card by exact_mod_cast hc)
  obtain ⟨h1,h2⟩ := mem_inter.mp hz
  have h3 := (mem_filter.mp h1).2
  have h4 := (mem_filter.mp h2).2
  rw [two_mul]
  apply close_through (star_nn C hw u) (star_nn C hw z) (star_nn C hw v) hδ hδ hδ1 hδ1 h3
  rw [sep_comm]
  exact h4

private lemma outside_count {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {δ R : ℝ} (hl : ∀ u v, C.graph.Adj u v →
      C.order / 2 + R ≤ ((C.link u v).card : ℝ)) :
    R * (∑ u, fairMass C w u * outside C w δ u) ≤ thirdTail C w δ := by
  have point (u v : V) (h : C.graph.Adj u v) :
      R*(sampleMass C w s(u,v)*outside C w δ u) ≤
       ∑ z ∈ C.link u v, if δ ≤ sep (starLoad C w u) (starLoad C w z)
         then sampleMass C w s(u,v) else 0 := by
    have hn : 0 ≤ sampleMass C w s(u,v) :=
      mul_nonneg (hw _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    unfold outside
    split
    · rename_i hlow
      let A := levelNeighbors C w δ u
      have hR : R ≤ (((C.link u v) \ A).card : ℝ) := by
        have h1 := card_sdiff_lower (C.link u v) A
        change (A.card : ℝ) ≤ _ at hlow
        linarith only [h1,hlow,hl u v h]
      rw [mul_one]
      refine (mul_le_mul_of_nonneg_right hR hn).trans ?_
      rw [← nsmul_eq_mul,← sum_const]
      refine (sum_le_sum (s := C.link u v \ A)
        (g := fun z => if δ ≤ sep (starLoad C w u) (starLoad C w z)
          then sampleMass C w s(u,v) else 0) ?_).trans ?_
      · intro z hz
        have he := (mem_sdiff.mp hz).2
        simp only [A,levelNeighbors,mem_filter,mem_univ,true_and,not_lt] at he
        simp [he]
      · exact sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun z _ _ => by split <;> first | exact hn | exact le_rfl)
    · rw [mul_zero,mul_zero]
      exact sum_nonneg fun z _ => by split <;> first | exact hn | exact le_rfl
  have h := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := C.nbrs u)
    fun v hv => point u v (C.mem_nbrs.mp hv)
  simp only [← mul_sum,← sum_mul] at h
  unfold thirdTail fairMass starLoad
  unfold starLoad at h
  simp_rw [div_mul_eq_mul_div,← sum_div]
  linarith only [h]

/-- The cubic mass outside the common band is small as soon as the link
    lower bound exceeds half the order by R. -/
public theorem band_budget {d₁ d₂ σ R : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v) * starSlack C φ w s(u,v) = 0)
    {ε : ℝ} (he : 0 < ε) (hle : ε ≤ 1/4)
    (hR : 0 ≤ R) (hN : R ≤ C.order)
    (hl : ∀ u v, C.graph.Adj u v → C.order/2 + R ≤ ((C.link u v).card : ℝ)) :
    ε^4 * R * ((∑ u, starLoad C w u ^ 3 * outside C w (4*ε) u) -
      ε*(∑ u, starLoad C w u ^ 3)) ≤
      945*(2*edgeTotal C φ - σ*C.order*(∑ u, starLoad C w u ^ 3)) := by
  have hc := outside_count C (δ := 4*ε) hw hl
  have ht := third_budget C hd hs hr hφ hw hk he hle
  have hf := fair_test C w (outside C w (4*ε)) (by
    intro u
    unfold outside
    split <;> norm_num)
  have hv := variation_young C hw he.le
  have hg := degree_budget C hd hs hr hφ hw hk
  have hn : 0 ≤ degreeLoss C w d₁ :=
    sum_nonneg fun u _ => mul_nonneg (pow_nonneg (star_nn C hw u) 3)
      (sub_nonneg.mpr (hd.degree u))
  have hY : 0 ≤ cubeMass C w :=
    sum_nonneg fun u _ => pow_nonneg (star_nn C hw u) 3
  have hA : 0 ≤ remainder C w := by
    unfold remainder edgeTotal
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_) (by norm_num)
    apply mul_nonneg (hw _)
    simp only [edgeDefect,Sym2.lift_mk]
    positivity
  have hW : ε^4*R*(variation C w-ε*cubeMass C w) ≤ C.order*remainder C w/16 := by
    have h1 : ε*R ≤ C.order/4 := by linarith only [mul_le_mul_of_nonneg_right hle hR,hN]
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ ε*R by positivity),
      mul_le_mul_of_nonneg_right h1 hA, show 0 ≤ ε^5*R*cubeMass C w by positivity]
  unfold cubeMass at hg hW
  linarith only [ht,hW,hg,hn,mul_le_mul_of_nonneg_left hc (pow_nonneg he.le 4),
    mul_le_mul_of_nonneg_left (abs_le.mp hf).1 (show 0 ≤ ε^4*R by positivity)]

end DLP.LiuBridge


namespace O6
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

private lemma localize_face {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (p g k : E → ℝ) (hg : ∀ e, g e ≤ 1) (t : T)
    (hp : 0 ≤ ∑ i, p (G.edge t i))
    (hcontact : ∀ i j, g (G.edge t i) ≤ k (G.edge t j))
    (hs : ∀ e, 0 ≤ G.tailSum x (G.tail e)^3 + G.tailSum x (G.head e)^3 + p e) :
    let d := G.tailSum x
    let s := fun e => d (G.tail e)^3 + d (G.head e)^3 + p e
    let W := G.triangleWeight x d t
    W * (∑ i, g (G.edge t i) * s (G.edge t i)) ≤
      W * (∑ i, p (G.edge t i)) + 3 * ∑ i, k (G.edge t i) * G.arcCost x d (G.edge t i) := by
  intro d s W
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j => g (G.edge t j)) univ_nonempty
  let m := g (G.edge t i)
  have H : (∑ j, s (G.edge t j)) = 2*G.cubeSum d t + ∑ j, p (G.edge t j) := by
    simp only [s,G.tail_edge,G.head_edge,DirectedTriangles.cubeSum,sum_add_distrib]
    have swap : (∑ j : Fin 3, d (G.vertex t (j+1))^3) =
        ∑ j, d (G.vertex t j)^3 :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin 3)) _ _ (fun _ => rfl)
    rw [swap,two_mul]
  have hW : 0 ≤ W := G.triangleWeight_nonneg hx (G.tailSum_nonneg hx) _
  have h1 : (∑ j, g (G.edge t j) * s (G.edge t j)) ≤
      m * (∑ j, s (G.edge t j)) := by
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hi j hj) (hs _)
  have h2 : m*G.triangleCost x d t ≤
      3/2 * ∑ j, k (G.edge t j) * G.arcCost x d (G.edge t j) := by
    unfold DirectedTriangles.triangleCost
    rw [mul_left_comm,mul_sum (s := univ) (a := m)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcontact i j)
      (mul_nonneg (hx _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hc : W * G.cubeSum d t = G.triangleCost x d t := G.cost_cancel hx t
  have h3 : m * (∑ j, p (G.edge t j)) ≤ ∑ j, p (G.edge t j) :=
    mul_le_of_le_one_left hp (hg _)
  rw [H] at h1
  linarith only [mul_le_mul_of_nonneg_left h1 hW,mul_le_mul_of_nonneg_left h3 hW,
    congrArg (fun q : ℝ => m*q) hc,h2]

private lemma localize_arcs (bal : G.Circulation (fun _ => 1))
    {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (hc : G.Circulation x)
    {r n : ℝ} (ht : ∀ e, 2*G.tailSum (fun _ => 1) (G.tail e)+r ≤ 3*G.edgeLoad (fun _ => 1) e)
    (hh : ∀ e, 2*G.tailSum (fun _ => 1) (G.head e)+r ≤ 3*G.edgeLoad (fun _ => 1) e)
    (hn : ∀ e, G.edgeLoad (fun _ => 1) e ≤ n)
    (p g k : E → ℝ) (hp : ∀ t, 0 ≤ ∑ i, p (G.edge t i))
    (hg : ∀ e, g e ≤ 1) (hnk : ∀ e, 0 ≤ k e)
    (hcontact : ∀ t i j, g (G.edge t i) ≤ k (G.edge t j))
    (hk : ∀ e, let s := G.tailSum x (G.tail e)^3 + G.tailSum x (G.head e)^3 + p e
               0 ≤ s ∧ x e * s = 0) :
    let d := G.tailSum x
    let s := fun e => d (G.tail e)^3 + d (G.head e)^3 + p e
    2 * (∑ e, g e * s e) + 2*r*(∑ v, d v^3) ≤
      2*(∑ e, p e) + 3*n*(∑ e, k e * G.arcCost x d e) := by
  intro d s
  let L := G.edgeLoad (G.triangleWeight x d)
  have left (e : E) : 2 * (g e * s e) ≤ (2-L e)*s e + g e*s e*L e := by
    have hh' : 0 ≤ s e ∧ x e*s e = 0 := hk e
    rcases mul_eq_zero.mp hh'.2 with he|he
    · have hn' : 0 ≤ 2-L e := sub_nonneg.mpr (G.zero_edge_bound hx hc e he)
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (hg e)) hn') hh'.1]
    simp [he]
  have h1 := sum_le_sum (s := univ) (fun e _ => left e)
  rw [← mul_sum,sum_add_distrib] at h1
  have h2 : (∑ e, g e*s e*L e) ≤ (∑ e, p e*L e) +
      3 * (∑ e, k e*G.arcCost x d e*G.edgeLoad (fun _ => 1) e) := by
    unfold L
    rw [G.finish_edgeLoad,G.finish_edgeLoad,G.finish_edgeLoad,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    rw [one_mul]
    exact localize_face G hx p g k hg t (hp t) (hcontact t) (fun e => (hk e).1)
  have h3 : (∑ e, k e*G.arcCost x d e*G.edgeLoad (fun _ => 1) e) ≤
      (∑ e, k e*G.arcCost x d e)*n := by
    rw [sum_mul]
    exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hn _)
      (mul_nonneg (hnk _) (mul_nonneg (hx _) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have h4 := plain_budget G bal hx hc ht hh p
  dsimp only at h4
  linarith only [h1,h2,h3,h4]

end O6

namespace DLP.LiuBridge
open O6
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

private lemma occ_upper (e : Sheet C) :
    (liftGraph C).edgeLoad (fun _ => 1) e ≤ C.order := by
  let G := liftGraph C
  let f := fun p : G.Occ e => (G.vertex p.val.1 (p.val.2+2)).2
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply G.completionUnique e p.property q.property
    apply Prod.ext
    · have hi : p.val.2 = q.val.2 := congrArg Prod.fst (p.property.trans q.property.symm)
      change p.val.2+2 = q.val.2+2
      rw [hi]
    · exact h
  rw [DirectedTriangles.edgeLoad_occ]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Complex.order,← Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)

/-- With l the indicator of J and g the indicator of its internal edges,
    the slack internal to J is at most B/2 plus three times n times its fair mass. -/
public theorem internal_slack {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0)
    (l : V → ℝ) (g : Sym2 V → ℝ) (hl : ∀ u, 0 ≤ l u)
    (hg : ∀ u v, C.graph.Adj u v → g s(u,v) ≤ 1 ∧ g s(u,v) ≤ l u) :
    2 * edgeTotal C (fun e => g e * starSlack C φ w e) +
      σ*C.order*(∑ u, starLoad C w u ^ 3) ≤
      2*edgeTotal C φ + 3*C.order*(∑ u, starLoad C (sampleMass C w) u * l u) := by
  let G := liftGraph C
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
  have hp (t : Cycle C) : 0 ≤ ∑ i, up C φ (G.edge t i) := by
    rw [Fin.sum_univ_three]
    change 0 ≤ φ s(t.val 0,t.val 1) + φ s(t.val 1,t.val 2) + φ s(t.val 2,t.val 0)
    rw [show s(t.val 2,t.val 0) = s(t.val 0,t.val 2) from Sym2.eq_swap]
    linarith [hφ _ _ _ t.property]
  have hcontact (t : Cycle C) (i j : Fin 3) :
      up C g (G.edge t i) ≤ up C (ends l) (G.edge t j) := by
    have h1 : g s(t.val i,t.val (i+1)) ≤ l (t.val i) := (hg _ _ (adj C t i)).2
    have h2 := (hg _ _ (adj C t i).symm).2
    rw [show s(t.val (i+1),t.val i) = s(t.val i,t.val (i+1)) from Sym2.eq_swap] at h2
    change g s(t.val i,t.val (i+1)) ≤ l (t.val j) + l (t.val (j+1))
    have cases3 : ∀ a b : Fin 3, a=b ∨ a=b+1 ∨ a+1=b := by decide
    rcases cases3 i j with h|h|h
    · exact h1.trans (by rw [h]; exact le_add_of_nonneg_right (hl _))
    · exact h1.trans (by rw [h]; exact le_add_of_nonneg_left (hl _))
    · exact h2.trans (by rw [h]; exact le_add_of_nonneg_right (hl _))
  have h := localize_arcs G (balance C) (x := up C w) (fun _ => hw _) (up_bal C w)
    ht hh (occ_upper C) (up C φ) (up C g) (up C (ends l)) hp
    (fun e => (hg _ _ e.2.property).1) (fun _ => add_nonneg (hl _) (hl _))
    hcontact (by
      intro e
      unfold G
      simp only [up_star]
      exact hk _ _ e.2.property)
  simp only [G,DirectedTriangles.arcCost,up_star] at h
  change 2 * (∑ e, up C g e * up C (starSlack C φ w) e) +
      2*(σ*C.order)*(∑ v : Fin 3 × V, starLoad C w v.2 ^ 3) ≤
      2*(∑ e, up C φ e) + 3*C.order*(∑ e, up C (ends l) e * up C (sampleMass C w) e) at h
  simp_rw [mul_comm (up C (ends l) _)] at h
  rw [six,six,up_sum,three (fun u => starLoad C w u ^ 3),endpoint_sum C (sampleMass C w) l] at h
  linarith only [h]

end DLP.LiuBridge
#print axioms O6.sep_rates
#print axioms FractionalTripartite.DirectedTriangles.separated_capacity
#print axioms O6.plain_penalty
#print axioms O6.separated_sum
#print axioms DLP.LiuBridge.separation_budget
#print axioms DLP.LiuBridge.distant_bound
#print axioms DLP.LiuBridge.bill_sum
#print axioms DLP.LiuBridge.third_payment
#print axioms DLP.LiuBridge.third_split
#print axioms DLP.LiuBridge.third_total
#print axioms DLP.LiuBridge.third_budget
#print axioms DLP.LiuBridge.band_pair
#print axioms DLP.LiuBridge.band_budget
#print axioms O6.plain_budget
#print axioms O6.localize_face
#print axioms O6.localize_arcs
#print axioms DLP.LiuBridge.occ_upper
#print axioms DLP.LiuBridge.internal_slack
-- FINAL-SEPARATION

