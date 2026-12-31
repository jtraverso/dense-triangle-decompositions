module
import all WeightedCheck
import Mathlib.Tactic

/- Quantitative refinement of Qingyong Liu's scalar and circulation argument
   (CC BY 4.0). WeightedCheck is the existing combined bridge module. -/
open Finset Classical Filter
open FractionalTripartite
noncomputable section
namespace O6

private lemma contraction {u v : ℝ} (h : v ≤ u) :
    ratio u - ratio v ≤ u - v := by
  unfold ratio
  have h1 : 0 < 1+3*u^2 := by positivity
  have h2 : 0 < 1+3*v^2 := by positivity
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 1+(u-v)^2+3*u^2*v^2 by positivity)]

private lemma gap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : ratio p + ratio q = 1) :
    3*(p-1)^4 ≤ 16*(2-p-q) := by
  have hp2 : p ≤ 2 := by
    by_contra! h
    have hq0 : 0 ≤ ratio q := by unfold ratio; positivity
    have h2 : 1 < ratio 2 := by norm_num [ratio]
    linarith [ratio_monotone (by norm_num : (0:ℝ) ≤ 2) h]
  have hle : q ≤ 2-p := by
    by_contra! h
    linarith [ratio_monotone (sub_nonneg.mpr hp2) h, ratio_two p]
  have hc : ratio p + ratio (2-p) - 1 ≤ 2-p-q := by
    linarith [contraction hle]
  have hd : (1+3*p^2)*(1+3*(2-p)^2) ≤ 16 := by
    have hs : (p-1)^2 ≤ 1 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg (p-1))
      (show 0 ≤ 12-9*(p-1)^2 by linarith)]
  calc
    _ = (ratio p + ratio (2-p) - 1) * ((1+3*p^2)*(1+3*(2-p)^2)) := by
      unfold ratio
      field_simp
      ring
    _ ≤ (2-p-q) * 16 := mul_le_mul hc hd (by positivity) (sub_nonneg.mpr hle)
    _ = _ := by ring

private lemma rootRatio {a c α : ℝ} (hα : 0 < α) (hs : 0 < a^3+c^3)
    (he : α^3+3*a^2*α = 2*(a^3+c^3)) :
    ratio (a/α) = a^3/(a^3+c^3) := by
  unfold ratio
  apply (div_eq_div_iff (by positivity) hs.ne').mpr
  field_simp
  linear_combination -a^3 * he

theorem ratio_quartic {a c α β : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hα : 0 < α) (hβ : 0 < β)
    (ea : α^3+3*a^2*α = 2*(a^3+c^3))
    (ec : β^3+3*c^2*β = 2*(a^3+c^3)) :
    3*(a/α-1)^4 ≤ 16*(2-a/α-c/β) := by
  have hs : 0 < a^3+c^3 := by
    linarith [show 0 < α^3+3*a^2*α by positivity]
  apply gap (by positivity) (by positivity)
  rw [rootRatio hα hs ea, rootRatio (a:=c) (c:=a) hβ (by linarith) (by linarith),
      add_comm (c^3) (a^3), ← add_div, div_self hs.ne']

/-- A symmetric quartic bonus per active occurrence, zero on a zero star. -/
def bonus (a b : ℝ) : ℝ :=
  (|a-b| / max a b)^4 / (432 * max a b)

private lemma closeRoot {a b α U g H : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hα : 0 < α) (hu : 0 < U)
    (hau : a ≤ U) (hbu : b ≤ U)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (heg : g*U = |a-b|)
    (hh : 2*H = α^3+3*a^2*α+2*b^3)
    (hp : |a/α-1| ≤ 2*g/5) :
    g^4/(432*U) ≤ 1/α - 3*(a^2+b^2)/(2*H) := by
  have hH : 0 < H := by
    linarith [show 0 < α^3+3*a^2*α+2*b^3 by positivity]
  have hal : α ≤ 5*U/3 := by
    have hlo : 3/5 ≤ a/α := by linarith [(abs_le.mp hp).1]
    linarith [(le_div_iff₀ hα).mp hlo]
  have hdiff : |a-α| ≤ 2*g*U/3 := by
    rw [show a-α = (a/α-1)*α by field_simp, abs_mul, abs_of_pos hα]
    calc
      _ ≤ (2*g/5)*(5*U/3) := by gcongr
      _ = _ := by ring
  have hd : g*U/3 ≤ |b-α| := by
    have h := abs_sub_le a α b
    rw [abs_sub_comm α b] at h
    linarith
  have hsq : g^4 * U^2 ≤ 9*(b-α)^2 := by
    have h4 : g^4 ≤ g^2 := pow_le_pow_of_le_one hg hg1 (by decide)
    have h2 := pow_le_pow_left₀ (show 0 ≤ g*U/3 by positivity) hd 2
    rw [sq_abs] at h2
    nlinarith only [h2, mul_le_mul_of_nonneg_right h4 (sq_nonneg U)]
  have hh6 : H ≤ 6*U^3 := by
    have hi : 3*a^2*α ≤ 3*U^2*(5*U/3) := by gcongr
    nlinarith only [hh,hi,pow_le_pow_left₀ hα.le hal 3,
      pow_le_pow_left₀ hb hbu 3, pow_pos hu 3]
  calc
    _ ≤ (b-α)^2/(2*H) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hh6 (pow_nonneg hg 4),
        mul_le_mul_of_nonneg_right hsq hu.le,
        mul_nonneg (sq_nonneg (b-α)) hu.le]
    _ ≤ (b-α)^2*(2*b+α)/(2*H*α) := by
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg (b-α)) hb]
    _ = _ := by
      field_simp
      linear_combination -hh

theorem scalar_bonus {a b c α β : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hα : 0 < α) (hβ : 0 < β)
    (ea : α^3+3*a^2*α = 2*(a^3+c^3))
    (ec : β^3+3*c^2*β = 2*(a^3+c^3)) :
    bonus a b ≤ (2-a/α-c/β)/(2*a) +
        (1/α - 3*(a^2+b^2)/(2*(a^3+c^3+b^3))) := by
  have hq := ratio_quartic ha.le hc hα hβ ea ec
  have hsl : 0 ≤ 2-a/α-c/β := by linarith [show 0 ≤ (a/α-1)^4 by positivity]
  have hH : 0 < a^3+c^3+b^3 := by positivity
  let U := max a b
  let g := |a-b|/U
  have hau : a ≤ U := le_max_left _ _
  have hbu : b ≤ U := le_max_right _ _
  have hu := ha.trans_le hau
  have hg : 0 ≤ g := div_nonneg (abs_nonneg _) hu.le
  have hg1 : g ≤ 1 := (div_le_iff₀ hu).mpr (abs_le.mpr ⟨by linarith,by linarith⟩)
  change g^4 / (432*U) ≤ _
  rcases le_total |a/α-1| (2*g/5) with h|h
  · apply le_add_of_nonneg_of_le (by positivity)
    exact closeRoot ha hb hα hu hau hbu hg hg1 (div_mul_cancel₀ _ hu.ne') (by linarith) h
  · have hterm : 0 ≤ 1/α - 3*(a^2+b^2)/(2*(a^3+c^3+b^3)) := by
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ (by positivity) hα]
      nlinarith only [ea,mul_nonneg (sq_nonneg (b-α)) (show 0 ≤ 2*b+α by positivity)]
    apply le_add_of_le_of_nonneg _ hterm
    have h4 := pow_le_pow_left₀ (show 0 ≤ 2*g/5 by positivity) h 4
    rw [Even.pow_abs (show Even 4 from ⟨2, rfl⟩)] at h4
    have hk : g^4 ≤ 216*(2-a/α-c/β) := by linarith only [h4,hq,hsl]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hk ha.le,
      mul_le_mul_of_nonneg_left hau hsl]

private def rate (a c α β : ℝ) := 1/α + (2-a/α-c/β)/(2*a)

private lemma budget {a c α β : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hα : 0 < α) (hβ : 0 < β)
    (ea : α^3+3*a^2*α = 2*(a^3+c^3))
    (ec : β^3+3*c^2*β = 2*(a^3+c^3)) :
    0 ≤ rate a c α β ∧ 0 ≤ rate c a β α ∧
    a * rate a c α β + c * rate c a β α ≤ 2 := by
  have h := ratio_quartic ha hc hα hβ ea ec
  have h1 : 0 ≤ 2-a/α-c/β := by linarith [show 0 ≤ (a/α-1)^4 by positivity]
  have h2 : 0 ≤ 2-c/β-a/α := by linarith
  have aux (u v r s : ℝ) (hu : 0 ≤ u) (h : 0 ≤ 2-u/r-v/s) :
      u*rate u v r s ≤ u/r+(2-u/r-v/s)/2 := by
    unfold rate
    rcases hu.eq_or_lt with he|he
    · subst u; simp at h ⊢; linarith
    · field_simp
      linarith
  refine ⟨by unfold rate; positivity, by unfold rate; positivity, ?_⟩
  linarith only [aux a c α β ha h1, aux c a β α hc h2]

def cost (a b : ℝ) :=
  3/2 * (a^2+b^2) + bonus a b * (max a b)^3

private lemma cost_symm (a b : ℝ) : cost a b = cost b a := by
  unfold cost bonus
  rw [abs_sub_comm, max_comm, add_comm (a^2)]

private lemma unit_cost {a b c α β : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hα : 0 < α) (hβ : 0 < β)
    (ea : α^3+3*a^2*α = 2*(a^3+c^3))
    (ec : β^3+3*c^2*β = 2*(a^3+c^3)) :
    cost a b ≤ rate a c α β * (a^3+c^3+b^3) := by
  have hs := scalar_bonus ha hb hc hα hβ ea ec
  have hH : 0 < a^3+c^3+b^3 := by positivity
  have hu : (max a b)^3 ≤ a^3+c^3+b^3 := by
    rcases le_total a b with h|h
    · rw [max_eq_right h]; linarith [pow_pos ha 3,pow_nonneg hc 3]
    · rw [max_eq_left h]; linarith [pow_nonneg hb 3,pow_nonneg hc 3]
  have hn : 0 ≤ bonus a b := by unfold bonus; positivity
  have hdiv : 3*(a^2+b^2)/(2*(a^3+c^3+b^3)) ≤ rate a c α β - bonus a b := by
    unfold rate; linarith only [hs]
  unfold cost
  linarith only [(div_le_iff₀ (by positivity : 0 < 2*(a^3+c^3+b^3))).mp hdiv,
    mul_le_mul_of_nonneg_left hu hn]

private lemma rates {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : 0 < a+c) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ a*r+c*s ≤ 2 ∧
      ∀ b : ℝ, 0 ≤ b → (0 < a → cost a b ≤ r*(a^3+c^3+b^3)) ∧
        (0 < c → cost b c ≤ s*(a^3+c^3+b^3)) := by
  have hk : 0 < 2*(a^3+c^3) := by
    rcases ha.eq_or_lt with h|h
    · have : 0 < c := by linarith
      positivity
    · positivity
  obtain ⟨α,hα,ea⟩ := cubicRoot a _ hk
  obtain ⟨β,hβ,ec⟩ := cubicRoot c _ hk
  obtain ⟨hr,ht,h⟩ := budget ha hc hα hβ ea ec
  refine ⟨_,_,hr,ht,h,fun b hb => ⟨fun hp => unit_cost hp hb hc hα hβ ea ec, ?_⟩⟩
  intro hp
  rw [cost_symm, add_comm (a^3)]
  exact unit_cost hp hb ha hβ hα (by linarith) (by linarith)

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

def localCost (x : E → ℝ) (e : E) :=
  x e * cost (G.tailSum x (G.tail e)) (G.tailSum x (G.head e))

def weight (x : E → ℝ) (t : T) :=
  (∑ i, localCost G x (G.edge t i)) / G.cubeSum (G.tailSum x) t

private lemma loc_nn {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (e : E) :
    0 ≤ localCost G x e := by
  have ha := G.tailSum_nonneg hx (G.tail e)
  have hb := G.tailSum_nonneg hx (G.head e)
  unfold localCost cost bonus
  exact mul_nonneg (hx e) (by positivity)

private lemma weight_nn {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (t : T) :
    0 ≤ weight G x t :=
  div_nonneg (sum_nonneg fun _ _ => loc_nn G hx _)
    (sum_nonneg fun _ _ => pow_nonneg (G.tailSum_nonneg hx _) _)

private lemma cancel {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (t : T) :
    weight G x t * G.cubeSum (G.tailSum x) t = ∑ i, localCost G x (G.edge t i) := by
  unfold weight
  by_cases h : G.cubeSum (G.tailSum x) t = 0
  · rw [h, mul_zero]
    symm
    apply sum_eq_zero
    intro i _
    have hh : G.tailSum x (G.vertex t i)^3 ≤ G.cubeSum (G.tailSum x) t :=
      single_le_sum (fun j _ => pow_nonneg (G.tailSum_nonneg hx _) _) (mem_univ i)
    have hz := G.tailSum_ge hx (G.edge t i)
    rw [G.tail_edge] at hz
    have hi : x (G.edge t i) = 0 := by
      by_contra hne
      exact (not_lt_of_ge (hh.trans_eq h)) (pow_pos ((lt_of_le_of_ne (hx _) (Ne.symm hne)).trans_le hz) 3)
    simp [localCost,hi]
  · exact div_mul_cancel₀ _ h

private lemma twoArms {a b c u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hua : u ≤ a) (hvc : v ≤ c)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h1 : 0 < a → cost a b ≤ r*(a^3+c^3+b^3))
    (h2 : 0 < c → cost b c ≤ s*(a^3+c^3+b^3)) :
    (u*cost a b + v*cost b c)/(a^3+c^3+b^3) ≤ u*r+v*s := by
  have hU : u*cost a b ≤ u*(r*(a^3+c^3+b^3)) := by
    rcases hu.eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (h1 (h.trans_le hua)) hu
  have hV : v*cost b c ≤ v*(s*(a^3+c^3+b^3)) := by
    rcases hv.eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (h2 (h.trans_le hvc)) hv
  rcases (show 0 ≤ a^3+c^3+b^3 by positivity).eq_or_lt with h|h
  · rw [← h,div_zero]; positivity
  apply (div_le_iff₀ h).mpr
  linarith only [hU,hV]

/-- The augmented triangle weight preserves the capacity of every inactive arc. -/
theorem zero_load {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hc : G.Circulation x) (e : E) (he : x e = 0) :
    G.edgeLoad (weight G x) e ≤ 2 := by
  let d := G.tailSum x
  let a := d (G.head e)
  let c := d (G.tail e)
  have hd : ∀ v, 0 ≤ d v := G.tailSum_nonneg hx
  let i (p : G.Occ e) := G.edge p.val.1 (p.val.2+1)
  let j (p : G.Occ e) := G.edge p.val.1 (p.val.2+2)
  let z (p : G.Occ e) := G.vertex p.val.1 (p.val.2+2)
  have hi (p : G.Occ e) : G.tail (i p) = G.head e := by
    unfold i; rw [G.tail_edge, ← G.head_edge, p.property]
  have hj (p : G.Occ e) : G.head (j p) = G.tail e := by
    unfold j; rw [G.next_head,p.property]
  have hiz (p : G.Occ e) : G.head (i p) = z p := by
    unfold i z; rw [G.head_edge,show ∀ k : Fin 3, k+1+1=k+2 by decide]
  have hjz (p : G.Occ e) : G.tail (j p) = z p := G.tail_edge _ _
  have iz : Function.Injective z := fun p q h =>
    Subtype.ext (G.completionUnique e p.property q.property h)
  have injI : Function.Injective i := fun p q h =>
    iz ((hiz p).symm.trans ((congrArg G.head h).trans (hiz q)))
  have injJ : Function.Injective j := fun p q h =>
    iz ((hjz p).symm.trans ((congrArg G.tail h).trans (hjz q)))
  have hA : ∑ p, x (i p) ≤ a := by
    have h := DirectedTriangles.sum_injected_le i injI
      (fun f => if G.tail f = G.head e then x f else 0)
      (fun f => by split; exact hx _; exact le_rfl)
    simpa only [hi, ite_true, a, d, DirectedTriangles.tailSum] using! h
  have hC : ∑ p, x (j p) ≤ c := by
    have h := DirectedTriangles.sum_injected_le j injJ
      (fun f => if G.head f = G.tail e then x f else 0)
      (fun f => by split; exact hx _; exact le_rfl)
    unfold c d
    rw [hc (G.tail e)]
    simpa only [hj, ite_true, DirectedTriangles.headSum] using! h
  have form (p : G.Occ e) : weight G x p.val.1 =
      (x (i p)*cost a (d (z p))+x (j p)*cost (d (z p)) c) /
        (a^3+c^3+d (z p)^3) := by
    unfold weight DirectedTriangles.cubeSum
    rw [DirectedTriangles.rotate_three _ p.val.2, DirectedTriangles.rotate_three _ p.val.2]
    have hv : G.vertex p.val.1 p.val.2 = G.tail e := by rw [← G.tail_edge,p.property]
    have hw : G.vertex p.val.1 (p.val.2+1) = G.head e := by rw [← G.head_edge,p.property]
    rw [p.property,hv,hw]
    change (localCost G x e + localCost G x (i p) + localCost G x (j p)) /
      (c^3+a^3+d (z p)^3) = _
    simp only [localCost,he,zero_mul,zero_add,hi,hiz,hj,hjz]
    rw [add_comm (c^3) (a^3)]
  rw [G.edgeLoad_occ]
  have ha : 0 ≤ a := hd _
  have hcn : 0 ≤ c := hd _
  have hu (p : G.Occ e) : x (i p) ≤ a :=
    le_trans (single_le_sum (fun q _ => hx (i q)) (mem_univ p)) hA
  have hv (p : G.Occ e) : x (j p) ≤ c :=
    le_trans (single_le_sum (fun q _ => hx (j q)) (mem_univ p)) hC
  rcases (add_nonneg ha hcn).eq_or_lt with h|h
  · have hz (p : G.Occ e) : weight G x p.val.1 = 0 := by
      have h1 : x (i p) = 0 := by linarith [hu p, hx (i p)]
      have h2 : x (j p) = 0 := by linarith [hv p, hx (j p)]
      simp [form p,h1,h2]
    simp [hz]
  obtain ⟨r,s,hr,hs,hcap,hab⟩ := rates ha hcn h
  calc
    _ ≤ ∑ p : G.Occ e, (x (i p)*r+x (j p)*s) := by
      apply sum_le_sum
      intro p _
      rw [form p]
      exact twoArms ha (hd _) hcn (hx _) (hx _) (hu p) (hv p) hr hs
        (hab _ (hd _)).1 (hab _ (hd _)).2
    _ ≤ 2 := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_right hA hr)
        (mul_le_mul_of_nonneg_right hC hs)).trans hcap

/-- Unnormalized numerator YZ, with all zero arcs contributing zero. -/
def defect (a b : ℝ) :=
  (max a b)^2 * (|a-b|/max a b)^4

def activeSum (x : E → ℝ) :=
  ∑ e, x e * defect (G.tailSum x (G.tail e)) (G.tailSum x (G.head e))

private lemma cost_eq (a b : ℝ) :
    cost a b = 3/2*(a^2+b^2)+defect a b/432 := by
  unfold cost bonus defect
  by_cases h : max a b = 0
  · simp [h]
  · field_simp

private lemma arc_estimate {a b Q D F n σ : ℝ}
    (hQ : n/2 ≤ Q) (hD : 2*D+σ*n ≤ 3*Q) (hF : 2*F+σ*n ≤ 3*Q) :
    D*a^2 + F*b^2 + σ*n/2*(a^2+b^2) + n/864 * defect a b ≤ cost a b * Q := by
  rw [cost_eq a b]
  have hn : 0 ≤ defect a b := by unfold defect; positivity
  linarith only [mul_le_mul_of_nonneg_right hD (sq_nonneg a),
    mul_le_mul_of_nonneg_right hF (sq_nonneg b),mul_le_mul_of_nonneg_right hQ hn]

/-- The two incidence sums give the sharpened penalty before optimization. -/
theorem accumulate {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hc : G.Circulation x) {n σ : ℝ}
    (hQ : ∀ e, n/2 ≤ G.edgeLoad (fun _ => 1) e)
    (ht : ∀ e, 2*G.tailSum (fun _ => 1) (G.tail e)+σ*n ≤ 3*G.edgeLoad (fun _ => 1) e)
    (hh : ∀ e, 2*G.tailSum (fun _ => 1) (G.head e)+σ*n ≤ 3*G.edgeLoad (fun _ => 1) e) :
    let d := G.tailSum x
    (∑ v, d v^3 * (2*G.tailSum (fun _ => 1) v)) +
      σ*n*(∑ v, d v^3) + n/864 * activeSum G x ≤
      ∑ v, d v^3 * G.vertexLoad (weight G x) v := by
  intro d
  let D := G.tailSum (fun _ => 1)
  have count : (∑ v, d v^3 * G.vertexLoad (weight G x) v) =
      ∑ e, localCost G x e * G.edgeLoad (fun _ => 1) e := by
    rw [G.finish_vertexLoad, G.finish_edgeLoad]
    apply sum_congr rfl
    intro t _
    rw [one_mul]
    exact cancel G hx t
  have convertSum (f : V → ℝ) :
      (∑ v, d v^3 * (2*f v)) =
      ∑ e, x e * (f (G.tail e)*d (G.tail e)^2 + f (G.head e)*d (G.head e)^2) := by
    simp_rw [mul_add, sum_add_distrib]
    rw [← G.sum_tail x (fun v => f v*d v^2), ← G.sum_head x (fun v => f v*d v^2),
        ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [← hc v]
    change d v^3*(2*f v) = d v*(f v*d v^2)+d v*(f v*d v^2)
    ring
  have base := convertSum D
  have lin : σ*n*(∑ v, d v^3) =
      ∑ e, x e * (σ*n/2*d (G.tail e)^2 + σ*n/2*d (G.head e)^2) := by
    rw [← convertSum (fun _ => σ*n/2), Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [count, base, lin, ← sum_add_distrib]
  unfold activeSum
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h := arc_estimate (a := d (G.tail e)) (b := d (G.head e)) (hQ e) (ht e) (hh e)
  unfold d at h
  unfold localCost
  dsimp [D,d]
  linarith only [mul_le_mul_of_nonneg_left h (hx e)]

/-- Directed normalization of the quartic estimate (3). The dual price
    is -c. Here n is the local scale and need not equal the number of
    vertices of the lift. No division by the total cubic mass is needed. -/
theorem quartic_dual (bal : G.Circulation (fun _ => 1)) {n σ : ℝ}
    (hQ : ∀ e, n/2 ≤ G.edgeLoad (fun _ => 1) e)
    (ht : ∀ e, 2*G.tailSum (fun _ => 1) (G.tail e)+σ*n ≤ 3*G.edgeLoad (fun _ => 1) e)
    (hh : ∀ e, 2*G.tailSum (fun _ => 1) (G.head e)+σ*n ≤ 3*G.edgeLoad (fun _ => 1) e)
    (c : E → ℝ) (htri : ∀ t, (∑ i, c (G.edge t i)) ≤ 0) :
    ∃ x : E → ℝ, (∀ e, 0 ≤ x e) ∧ G.Circulation x ∧
      (∀ y, (∀ e, 0 ≤ y e) → G.Circulation y → G.potential c y ≤ G.potential c x) ∧
      n/2 * (σ * (∑ v, G.tailSum x v ^ 3) + activeSum G x / 864) ≤ -(∑ e, c e) := by
  obtain ⟨x,hx,hcirc,hmax⟩ := G.potential_max c
  refine ⟨x,hx,hcirc,hmax,?_⟩
  let w := weight G x
  let r : E → ℝ := fun e => 2 - G.edgeLoad w e
  let D := G.tailSum (fun _ => 1)
  have hd (v : V) : G.tailSum r v = 2 * D v - G.vertexLoad w v := by
    unfold r
    rw [G.tail_sub (fun _ => 2) (G.edgeLoad w), G.tail_edgeLoad]
    congr 1
    simp only [D,DirectedTriangles.tailSum,Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    split <;> norm_num
  have hc (v : V) : G.headSum r v = 2 * D v - G.vertexLoad w v := by
    unfold r
    rw [G.head_sub (fun _ => 2) (G.edgeLoad w), G.head_edgeLoad]
    congr 1
    unfold D
    rw [bal v]
    simp only [DirectedTriangles.headSum,Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    split <;> norm_num
  have hr : ∀ e, x e = 0 → 0 ≤ r e :=
    fun e he => sub_nonneg.mpr (zero_load G hx hcirc e he)
  have opt := derivative_nonpos_of_eventually (G.potential_derivative c x r) (by
    filter_upwards [eventually_nonneg_step hx hr] with s hs
    simp only [zero_mul,add_zero]
    apply hmax _ hs
    intro v
    rw [G.tail_add_smul,G.head_add_smul,hcirc v,hd v,hc v])
  have hload : (∑ e, c e * G.edgeLoad w e) ≤ 0 := by
    rw [G.finish_edgeLoad]
    exact sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (weight_nn G hx _) (htri t)
  have lin : (∑ e, c e * r e) = 2*(∑ e, c e) - ∑ e, c e * G.edgeLoad w e := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by unfold r; ring)
  have penalty := accumulate G hx hcirc hQ ht hh
  dsimp only at penalty
  change (∑ e, c e * r e) - (∑ v, G.tailSum x v ^ 3 * G.tailSum r v) ≤ 0 at opt
  rw [lin] at opt
  simp only [hd, D, mul_sub, sum_sub_distrib] at opt
  unfold w at hload opt
  linarith only [penalty,opt,hload]

end O6

#print axioms O6.ratio_quartic
#print axioms O6.scalar_bonus
#print axioms O6.zero_load
#print axioms O6.accumulate
#print axioms O6.quartic_dual

namespace O6
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

theorem activeSum_eq_filter {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    activeSum G x =
      ∑ e ∈ univ.filter (fun e => 0 < x e),
        x e * defect (G.tailSum x (G.tail e)) (G.tailSum x (G.head e)) := by
  unfold activeSum
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases he : 0 < x e
  · simp [he]
  · simp [le_antisymm (not_lt.mp he) (hx e)]

end O6
#print axioms O6.activeSum_eq_filter

-- FINAL-O6

