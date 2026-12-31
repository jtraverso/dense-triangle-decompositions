import Prescription
import Mathlib.Tactic

noncomputable section
namespace DLP.Extensions
open Finset Classical SimpleGraph TypedTriangle ComplexIncidence R10 Prescription Response LiuBridge
variable {V : Type} [Fintype V]

-- complete host

def skeleton (S : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ¬ (a ∈ S ∧ b ∈ S)
  symm := ⟨by rintro a b ⟨h,g⟩; exact ⟨h.symm,fun p => g p.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def host (S : Finset V) : Complex V where
  graph := skeleton S
  faces := univ.filter ((skeleton S).IsNClique 3)
  face_valid _ h := (mem_filter.mp h).2

lemma adj (S : Finset V) (a b : V) :
    (host S).graph.Adj a b ↔ a ≠ b ∧ ¬ (a ∈ S ∧ b ∈ S) := Iff.rfl

lemma link (S : Finset V) (a b : V) (hab : (host S).graph.Adj a b) (v : V) :
    v ∈ (host S).link a b ↔ (host S).graph.Adj a v ∧ (host S).graph.Adj b v := by
  rw [Complex.mem_link]
  change {a,b,v} ∈ univ.filter ((host S).graph.IsNClique 3) ↔ _
  simp [is3Clique_triple_iff,hab]

lemma full_link (S : Finset V) (a b : V) (hab : (host S).graph.Adj a b)
    (ha : a ∉ S) (hb : b ∉ S) :
    (host S).link a b = univ \ {a,b} := by
  ext v
  simp [link S a b hab,adj,ha,hb,ne_comm]

lemma row (S : Finset V) (a b : V) (hab : (host S).graph.Adj a b)
    (w : Face (host S) → ℝ) (g : V → ℝ)
    (h : ∀ v (hv : v ∈ (host S).link a b), w (extensionFace (host S) a b v hv) = g v) :
    (∑ t, unorderedMatrix (host S) ⟨s(a,b),mem_edgeFinset.mpr hab⟩ t*w t) =
      ∑ v ∈ (host S).link a b, g v := by
  rw [sum_physical_link _ a b hab,← sum_attach _ g]
  exact sum_congr rfl fun v _ => h _ v.property

lemma optimal {C : Complex V} {w : Face C → ℝ} (hw : ∀ t, 0 < w t)
    (hl : UnitLoad C w) (q : Sym2 V → ℝ)
    (hq : ∀ t : Face C, (∑ e ∈ triEdges t.val,q e) = Real.log (w t)) :
    Optimum C w := by
  refine ⟨hl,hw,?_⟩
  intro y hy hyl
  have h := (price_sum hyl q).trans (price_sum hl q).symm
  simp only [hq] at h
  have hterm (t) : y t * Real.log (w t) + y t - w t ≤ y t * Real.log (y t) := by
    rcases (hy t).eq_or_lt with e|e
    · rw [← e]; simp [le_of_lt (hw t)]
    · have g := generalizedKL_nonneg e (hw t)
      rw [generalizedKL,Real.log_div e.ne' (hw t).ne'] at g
      linarith
  have g := sum_le_sum (s:=univ) fun t _ => hterm t
  rw [sum_sub_distrib,sum_add_distrib,h,mass_blocks hl,mass_blocks hyl] at g
  unfold entropy
  linarith

def weights (S : Finset V) (x y : ℝ) (t : Face (host S)) :=
  if ∃ v ∈ t.val, v ∈ S then x else y

lemma two_prices (S : Finset V) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hl : UnitLoad (host S) (weights S x y)) : Optimum (host S) (weights S x y) := by
  let q (e : Sym2 V) := Real.log y/3 +
    if ∃ v ∈ e.toFinset, v ∈ S then (Real.log x-Real.log y)/2 else 0
  apply optimal (fun t => by unfold weights; split <;> assumption) hl q
  intro t
  rcases t with ⟨t,ht⟩
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp ((host S).face_valid _ ht).card_eq
  have h : (host S).Tri a b c := ht
  obtain ⟨hab,hac,hbc⟩ := (host S).tri_adj h
  rw [← face_pull]
  unfold pull
  rw [face_potential_sum _ _ h]
  simp only [physicalPotential,dite_eq_left hab,dite_eq_left hac,dite_eq_left hbc]
  simp only [adj] at hab hac hbc
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    simp [q,weights,ha,hb,hc] at * <;> ring

lemma base_optimum (hn : 5 ≤ (Fintype.card V : ℝ)) :
    Optimum (host (∅ : Finset V)) (fun _ => 1/((Fintype.card V : ℝ)-2)) := by
  let k := 1/((Fintype.card V : ℝ)-2)
  have hk : 0 < k := one_div_pos.mpr (by linarith)
  suffices h : Optimum (host (∅ : Finset V)) (weights ∅ k k) by
    rw [show weights (∅ : Finset V) k k = fun _ => k by funext t; simp [weights]] at h
    exact h
  apply two_prices _ k k hk hk
  rintro ⟨e,he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have ha : (host (∅ : Finset V)).graph.Adj a b := mem_edgeFinset.mp he
    rw [row _ a b ha _ (fun _ => k) (by intros; simp [weights]),
      full_link _ a b ha (by simp) (by simp),sum_const,nsmul_eq_mul,
      card_sdiff_of_subset (subset_univ _),card_pair ha.ne,card_univ,
      Nat.cast_sub (by exact_mod_cast (show (2:ℝ) ≤ Fintype.card V by linarith)),Nat.cast_ofNat]
    unfold k
    field_simp [show (Fintype.card V : ℝ)-2 ≠ 0 by linarith]

-- prescribed triangle

lemma triangle_response (S : Finset V) (hS : S.card = 3)
    (hn : 8 ≤ (Fintype.card V : ℝ)) :
    let n := (Fintype.card V : ℝ)
    let x := 1/(n-4)
    let y := (n-7)/((n-4)*(n-5))
    Optimum (host S) (weights S x y) ∧
      (n-2)*x-1 = 2/(n-4) ∧ (n-2)*y-1 = -6/((n-4)*(n-5)) := by
  let n := (Fintype.card V : ℝ)
  have h8 : 8 ≤ n := hn
  have h4 : 0 < n-4 := by linarith
  have h5 : 0 < n-5 := by linarith
  let x := 1/(n-4)
  let y := (n-7)/((n-4)*(n-5))
  change Optimum (host S) (weights S x y) ∧ (n-2)*x-1 = _ ∧ (n-2)*y-1 = _
  refine ⟨two_prices S x y (by unfold x; positivity)
    (div_pos (by linarith) (by positivity)) ?_,by unfold x n at *; field_simp; ring,
    by unfold y n at *; field_simp; ring⟩
  rintro ⟨e,he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have ha : (host S).graph.Adj a b := mem_edgeFinset.mp he
    have hab := (adj S a b).mp ha
    by_cases hh : a ∈ S ∨ b ∈ S
    · have hc : ((host S).link a b).card = Fintype.card V - 4 := by
        have hl : (host S).link a b = univ \ (insert a (insert b S)) := by
          ext v
          rw [link S a b ha,adj,adj]
          simp only [mem_sdiff,mem_univ,mem_insert]
          grind
        rw [hl,card_sdiff_of_subset (subset_univ _),card_univ]
        rcases hh with h|h
        · have hb : b ∉ S := fun g => hab.2 ⟨h,g⟩
          rw [insert_eq_of_mem (mem_insert_of_mem h),card_insert_of_notMem hb,hS]
        · have h' : a ∉ S := fun g => hab.2 ⟨g,h⟩
          rw [insert_eq_of_mem h,card_insert_of_notMem h',hS]
      have heq (v) (hv : v ∈ (host S).link a b) :
          weights S x y (extensionFace _ a b v hv) = x := by
        rcases hh with h|h <;> simp [weights,extensionFace,h]
      rw [row _ a b ha _ (fun _ => x) heq,sum_const,nsmul_eq_mul,hc,
        Nat.cast_sub (by exact_mod_cast (show (4:ℝ) ≤ Fintype.card V by linarith)),Nat.cast_ofNat]
      change (n-4)*x = 1
      unfold x
      field_simp
    · push Not at hh
      let L := (host S).link a b
      have sub : S ⊆ (host S).link a b := by
        rw [full_link _ _ _ ha hh.1 hh.2]
        intro v hv
        simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton]
        grind
      have card : (L.card : ℝ) = n-2 := by
        unfold L
        rw [full_link _ _ _ ha hh.1 hh.2,card_sdiff_of_subset (subset_univ _),
          card_pair ha.ne,card_univ,Nat.cast_sub (by exact_mod_cast
            (show (2:ℝ) ≤ Fintype.card V by linarith)),Nat.cast_ofNat]
      have heq (v) (hv : v ∈ (host S).link a b) :
          weights S x y (extensionFace _ a b v hv) = (if v ∈ S then x else y) := by
        simp [weights,extensionFace,hh.1,hh.2]
      rw [row _ a b ha _ (fun v => if v ∈ S then x else y) heq]
      have split (v : V) : (if v ∈ S then x else y) = (if v ∈ S then x-y else 0)+y := by
        split <;> ring
      simp only [split,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
        inter_eq_right.mpr sub,sum_const,nsmul_eq_mul,hS,Nat.cast_ofNat]
      rw [card]
      unfold x y
      field_simp
      ring

-- inverse

abbrev K (V : Type) [Fintype V] := host (∅ : Finset V)
abbrev Pair (V : Type) [Fintype V] := UnorderedEdge (K V)
def mark (f : Pair V) (a : V) : ℝ := if a ∈ ends f then 1 else 0

def value (n A B : ℝ) :=
  (n-2)/(n-4)*(A*B-(A+B)/(2*n-6)+4/((2*n-6)*(3*n-6)))

def inverse (f i : Pair V) : ℝ :=
  let n : ℝ := Fintype.card V
  (n-2)/(n-4)*((if i=f then 1 else 0) -
    (∑ v ∈ ends i, mark f v)/(2*n-6)+4/((2*n-6)*(3*n-6)))

lemma pair_mark (f : Pair V) (a b : V) (he : s(a,b) ∈ (K V).graph.edgeFinset) :
    (if (⟨s(a,b),he⟩ : Pair V) = f then (1:ℝ) else 0) = mark f a*mark f b := by
  have hab : (K V).graph.Adj a b := mem_edgeFinset.mp he
  have h : (⟨s(a,b),he⟩ : Pair V) = f ↔ a ∈ ends f ∧ b ∈ ends f := by
    constructor
    · rintro rfl; simp [ends]
    · rintro ⟨x,y⟩
      apply ends_inj (K V)
      apply eq_of_subset_of_card_le _ (by rw [two,two])
      simp only [ends,Sym2.toFinset_mk_eq]
      exact insert_subset x (singleton_subset_iff.mpr y)
  simp only [h,mark]
  split_ifs <;> simp_all

lemma inv_pair (f : Pair V) (a b : V) (he : s(a,b) ∈ (K V).graph.edgeFinset) :
    inverse f ⟨s(a,b),he⟩ = value (Fintype.card V) (mark f a) (mark f b) := by
  have hab : (K V).graph.Adj a b := mem_edgeFinset.mp he
  simp only [inverse,pair_mark,ends,Sym2.toFinset_mk_eq,sum_pair hab.ne,value]

lemma arithmetic {n A B : ℝ} (hn : 5 ≤ n) (ha : A^2=A) (hb : B^2=B) :
    1/(n-2)*((n-2)*(value n A B + value n A 0 + value n B 0) +
      ((n-2)/(n-4)*(A+B-2/(2*n-6)))*(2-(A+B))) = A*B := by
  have h₁ : 0 < n-2 := by linarith
  have h₂ : 0 < n-4 := by linarith
  have h₃ : 0 < 2*n-6 := by linarith
  have h₄ : 0 < 3*n-6 := by linarith
  unfold value
  simp only [div_eq_mul_inv,mul_inv_rev]
  generalize hu : (n-2)⁻¹ = u
  generalize hv : (n-4)⁻¹ = v
  generalize hw : (2*n-6)⁻¹ = w
  generalize hz : (3*n-6)⁻¹ = z
  have eu : (n-2)*u = 1 := by rw [← hu,mul_inv_cancel₀ h₁.ne']
  have ev : (n-4)*v = 1 := by rw [← hv,mul_inv_cancel₀ h₂.ne']
  have ew : (2*n-6)*w = 1 := by rw [← hw,mul_inv_cancel₀ h₃.ne']
  have ez : (3*n-6)*z = 1 := by rw [← hz,mul_inv_cancel₀ h₄.ne']
  calc
    _ = (n-2)*u*((n-4)*v*(A*B)+v*(4*w*((3*n-6)*z-1) -
        (A+B)*((2*n-6)*w-1) - (A^2-A) - (B^2-B))) := by ring
    _ = _ := by rw [eu,ev,ew,ez,ha,hb]; ring

lemma affine (n A B C : ℝ) :
    value n A B+value n A C+value n B C =
      (value n A B + value n A 0 + value n B 0) +
      ((n-2)/(n-4)*(A+B-2/(2*n-6)))*C := by
  unfold value
  ring

theorem inverse_column (hn : 5 ≤ (Fintype.card V : ℝ)) (f i : Pair V) :
    normal (K V) (fun _ => 1/((Fintype.card V : ℝ)-2)) (inverse f) i =
      if i=f then 1 else 0 := by
  let n := (Fintype.card V : ℝ)
  rcases i with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : (host (∅ : Finset V)).graph.Adj a b := mem_edgeFinset.mp he
    let A := mark f a
    let B := mark f b
    let g (v : V) := 1/(n-2)*((value n A B + value n A 0 + value n B 0) +
      ((n-2)/(n-4)*(A+B-2/(2*n-6)))*mark f v)
    have heq (v) (hv : v ∈ (K V).link a b) :
        1/(n-2)*pull (unorderedMatrix (K V)) (inverse f) (extensionFace _ a b v hv) = g v := by
      have h : (K V).Tri a b v := (K V).mem_link.mp hv
      obtain ⟨e₁,e₂,e₃⟩ := (K V).tri_adj h
      unfold pull extensionFace
      rw [face_potential_sum _ _ h]
      simp only [physicalPotential,dite_eq_left e₁,dite_eq_left e₂,dite_eq_left e₃,inv_pair]
      rw [affine]
    have hmark : ∑ v ∈ univ \ {a,b}, mark f v = 2-(A+B) := by
      have hm : ∑ v, mark f v = 2 := by
        simp only [mark,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,two]
        norm_num
      have hg := sum_sdiff (f:=mark f) (subset_univ ({a,b} : Finset V))
      rw [hm,sum_pair hab.ne] at hg
      exact eq_sub_of_add_eq hg
    have hsq (v : V) : mark f v ^ 2 = mark f v := by unfold mark; split <;> norm_num
    unfold normal push
    rw [row ∅ a b hab _ g heq,full_link ∅ a b hab (by simp) (by simp),pair_mark]
    unfold g
    rw [← mul_sum,sum_add_distrib,← mul_sum,hmark,sum_const,nsmul_eq_mul,
      card_sdiff_of_subset (subset_univ _),card_pair hab.ne,card_univ,
      Nat.cast_sub (by exact_mod_cast (show (2:ℝ) ≤ Fintype.card V by linarith)),Nat.cast_ofNat]
    exact arithmetic hn (hsq a) (hsq b)

/-- The column identities give the inverse of the actual weighted Gram matrix. -/

theorem inverse_formula (hn : 5 ≤ (Fintype.card V : ℝ)) :
    let M : Matrix (Pair V) (Pair V) ℝ := gram univ (unorderedMatrix (K V))
      (fun _ => 1/((Fintype.card V : ℝ)-2))
    M⁻¹ = Matrix.of (fun i f => inverse f i) := by
  intro M
  apply Matrix.inv_eq_right_inv
  ext i f
  rw [Matrix.mul_apply,Matrix.one_apply]
  have hh := congrFun (gram_act univ (unorderedMatrix (K V))
    (fun _ => 1/((Fintype.card V : ℝ)-2)) (inverse f)) i
  exact hh.trans (inverse_column hn f i)

-- normalized load bounds

/- Variable-load versions of the star estimates in MixedGibbs. Normalize by
n/2, so every row lies in [n/4,n]. The KL comparison only requires equality
between the seed and the optimum, edge by edge. -/
private theorem mixed_link (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (hregion : 4*d₁+3*d₂ ≤ 1)
    (u v : V) (huv : C.graph.Adj u v) :
    (1/2:ℝ)*C.order ≤ (C.link u v).card ∧
    (11/20:ℝ)*C.degree u ≤ (C.link u v).card := by
  have hi : C.degree u + C.degree v - C.order ≤ ((C.common u v).card : ℝ) :=
    card_inter_lower (C.nbrs u) (C.nbrs v)
  have he : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card :=
    by exact_mod_cast C.missing_card_add_link u v
  constructor <;> linarith only [hi,he,hC.degree u,hC.degree v,hC.missing u v huv,
    C.order_nonneg, Nat.cast_nonneg (α := ℝ) (C.missing u v).card,
    mul_le_mul_of_nonneg_right hregion C.order_nonneg]

theorem variable_physical_potential_le_of_star_bounds (C : Complex V) {d₁ d₂ : ℝ}
    (hC : C.Dense d₁ d₂) (_h₂ : 0 ≤ d₂)
    (hregion : 4*d₁+3*d₂ ≤ 1)
    (m : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hm : ∀ t, 0 < m t) (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t ≤ C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    (u v : V) (huv : C.graph.Adj u v) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hu : ∑ z ∈ C.nbrs u, |physicalPotential C p u z| ≤ C.order*s₁)
    (hv : ∑ z ∈ C.nbrs v, |physicalPotential C p v z| ≤ C.order*s₂) :
    physicalPotential C p u v ≤ Real.log 4+8*(s₁+s₂) := by

  let e : UnorderedEdge C := ⟨s(u,v),mem_edgeFinset.mpr huv⟩
  have hF := (mixed_link C hC hregion u v huv).1
  have hs (w : V) (hw : w ∈ C.link u v) :
      Real.exp (physicalPotential C p u v+physicalPotential C p u w+
        physicalPotential C p v w) = m (extensionFace C u v w hw) := by
    have ht : C.Tri u v w := C.mem_link.mp hw
    rw [← face_potential_sum C p ht,← hg,Real.exp_log (hm _)]
    rfl
  apply mixed_potential_le_log_four_of_endpoint_budgets (C.link u v)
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
      _ ≤ C.order := (sum_physical_link C u v huv m).symm.trans_le (hmLoad e)


theorem variable_physical_local_log_budget (C : Complex V) {d₁ d₂ K : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : 4*d₁+3*d₂ ≤ 1)
    (seed m : Face C → ℝ) (p : UnorderedEdge C → ℝ) (hK : 1 ≤ K)
    (hs : ∀ t, 1/K ≤ seed t ∧ seed t ≤ K) (hm : ∀ t, 0 < m t)
    (equal : ∀ e, ∑ t, unorderedMatrix C e t*seed t = ∑ t, unorderedMatrix C e t*m t)
    (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t ≤ C.order)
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
  have hmass (w : Face C → ℝ) (hw : ∀ e, ∑ t, unorderedMatrix C e t*w t ≤ C.order) :
      (∑ t : ↥S, w t.val) ≤ C.order^2/2 := by
    calc
      _ = ∑ t ∈ S, w t := by simpa only [attach_eq_univ] using (sum_attach S w)
      _ ≤ C.degree u*C.order/2 := by
        have h := star_mass_pairing C u w
        have g : (∑ e, incidentEdgeIndicator C u e*(∑ t, unorderedMatrix C e t*w t)) ≤
            C.degree u*C.order := by
          rw [← incident_indicator_sum C u,sum_mul]
          exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hw e)
            (by unfold incidentEdgeIndicator; split <;> norm_num)
        change (∑ t ∈ faceStar C u, w t) ≤ _
        linarith only [g,h]
      _ ≤ _ := hprod
  have hs' (v : V) : 0 ≤ s v := average_incident_potential_nonneg C p v
  have hstar (v : V) : (∑ a ∈ C.nbrs v, |physicalPotential C p v a|) ≤ C.order*s v := by
    dsimp [s,averageIncidentPotential]
    rw [mul_comm,div_mul_cancel₀ _ (C.order_pos v).ne']
  have hpu (a b : V) (hab : C.graph.Adj a b) :
      physicalPotential C p a b ≤ Real.log 4+8*(s a+s b) :=
    variable_physical_potential_le_of_star_bounds C hC h₂ hregion m p hm hmLoad hg a b hab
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
      hsPos hm equal
    change (∑ t ∈ S, generalizedKL (seed t) (m t)) ≤
      ∑ t ∈ S, generalizedKL (seed t) (q t) at h
    simpa only [← sum_attach S (fun t => generalizedKL (seed t) (m t)),
      ← sum_attach S (fun t => generalizedKL (seed t) (q t)),attach_eq_univ] using h
  have h := local_absolute_log_budget
    (fun t : ↥S => seed t.val) (fun t : ↥S => m t.val) (fun t : ↥S => q t.val) hK
    (fun t => hs t.val) (fun t => hm t.val) hq hsize (hmass seed fun e => (equal e).trans_le (hmLoad e)) (hmass m hmLoad) hlog hkl
  calc
    _ = ∑ t : ↥S, |Real.log (m t.val)| := by
      symm
      simpa only [attach_eq_univ] using sum_attach S (fun t => |Real.log (m t)|)
    _ ≤ _ := h


private theorem mixed_matrix_nonneg (C : Complex V) (e : UnorderedEdge C) (t : Face C) :
    0 ≤ unorderedMatrix C e t := by
  unfold unorderedMatrix
  split <;> norm_num

private theorem variable_gibbs_lower_potential_of_upper (C : Complex V) (m : Face C → ℝ)
    (p : UnorderedEdge C → ℝ) (hm : ∀ t, 0 < m t)
    (hload : ∀ e, C.order/4 ≤ ∑ t, unorderedMatrix C e t*m t)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    {U : ℝ} (hU : ∀ e, p e ≤ U) (u : V) (e : UnorderedEdge C) :
    -2*U-Real.log 4 ≤ p e := by
  let A := unorderedMatrix C
  let F := (univ : Finset (UnorderedEdge C)).erase e
  have hon (t : Face C) (ht : A e t = 1) : Real.log (m t) ≤ p e+2*U := by
    have hsumA : (∑ j ∈ F, A j t)+1 = 3 := by
      rw [← ht,sum_erase_add _ _ (mem_univ e)]
      exact unordered_column_sum C t
    have hrem : (∑ j ∈ F, A j t*p j) ≤ (∑ j ∈ F, A j t)*U := by
      rw [sum_mul]
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hU j) (mixed_matrix_nonneg C j t))
    have hdecomp : (∑ j ∈ F, A j t*p j)+p e = Real.log (m t) := by
      rw [← one_mul (p e),← ht,sum_erase_add _ _ (mem_univ e)]
      exact (hg t).symm
    have htwo : (∑ j ∈ F, A j t) = 2 := by linarith only [hsumA]
    rw [htwo] at hrem
    linarith only [hrem,hdecomp]
  have hrow : C.order/4 ≤ C.order*Real.exp (p e+2*U) := calc
    _ ≤ ∑ t, A e t*m t := hload e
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
  have h1 : 1/4 ≤ Real.exp (p e+2*U) :=
    (mul_le_mul_iff_of_pos_left (C.order_pos u)).mp (by linarith only [hrow])
  have hz := Real.log_le_log (by norm_num) h1
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_exp] at hz
  linarith only [hz]

theorem variable_physical_gibbs_uniform (C : Complex V) {d₁ d₂ K L : ℝ}
    (hC : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂)
    (hregion : 4*d₁+3*d₂ ≤ 1)
    (u₀ : V) (seed m : Face C → ℝ) (p : UnorderedEdge C → ℝ) (hK : 1 ≤ K)
    (hs : ∀ t, 1/K ≤ seed t ∧ seed t ≤ K) (hm : ∀ t, 0 < m t)
    (equal : ∀ e, ∑ t, unorderedMatrix C e t*seed t = ∑ t, unorderedMatrix C e t*m t)
    (hmLoad : ∀ e, ∑ t, unorderedMatrix C e t*m t ≤ C.order)
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e)
    (hlow : ∀ e, C.order/4 ≤ ∑ t, unorderedMatrix C e t*m t)
    (hbudget : (∑ e, |p e|) ≤ L*C.order^2) :
    (∀ e, -2*mixed_uniformPotentialBound K L-Real.log 4 ≤ p e ∧ p e ≤ mixed_uniformPotentialBound K L) ∧
    ∀ t, Real.exp (-6*mixed_uniformPotentialBound K L-3*Real.log 4) ≤ m t ∧
      m t ≤ Real.exp (3*mixed_uniformPotentialBound K L) := by
  let D := localLogBudgetFactor K L
  let S := 80*(D+L)
  let U := mixed_uniformPotentialBound K L
  have hUeq : U = Real.log 4+16*S := by
    dsimp only [U,mixed_uniformPotentialBound,S,D]
    ring
  let s := averageIncidentPotential C p
  have hK' : 0 ≤ K := by linarith
  have hlocal (u : V) : (∑ t ∈ faceStar C u, |Real.log (m t)|) ≤ D*C.order^2 := by
    have h := variable_physical_local_log_budget C hC h₂ hregion seed m p hK hs hm equal hmLoad hg u
    have hb := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 17*K*K by positivity)
    dsimp only [D,localLogBudgetFactor]
    nlinarith only [h,hb]
  have hAve (u : V) : s u ≤ S := by
    have h := mixed_incident_average_le_log_budget C hC h₂ hregion m p hg u
    change ((∑ a ∈ C.nbrs u, |physicalPotential C p u a|)/C.order) ≤ S
    apply (div_le_iff₀ (C.order_pos u)).mpr
    apply (mul_le_mul_iff_of_pos_left (C.order_pos u)).mp
    dsimp only [S]
    linarith only [h,hlocal u,hbudget,
      (show C.order*(80*(D+L)*C.order) = 80*(D*C.order^2+L*C.order^2) by ring).le]
  have hstar (u : V) : (∑ v ∈ C.nbrs u, |physicalPotential C p u v|) ≤ C.order*s u := by
    dsimp [s,averageIncidentPotential]
    rw [mul_comm,div_mul_cancel₀ _ (C.order_pos u).ne']
  have hup (e : UnorderedEdge C) : p e ≤ U := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ a b =>
      have hab : C.graph.Adj a b := mem_edgeFinset.mp hj
      have h := variable_physical_potential_le_of_star_bounds C hC h₂ hregion m p hm hmLoad hg a b hab
        (average_incident_potential_nonneg C p a) (average_incident_potential_nonneg C p b)
        (hstar a) (hstar b)
      rw [physicalPotential,dite_eq_left hab] at h
      change p ⟨s(a,b),hj⟩ ≤ U
      rw [hUeq]
      linarith only [h,hAve a,hAve b]
  have hlo := variable_gibbs_lower_potential_of_upper C m p hm hlow hg hup u₀
  refine ⟨fun e => ⟨hlo e,hup e⟩,fun t => ?_⟩
  have hl : (-2*U-Real.log 4)*3 ≤ Real.log (m t) := by
    rw [hg t,← unordered_column_sum C t, mul_sum]
    exact sum_le_sum (fun e _ => by
      rw [mul_comm (-2*U-Real.log 4)]
      exact mul_le_mul_of_nonneg_left (hlo e) (mixed_matrix_nonneg C e t))
  have hu : Real.log (m t) ≤ 3*U := by
    rw [hg t,← unordered_column_sum C t,sum_mul]
    exact sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (hup e) (mixed_matrix_nonneg C e t))
  constructor
  · have h := Real.exp_le_exp.mpr (show -6*U-3*Real.log 4 ≤ Real.log (m t) by linarith only [hl])
    simpa only [Real.exp_log (hm t)] using h
  · have h := Real.exp_le_exp.mpr hu
    simpa only [Real.exp_log (hm t)] using h

-- general maximizer

/-- Row scaling converts the prescribed loads to the unit fibre used by R10.
The compact box has side two since the scaled incidence coefficients need
not equal one. -/
lemma maximize {E T : Type} [Fintype E] [Fintype T] (B : Matrix E T ℝ)
    (hnn : ∀ e t, 0 ≤ B e t) (hunit : ∀ t, ∃ e, B e t = 1)
    (b : E → ℝ) (hb : ∀ e, 0 < b e ∧ b e ≤ 2)
    (seed : T → ℝ) (hseed : ∀ t, 0 < seed t) (hload : ∀ e, ∑ t, B e t*seed t = b e) :
    ∃ (x : T → ℝ) (p : E → ℝ), (∀ t, 0 < x t) ∧ (∀ e, ∑ t, B e t*x t = b e) ∧
      (∀ y : T → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, B e t*y t = b e) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      ∀ t, Real.log (x t)+1 = ∑ e, B e t*p e := by
  let A : Matrix E T ℝ := fun e t => B e t/b e
  have hA (e t) : 0 ≤ A e t := div_nonneg (hnn e t) (hb e).1.le
  have equiv (x : T → ℝ) : (∀ e, ∑ t, A e t*x t = 1) ↔ (∀ e, ∑ t, B e t*x t = b e) := by
    apply forall_congr'
    intro e
    simp only [A,div_mul_eq_mul_div,← sum_div,div_eq_iff (hb e).1.ne',one_mul]
  let P : Set (T → ℝ) := {x | (∀ t, 0 ≤ x t) ∧ ∀ e, ∑ t, A e t * x t = 1}
  have hclosed : IsClosed P := by
    have heq : P = (⋂ t : T, {x : T → ℝ | 0 ≤ x t}) ∩
        (⋂ e : E, {x : T → ℝ | ∑ t, A e t * x t = 1}) := by
      ext x
      simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [heq]
    apply IsClosed.inter <;> apply isClosed_iInter
    · intro t
      exact isClosed_le continuous_const (continuous_apply t)
    · intro e
      exact isClosed_eq (continuous_finsetSum _ fun t _ =>
        continuous_const.mul (continuous_apply t)) continuous_const
  have hbox : P ⊆ Set.Icc (0 : T → ℝ) (fun _ => 2) := by
    intro x hx
    refine ⟨hx.1, fun t => ?_⟩
    change x t ≤ (2 : ℝ)
    obtain ⟨e,he⟩ := hunit t
    have h := single_le_sum (f := fun s => A e s * x s)
      (fun s _ => mul_nonneg (hA e s) (hx.1 s)) (mem_univ t)
    rw [hx.2 e] at h
    have hh : x t / b e ≤ 1 := by simpa [A,he,one_div,inv_mul_eq_div] using h
    have hg := (div_le_iff₀ (hb e).1).mp hh
    linarith only [hg,(hb e).2]
  have hcompact : IsCompact P := isCompact_Icc.of_isClosed_subset hclosed hbox
  have hcont : Continuous (fun x : T → ℝ => ∑ t, Real.negMulLog (x t)) :=
    continuous_finsetSum _ fun t _ => Real.continuous_negMulLog.comp (continuous_apply t)
  obtain ⟨x,hx,hmax⟩ := hcompact.exists_isMaxOn ⟨seed,fun t => (hseed t).le,(equiv seed).mpr hload⟩ hcont.continuousOn
  have hm (y : T → ℝ) (hy : ∀ t, 0 ≤ y t) (hl : ∀ e, ∑ t, A e t*y t = 1) :=
    hmax (show y ∈ P from ⟨hy,hl⟩)
  have hp := entropy_maximizer_pos A x seed hx.1 hseed hx.2 ((equiv seed).mpr hload) hm
  obtain ⟨q,hq⟩ := entropy_maximizer_gibbs A x hp hx.2 hm
  refine ⟨x,fun e => q e/b e,hp,(equiv x).mp hx.2,
    fun y hy hl => hm y hy ((equiv y).mpr hl),?_⟩
  intro t
  rw [hq]
  exact sum_congr rfl fun e _ => by unfold A; ring

lemma total_bound (C : Complex V) (m : Face C → ℝ)
    (h : ∀ e, ∑ t, unorderedMatrix C e t*m t ≤ C.order) :
    ∑ t, m t ≤ C.order^3 := by
  have hsum := incidence_pairing (unorderedMatrix C) m (fun _ => 1)
  simp only [one_mul,mul_one,unordered_column_sum,← sum_mul] at hsum
  have g := sum_le_sum (s:=univ) fun e _ => h e
  rw [hsum,sum_const,card_univ,nsmul_eq_mul] at g
  nlinarith only [g,mul_le_mul_of_nonneg_right (unordered_edge_count_le_order_sq C)
    C.order_nonneg,pow_nonneg C.order_nonneg 3]

-- global demand bound

def dir (x : ℝ) : ℝ := if x < 0 then -1 else 1

/-- One signed displacement suffices. Relative entropy against its seed
bounds the entire potential budget without counting the faces. -/
lemma global_bound (C : Complex V) (m y : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    {K ε : ℝ} (hk : 1 ≤ K) (he : 0 < ε) (hn : 0 < C.order)
    (hm : ∀ t, 0 < m t) (hy : ∀ t, 0 < y t ∧ y t ≤ K)
    (hload' : ∀ e, ∑ t, unorderedMatrix C e t*y t ≤ C.order)
    (diff : ∀ e, (∑ t, unorderedMatrix C e t*y t) - (∑ t, unorderedMatrix C e t*m t)
      = C.order/2*ε*dir (p e))
    (hg : ∀ t, Real.log (m t) = ∑ e, unorderedMatrix C e t*p e) :
    ∑ e, |p e| ≤ (2*(K+1)/ε)*C.order^2 := by
  have h (t) : y t * Real.log (m t) - m t * Real.log (m t) ≤ K*y t + 1 := by
    have hy' := (hy t).1
    have g := generalizedKL_nonneg hy' (hm t)
    rw [generalizedKL,Real.log_div hy'.ne' (hm t).ne'] at g
    have g' := generalizedKL_nonneg (hm t) (show (0:ℝ)<1 by norm_num)
    rw [generalizedKL,div_one] at g'
    have hyl := mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos hy').trans (show y t-1 ≤ K by linarith [(hy t).2])) hy'.le
    linarith only [hyl,g,g',hy']
  have hcard : (Fintype.card (Face C) : ℝ) ≤ C.order^3 := by
    have h := total_bound C (fun _ => 1) (fun e => by
      simp only [mul_one]; exact unordered_row_sum C e)
    simpa using h
  have hs := sum_le_sum (s:=univ) (fun t _ => h t)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul,mul_one,hg] at hs
  rw [← incidence_pairing (unorderedMatrix C) y p,← incidence_pairing (unorderedMatrix C) m p,
    ← sum_sub_distrib] at hs
  have hterm (e) : p e*(∑ t, unorderedMatrix C e t*y t) -
      p e*(∑ t, unorderedMatrix C e t*m t) = C.order/2*ε*|p e| := by
    rw [← mul_sub,diff]
    unfold dir
    split
    · rw [abs_of_neg (by assumption)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  simp only [hterm,← mul_sum] at hs
  apply (mul_le_mul_iff_of_pos_left (show 0 < C.order/2*ε by positivity)).mp
  apply hs.trans
  have ht := total_bound C y hload'
  calc
    _ ≤ K*C.order^3+C.order^3 :=
      add_le_add (mul_le_mul_of_nonneg_left ht (by linarith)) hcard
    _ = _ := by field_simp

-- lift box

def budget (g r : ℝ) := 1+4/g+(g/2+(1+g/3)*(1+r)/(g/3))

lemma seed (C : Complex V) {d₁ d₂ σ r : ℝ} (hd : C.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (hs : 0 < σ) (hr : 0 ≤ r) (hn : 0 < C.order)
    (hreg : 4*d₁+3*d₂ ≤ 1-σ) (hh : r < LiuBridge.clippedRadius σ)
    (b : UnorderedEdge C → ℝ) (hb : ∀ e, |b e-1| ≤ r) :
    let k := budget (LiuBridge.clippedRadius σ-r) r
    ∃ w : Face C → ℝ, (∀ t, 1/k ≤ C.order/2*w t ∧ C.order/2*w t ≤ k) ∧
      ∀ e, ∑ t, unorderedMatrix C e t*w t = b e := by
  let g := LiuBridge.clippedRadius σ-r
  have hg : 0 < g := sub_pos.mpr hh
  have hpr (a v : V) (h : C.graph.Adj a v) : |prices b s(a,v)-1| ≤ r := by
    rw [prices,dite_eq_left (mem_edgeFinset.mpr h)]
    exact hb _
  obtain ⟨w,hw,hl⟩ := diffuse_box C hd h₁ hs.le hr hn hreg hh (prices b) hpr
  refine ⟨w,?_,?_⟩
  · intro t
    have hlo := (div_le_iff₀ hn).mp (hw t).1
    have hhi := (le_div_iff₀ hn).mp (hw t).2
    let B := g/2+(1+g/3)*(1+r)/(g/3)
    have hp : 0 < B := by unfold B; positivity
    change g/2 ≤ w t * C.order at hlo
    change w t * C.order ≤ B at hhi
    change 1/(1+4/g+B) ≤ _ ∧ _ ≤ 1+4/g+B
    constructor
    · calc
        _ ≤ 1/(4/g) := one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = g/4 := by field_simp
        _ ≤ _ := by linarith only [hlo]
    · linarith only [hp,hhi,show (0:ℝ)<4/g by positivity]
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ a v =>
      let u : Edge C := ⟨(a,v),mem_edgeFinset.mp he⟩
      rw [unordered_load C w u,hl]
      exact dite_eq_left he

lemma scale (C : Complex V) (w : Face C → ℝ) {b : UnorderedEdge C → ℝ}
    (hw : ∀ e, ∑ t, unorderedMatrix C e t*w t = b e) (e : UnorderedEdge C) :
    (∑ t, unorderedMatrix C e t*(C.order/2*w t)) = C.order/2*b e := by
  rw [← hw,mul_sum]
  exact sum_congr rfl fun t _ => mul_left_comm _ _ _

-- general theorem

def potentialBound (σ ρ : ℝ) :=
  let ε := (LiuBridge.clippedRadius σ-ρ)/2
  let k := budget (LiuBridge.clippedRadius σ-(ρ+ε)) (ρ+ε)
  mixed_uniformPotentialBound k (2*(k+1)/ε)

/-- Positive, diffuse Gibbs maximizer throughout every strict subbox. -/
theorem demand_optimum [Nonempty V] (C : Complex V) {d₁ d₂ σ ρ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hs : 0 < σ)
    (hreg : 4*d₁+3*d₂ ≤ 1-σ) (hρ : 0 ≤ ρ) (hh : ρ < LiuBridge.clippedRadius σ)
    (b : UnorderedEdge C → ℝ) (hb : ∀ e, |b e-1| ≤ ρ) :
    let U := potentialBound σ ρ
    ∃ (x : Face C → ℝ) (p : UnorderedEdge C → ℝ),
      (∀ t, 0 < x t) ∧ (∀ e, ∑ t, unorderedMatrix C e t*x t = b e) ∧
      (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, unorderedMatrix C e t*y t = b e) →
        entropy y ≤ entropy x) ∧
      (∀ t, Real.log (C.order*x t) = pull (unorderedMatrix C) p t) ∧
      (∀ t, 2*Real.exp (-6*U-3*Real.log 4)/C.order ≤ x t ∧
        x t ≤ 2*Real.exp (3*U)/C.order) ∧
      ∀ e, |p e| ≤ 2*|U|+Real.log 4+Real.log 2 := by
  let u := Classical.choice ‹Nonempty V›
  have hn := C.order_pos u
  let ε := (LiuBridge.clippedRadius σ-ρ)/2
  let r := ρ+ε
  have he : 0 < ε := by unfold ε; linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < LiuBridge.clippedRadius σ := by unfold r ε; linarith
  have hhalf : r ≤ 1/2 := by
    apply hr'.le.trans
    unfold LiuBridge.clippedRadius
    rw [div_le_iff₀ (by positivity : 0 < 500+201*σ)]
    linarith
  have hbr (e) : |b e-1| ≤ r := (hb e).trans (by unfold r; linarith)
  have hbr' (e) : 0 < b e ∧ b e ≤ 2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hbr e)
    constructor <;> linarith
  let k := budget (LiuBridge.clippedRadius σ-r) r
  have hk : 1 ≤ k := by
    have hg := sub_pos.mpr hr'
    unfold k budget
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hk' : 0 < k := by linarith
  obtain ⟨s,bs,ls⟩ := seed C hd h₁ hs hr hn hreg hr' b hbr
  have hpos (t) : 0 < s t := by
    have h := (one_div_pos.mpr hk').trans_le (bs t).1
    exact pos_of_mul_pos_right h (by positivity : 0 ≤ C.order/2)
  obtain ⟨x,q,hx,lx,hmax,hq⟩ := maximize (unorderedMatrix C)
    (mixed_matrix_nonneg C) (unordered_column_nonempty C) b hbr' s hpos ls
  obtain ⟨p,hp⟩ := normalized_gibbs_potential (unorderedMatrix C) x q
    (show 0 < C.order/2 by positivity) hx (unordered_column_sum C) hq
  let m (t) := C.order/2*x t
  have hlog (t) : Real.log (m t) = ∑ e, unorderedMatrix C e t*p e :=
    (congrArg Real.log (hp t)).trans (Real.log_exp _)
  have hm (t) : 0 < m t := mul_pos (by positivity) (hx t)
  let b' (e) := b e+ε*dir (p e)
  have hbp (e) : |b' e-1| ≤ r := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hb e)
    rw [abs_le]
    unfold b' dir r
    split <;> constructor <;> linarith only [hl,hu,he]
  obtain ⟨y,by',ly⟩ := seed C hd h₁ hs hr hn hreg hr' b' hbp
  have hcap {w : Face C → ℝ} {d : UnorderedEdge C → ℝ}
      (hw : ∀ e, ∑ t, unorderedMatrix C e t*w t = d e)
      (h : ∀ e, |d e-1| ≤ r) (e) :
      C.order/4 ≤ (∑ t, unorderedMatrix C e t*(C.order/2*w t)) ∧
      (∑ t, unorderedMatrix C e t*(C.order/2*w t)) ≤ C.order := by
    rw [scale C w hw]
    obtain ⟨hl,hu⟩ := abs_le.mp (h e)
    constructor <;> nlinarith only [hn,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ d e by linarith only [hl,hhalf]) hn.le,
      mul_le_mul_of_nonneg_left (show d e ≤ 2 by linarith only [hu,hhalf]) hn.le]
  have g := global_bound C m (fun t => C.order/2*y t) p hk he hn hm
    (fun t => ⟨(one_div_pos.mpr hk').trans_le (by' t).1,(by' t).2⟩)
    (fun e => (hcap ly hbp e).2) (by
      intro e
      unfold m
      rw [scale C y ly,scale C x lx]
      unfold b'
      ring) hlog
  obtain ⟨hpot,hbounds⟩ := variable_physical_gibbs_uniform C hd h₂ (by linarith)
    u (fun t => C.order/2*s t) m p hk bs hm
    (fun e => (scale C s ls e).trans (scale C x lx e).symm)
    (fun e => (hcap lx hbr e).2) hlog (fun e => (hcap lx hbr e).1) g
  rw [show mixed_uniformPotentialBound k (2*(k+1)/ε) = potentialBound σ ρ from rfl] at hpot hbounds
  refine ⟨x,fun e => p e+Real.log 2/3,hx,lx,?_,?_,?_,?_⟩
  · intro z hz lz
    simpa only [Real.negMulLog,neg_mul,sum_neg_distrib,entropy] using hmax z hz lz
  · intro t
    simp only [pull,mul_add,sum_add_distrib,← sum_mul,unordered_column_sum,← hlog]
    rw [show C.order*x t = 2*m t by unfold m; ring,Real.log_mul (by norm_num) (hm t).ne']
    ring
  · intro t
    obtain ⟨hl,hu⟩ := hbounds t
    unfold m at hl hu
    rw [div_le_iff₀ hn,le_div_iff₀ hn]
    constructor <;> linarith only [hl,hu]
  · intro e
    obtain ⟨hl,hu⟩ := hpot e
    have ha := le_abs_self (potentialBound σ ρ)
    have h4 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
    have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    apply abs_le.mpr
    constructor <;> linarith only [hl,hu,ha,h4,h2,abs_nonneg (potentialBound σ ρ)]

-- clipping

def denom (t a : ℝ) := Real.sqrt (t*(1-a)) + Real.sqrt (t-a)
def eta (t a : ℝ) := ((1-t)/denom t a)^2
def rad (s t e : ℝ) := s*(1-e)/(4*t+s*(1+e))
def cert (t a e : ℝ) := ∀ z : ℝ, (1-z)*(z-t) ≤ e*z*(z-a)

lemma square_loss {t a : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (_ha : 0 ≤ a) (ha' : a ≤ t/2) :
    ∃ b : ℝ, b^2 = t*(1+eta t a) ∧ 2*b = 1+t+a*eta t a ∧
      (t < 1 → t < b ∧ b < 1) := by
  let u := Real.sqrt (t*(1-a))
  let v := Real.sqrt (t-a)
  let w := (1-t)/(u+v)
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hv : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have eu : u^2 = t*(1-a) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have ev : v^2 = t-a := Real.sq_sqrt (by linarith)
  have ew : (u+v)*w = 1-t := mul_div_cancel₀ _ (by positivity)
  have h : u-v = a*w := by
    apply mul_left_cancel₀ (show u+v ≠ 0 by positivity)
    linear_combination eu - ev - a*ew
  have g : 2*u*w = 1-t+a*w^2 := by linear_combination ew + w*h
  change ∃ b, b^2 = t*(1+w^2) ∧ 2*b = 1+t+a*w^2 ∧ _
  refine ⟨t+u*w,?_,by linarith only [g],?_⟩
  · linear_combination t*g + w^2*eu
  · intro hf
    have hw : 0 < w := div_pos (by linarith) (by positivity)
    constructor <;> nlinarith only [mul_pos hu hw,mul_pos hv hw,ew]

theorem exact_loss {t a : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ t/2) :
    cert t a (eta t a) ∧
    (t < 1 → ∃ z, t < z ∧ z < 1 ∧ (1-z)*(z-t) = eta t a*z*(z-a) ∧
      (1+t-a)*z^2-2*t*z+t*a = 0) := by
  obtain ⟨b,eb,eb',hb⟩ := square_loss ht ht' ha ha'
  have ht0 : 0 < t := by linarith
  have eq (z : ℝ) : t*(eta t a*z*(z-a)-(1-z)*(z-t)) = (b*z-t)^2 := by
    linear_combination -z^2*eb + t*z*eb'
  constructor
  · intro z
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((eq z).symm ▸ sq_nonneg _) ht0)
  · intro hf
    obtain ⟨hbt,hb1⟩ := hb hf
    have bp := ht0.trans hbt
    let z := t/b
    have ez : b*z = t := mul_div_cancel₀ _ bp.ne'
    have hz : z^2*(1+eta t a) = t := by
      apply mul_left_cancel₀ ht0.ne'
      linear_combination -z^2*eb + (b*z+t)*ez
    have hz' : (2*z-a)*eta t a = 1+t-2*z := by
      apply mul_left_cancel₀ ht0.ne'
      linear_combination -2*z*eb + 2*b*ez + t*eb'
    refine ⟨z,(lt_div_iff₀ bp).mpr (by nlinarith),
      (div_lt_iff₀ bp).mpr (by linarith),?_,?_⟩
    · have e := eq z
      rw [ez,sub_self,zero_pow (by decide)] at e
      exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ht0.ne')).symm
    · linear_combination (2*z-a)*hz - z^2*hz'

-- slope test

lemma witness_bound {t a z : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 2/3)
    (ha : 0 ≤ a) (ha' : a ≤ t/2) (hz : t < z) (hz' : z < 1)
    (hf : (1+t-a)*z^2-2*t*z+t*a = 0) :
    2*z^2+(t-3*a-1)*z-t+2*a ≥ 0 := by
  have hz0 : 0 < z := by linarith
  have ht0 : 0 < t := by linarith
  have lo : 16/25 < z := by
    by_contra! hu
    have h₁ : 0 ≤ t-z^2 := by nlinarith
    have h₂ : 0 ≤ 2*z-z^2/2-(t+1/2)/2 := by nlinarith
    nlinarith only [hf,mul_nonneg (sub_nonneg.mpr ha') h₁,
      mul_nonneg (sub_nonneg.mpr ht) h₂,
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 5*(z+16/25)/4-1 by linarith)]
  have bracket : a*(3*z-2)+z*(2*z^2-6*z+3) ≤ 0 := by
    rcases le_total z (2/3) with h|h
    · have hp : 2*z^2-6*z+3 ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr lo.le)
          (show 0 ≤ 6-2*(z+16/25) by linarith)]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (by linarith))
        (mul_nonpos_of_nonneg_of_nonpos hz0.le hp)
    · have hp : 2*z^2-14/3*z+8/9 ≤ 0 := by nlinarith
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hp,
        mul_nonneg (show 0 ≤ 1/3-a by linarith) (show 0 ≤ 3*z-2 by linarith)]
  have hD : 0 < 2*z-z^2-a := by nlinarith
  apply nonneg_of_mul_nonneg_right _ hD
  have hid : (2*z-z^2-a)*(2*z^2+(t-3*a-1)*z-t+2*a) =
      -(z-a)*(a*(3*z-2)+z*(2*z^2-6*z+3)) := by
    linear_combination (1-z)*hf
  rw [hid]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) bracket

theorem optimal_level {t a s l e : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 2/3)
    (ha : 0 ≤ a) (hs : 0 < s) (ha' : a ≤ t/2-s/4)
    (hl : t ≤ l) (he : 0 ≤ e) (hc : cert l a e) :
    rad s l e ≤ rad s t (eta t a) := by
  obtain ⟨z,hz,hz',eq,hf⟩ :=
    (exact_loss ht (by linarith) ha (by linarith)).2 (by linarith)
  have hslope : (1-z)*(z+s/2) ≤ z*(z-a) := by
    have hw := witness_bound ht ht' ha (by linarith) hz hz' hf
    nlinarith only [hw,mul_nonneg (show 0 ≤ t-2*a-s/2 by linarith)
      (show 0 ≤ 1-z by linarith)]
  have ht0 : 0 < t := by linarith
  have hl0 := ht0.trans_le hl
  have hη : 0 ≤ eta t a := sq_nonneg _
  have hz0 : 0 < z*(z-a) := mul_pos (by linarith) (by linarith)
  have h : (1-e)*(t+s/2) ≤ (1-eta t a)*(l+s/2) := by
    apply (mul_le_mul_iff_of_pos_right hz0).mp
    linear_combination (l-t)*hslope + (t+s/2)*(hc z) - (l+s/2)*eq
  unfold rad
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 4*s*h

-- uniform radius

lemma chord_sqrt {x y z u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) (hz : u*x+v*y ≤ z) :
    u*Real.sqrt x+v*Real.sqrt y ≤ Real.sqrt z := by
  have e : u*x+v*y-(u*Real.sqrt x+v*Real.sqrt y)^2 =
      u*v*(Real.sqrt x-Real.sqrt y)^2 := by
    linear_combination -(u+v)*(u*Real.sq_sqrt hx+v*Real.sq_sqrt hy) - (u*x+v*y)*huv
  apply Real.le_sqrt_of_sq_le
  linarith only [hz,e,mul_nonneg (mul_nonneg hu hv) (sq_nonneg (Real.sqrt x-Real.sqrt y))]

def edge (s x : ℝ) := x/2-s/4
def D (s x : ℝ) := denom x (edge s x)

lemma denom_pos {x a : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 2/3) (ha : a ≤ x/2) :
    1/2 < denom x a := by
  have h : 1/2 < Real.sqrt (x*(1-a)) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [mul_le_mul_of_nonneg_left (show 2/3 ≤ 1-a by linarith)
      (show 0 ≤ x by linarith)]
  exact lt_add_of_lt_of_nonneg h (Real.sqrt_nonneg _)

lemma chord_eta {s x y t u v : ℝ} (hs : 0 ≤ s)
    (hx : 1/2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2/3)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) (ht : t=u*x+v*y) :
    eta t (edge s t) ≤ u*eta x (edge s x)+v*eta y (edge s y) := by
  have ht₁ : x ≤ t := by nlinarith
  have ht₂ : t ≤ y := by nlinarith
  have hpos (z : ℝ) (hz : x ≤ z) (hz' : z ≤ y) : 0 < D s z :=
    lt_trans (by norm_num) (denom_pos (hx.trans hz) (hz'.trans hy) (by unfold edge; linarith))
  have px := hpos x le_rfl hxy
  have py := hpos y hxy le_rfl
  have pt := hpos t ht₁ ht₂
  have ex : 0 ≤ x*(1-edge s x) := mul_nonneg (by linarith) (by unfold edge; linarith)
  have ey : 0 ≤ y*(1-edge s y) := mul_nonneg (by linarith) (by unfold edge; linarith)
  have mono : D s x ≤ D s y := by
    unfold D denom edge
    apply add_le_add <;> apply Real.sqrt_le_sqrt
    · nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
        (show 0 ≤ 1-(x+y)/2+s/4 by linarith)]
    · linarith
  have conc : u*D s x+v*D s y ≤ D s t := by
    have h : u*x^2+v*y^2-t^2 = u*v*(x-y)^2 := by
      rw [ht]
      linear_combination -(u*x^2+v*y^2)*huv
    unfold D denom
    rw [mul_add,mul_add,add_add_add_comm]
    apply add_le_add
    · apply chord_sqrt ex ey hu hv huv
      unfold edge
      nlinarith only [h,ht,mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x-y)),
        congrArg (fun z => s*z) ht]
    · apply chord_sqrt (by unfold edge; linarith) (by unfold edge; linarith) hu hv huv
      unfold edge
      linear_combination -ht/2 + s/4*huv
  let f (z) := (1-z)/D s z
  have fx : 0 ≤ f x := div_nonneg (by linarith) px.le
  have fy : 0 ≤ f y := div_nonneg (by linarith) py.le
  have ft : 0 ≤ f t := div_nonneg (by linarith) pt.le
  have hdec : f y ≤ f x := div_le_div₀ (by linarith) (by linarith) px mono
  have bound : f t ≤ u*f x+v*f y := by
    apply (div_le_iff₀ pt).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left conc (by positivity))
    have mx : f x*D s x = 1-x := div_mul_cancel₀ _ px.ne'
    have my : f y*D s y = 1-y := div_mul_cancel₀ _ py.ne'
    have cross := mul_nonneg (mul_nonneg hu hv)
      (mul_nonneg (sub_nonneg.mpr hdec) (sub_nonneg.mpr mono))
    linear_combination cross - (u*f x*D s x+v*f y*D s y+1)*huv - u*mx - v*my - ht
  change f t^2 ≤ u*f x^2+v*f y^2
  apply (pow_le_pow_left₀ ft bound 2).trans
  have g := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (f x-f y))
  linear_combination g + (u*f x^2+v*f y^2)*huv

-- endpoint comparison

lemma edge_small {s x : ℝ} (hs : 0 ≤ s) (hx : 1/2 ≤ x) (hy : x ≤ 2/3) :
    eta x (edge s x) ≤ 1 := by
  have hd := denom_pos hx hy (show edge s x ≤ x/2 by unfold edge; linarith)
  have h : (1-x)/denom x (edge s x) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact pow_le_one₀ (div_nonneg (by linarith) (by linarith)) h

lemma radial {s t r e : ℝ} (hs : 0 < s) (ht : 1/2 ≤ t) (he : 0 ≤ e) :
    r ≤ rad s t e ↔ r*(4*t+s*(1+e)) ≤ s*(1-e) := by
  have ht0 : 0 < t := by linarith
  exact le_div_iff₀ (by positivity)

def uniform (s : ℝ) :=
  let T := (4-s)/6
  min (rad s (1/2) (eta (1/2) (edge s (1/2)))) (rad s T (eta T (edge s T)))

theorem boundary_radius {s t a : ℝ} (hs : 0 < s)
    (ht : 1/2 ≤ t) (ht' : t ≤ (4-s)/6) (ha : a ≤ t/2-s/4) :
    uniform s ≤ rad s t (eta t a) := by
  let x : ℝ := 1/2
  let y := (4-s)/6
  have hx : 1/2 ≤ x := le_rfl
  have hy : y ≤ 2/3 := by unfold y; linarith
  have hxy : x ≤ y := ht.trans ht'
  let r := uniform s
  have hr : 0 ≤ r := by
    apply le_min
    · exact div_nonneg (mul_nonneg hs.le (sub_nonneg.mpr (edge_small hs.le hx (by norm_num))))
        (by unfold eta; positivity)
    · have hpy : 0 < y := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hx.trans hxy)
      exact div_nonneg (mul_nonneg hs.le (sub_nonneg.mpr (edge_small hs.le (hx.trans hxy) hy)))
        (by change 0 ≤ 4*y+s*(1+eta y (edge s y)); unfold eta; positivity)
  obtain ⟨u,v,hu,hv,huv,h⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧ t=u*x+v*y := by
    rcases hxy.eq_or_lt with eq|lt
    · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by change t ≤ y at ht'; change x ≤ t at ht; linarith⟩
    · have hpos := sub_pos.mpr lt
      refine ⟨(y-t)/(y-x),(t-x)/(y-x),div_nonneg (sub_nonneg.mpr ht') hpos.le,
        div_nonneg (sub_nonneg.mpr ht) hpos.le,?_,?_⟩ <;> field_simp <;> ring
  have hch := chord_eta hs.le hx hxy hy hu hv huv h
  have hmono : eta t a ≤ eta t (edge s t) := by
    have hp := denom_pos ht (ht'.trans hy) (show edge s t ≤ t/2 by unfold edge; linarith)
    have hm : denom t (edge s t) ≤ denom t a := by
      unfold denom
      exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (sub_le_sub_left ha _) (by linarith))) (Real.sqrt_le_sqrt (sub_le_sub_left ha _))
    apply pow_le_pow_left₀ (div_nonneg (by linarith [ht'.trans hy]) (by linarith))
    exact div_le_div_of_nonneg_left (by linarith [ht'.trans hy]) (by linarith) hm
  have Hx := (radial (r:=r) hs hx (show 0 ≤ eta x (edge s x) from sq_nonneg _)).mp
    (min_le_left _ _)
  have Hy := (radial (r:=r) hs (hx.trans hxy) (show 0 ≤ eta y (edge s y) from sq_nonneg _)).mp
    (min_le_right _ _)
  apply (radial (r:=r) hs ht (show 0 ≤ eta t a from sq_nonneg _)).mpr
  have ho := hmono.trans hch
  have hsr : 0 ≤ s*(1+r) := by positivity
  linear_combination u*Hx + v*Hy + (s*(1+r))*ho + 4*r*h - (r*s-s)*huv

-- From the scalar certificate to fractional realizations

lemma homogeneous {t a : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a)
    (ha' : a ≤ t/2) (n r : ℝ) :
    (n-r)*(r-t*n) ≤ eta t a*r*(r-a*n) := by
  obtain ⟨b,eb,eb',_⟩ := square_loss ht ht' ha ha'
  apply (mul_le_mul_iff_of_pos_left (show 0 < t by linarith)).mp
  have eq : t*(eta t a*r*(r-a*n)-(n-r)*(r-t*n)) = (b*r-t*n)^2 := by
    linear_combination -r^2*eb + t*r*n*eb'
  linarith only [eq,sq_nonneg (b*r-t*n)]

theorem optimized_box (C : Complex V) {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hs : 0 < σ) (hr : 4*d₁+3*d₂ ≤ 1-σ)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v →
      |b s(u,v)-1| ≤ rad σ ((1+d₂)/2) (eta ((1+d₂)/2) (d₁+d₂))) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  let t := (1+d₂)/2
  have ht : 1/2 ≤ t := by unfold t; linarith
  have ht' : t ≤ 2/3 := by unfold t; linarith
  have ha : d₁+d₂ ≤ t/2 := by unfold t; linarith
  have hp := denom_pos ht ht' ha
  have hη : eta t (d₁+d₂) ≤ 1 := by
    unfold eta
    apply pow_le_one₀ (div_nonneg (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact robust_parametric C hd hr hs.le (by linarith : 0 < t) (sq_nonneg _) hη
    le_rfl (by unfold t; linarith)
    (homogeneous ht (by linarith) (by positivity) ha) b hb

theorem uniform_box (C : Complex V) {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hs : 0 < σ) (hr : 4*d₁+3*d₂ ≤ 1-σ)
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ uniform σ) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) :=
  optimized_box C hd h₁ h₂ hs hr b fun u v h =>
    (hb u v h).trans (boundary_radius hs (by linarith) (by linarith) (by linarith))

-- physical deletion

omit [Fintype V] in
lemma host_eq {C J : Complex V} (hg : C.graph = J.graph) (hf : C.faces = J.faces) :
    C = J := by cases C; cases J; congr

theorem physical_deletion (T : Face (K V)) :
    residual ({T} : Finset (Face (K V))) = host T.val := by
  have hg : (residual ({T} : Finset (Face (K V)))).graph = (host T.val).graph := by
    ext a b
    change ((host (∅ : Finset V)).graph.deleteEdges
      (↑(used ({T} : Finset (Face (K V)))) : Set (Sym2 V))).Adj a b ↔ _
    rw [deleteEdges_adj,adj,adj]
    simp only [used,singleton_biUnion,Finset.mem_coe,mem_triEdges,notMem_empty]
    tauto
  apply host_eq hg
  ext t
  rw [show residual ({T} : Finset (Face (K V))) =
      Published.Lee.restrictGraph (K V) (residual ({T} : Finset (Face (K V)))).graph from rfl,
    Round16.mem_restrictGraph_faces,hg]
  change _ ∧ _ ↔ t ∈ univ.filter ((host T.val).graph.IsNClique 3)
  rw [mem_filter,and_iff_right (mem_univ _)]
  refine and_iff_right_of_imp ?_
  intro h
  change t ∈ univ.filter ((host (∅ : Finset V)).graph.IsNClique 3)
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,h.card_eq⟩
  intro a _ b _ hab
  exact (adj ∅ a b).mpr ⟨hab,by simp⟩

-- Rational comparison at the mixed test point

theorem improved_twelve :
    (2631:ℝ)/353369 < 744845057/100000000000 ∧
      744845057/100000000000 ≤ rad (1/50) (7/12) (eta (7/12) (43/150)) := by
  refine ⟨by norm_num,?_⟩
  have h₁ : (6450667493:ℝ)/10000000000 ≤ Real.sqrt (7/12*(1-43/150)) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : (5446711546:ℝ)/10000000000 ≤ Real.sqrt (7/12-43/150) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have d : (11897379039:ℝ)/10000000000 ≤ denom (7/12) (43/150) := by
    unfold denom
    linarith only [h₁,h₂]
  have h := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1-7/12 by norm_num)
    (by norm_num) d
  have h' := pow_le_pow_left₀ (div_nonneg (by norm_num) (by linarith only [d])) h 2
  apply (radial (by norm_num) (by norm_num) (show 0 ≤ eta (7/12) (43/150) from sq_nonneg _)).mpr
  change (744845057:ℝ)/100000000000*(4*(7/12)+1/50*(1+((1-7/12)/denom (7/12) (43/150))^2)) ≤
    1/50*(1-((1-7/12)/denom (7/12) (43/150))^2)
  linarith only [h']

-- Necessity of the loss coefficient

lemma best_loss {t a e : ℝ} (ht : 1/2 ≤ t) (ht' : t < 1)
    (ha : 0 ≤ a) (ha' : a ≤ t/2) (hc : cert t a e) :
    eta t a ≤ e := by
  obtain ⟨z,hz,_,eq,_⟩ := (exact_loss ht ht'.le ha ha').2 ht'
  have h := hc z
  rw [eq] at h
  exact (mul_le_mul_iff_of_pos_right (show 0 < z-a by linarith)).mp h |>
    (mul_le_mul_iff_of_pos_right (show 0 < z by linarith)).mp

-- limiting coefficient

def quotient (s t : ℝ) :=
  (1-eta t (edge s t))/(4*t+s*(1+eta t (edge s t)))

lemma endpoint_slope :
    min (quotient 0 (1/2)) (quotient 0 (2/3)) = (1-(7-4*Real.sqrt 3))/(8/3) := by
  have hD : 1 ≤ denom (1/2) (edge 0 (1/2)) := by
    unfold denom edge
    have h : 1/2 ≤ Real.sqrt ((1:ℝ)/2*(1-(1/2/2-0/4))) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have g : 1/2 ≤ Real.sqrt ((1:ℝ)/2-(1/2/2-0/4)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have he : eta (1/2) (edge 0 (1/2)) ≤ 1/4 := by
    have hb := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1-1/2 by norm_num)
      (by norm_num) hD
    have g := pow_le_pow_left₀ (div_nonneg (by norm_num) (by linarith only [hD])) hb 2
    unfold eta
    linarith only [g]
  have hmin : quotient 0 (2/3) ≤ quotient 0 (1/2) := by
    unfold quotient
    norm_num
    linarith only [he,show 0 ≤ eta (2/3) (edge 0 (2/3)) from sq_nonneg _]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hden : denom (2/3) (edge 0 (2/3)) = (2+Real.sqrt 3)/3 := by
    have h₁ : Real.sqrt ((2:ℝ)/3*(1-edge 0 (2/3))) = 2/3 := by
      rw [show (2:ℝ)/3*(1-edge 0 (2/3)) = (2/3)^2 by unfold edge; norm_num,
        Real.sqrt_sq (by norm_num)]
    have h₂ : Real.sqrt ((2:ℝ)/3-edge 0 (2/3)) = Real.sqrt 3/3 := by
      rw [show (2:ℝ)/3-edge 0 (2/3) = (Real.sqrt 3/3)^2 by
        unfold edge; rw [div_pow,hs]; norm_num,Real.sqrt_sq (by positivity)]
    unfold denom
    rw [h₁,h₂]
    ring
  have hid : (1-2/3)/denom (2/3) (edge 0 (2/3)) = 2-Real.sqrt 3 := by
    rw [hden,div_eq_iff (by positivity)]
    linarith only [hs]
  rw [min_eq_right hmin,quotient,eta,hid]
  linear_combination -3/8*hs

open Filter Topology in
theorem uniform_slope :
    Tendsto (fun s => uniform s / s) (𝓝[>] (0:ℝ))
      (𝓝 ((1-(7-4*Real.sqrt 3))/(8/3))) := by
  let f (s : ℝ) := min (quotient s (1/2)) (quotient s ((4-s)/6))
  have cont (g : ℝ → ℝ) (hg : ContinuousAt g 0) (hx : 1/2 ≤ g 0) (hy : g 0 ≤ 2/3) :
      ContinuousAt (fun s => quotient s (g s)) 0 := by
    have hd : denom (g 0) (edge 0 (g 0)) ≠ 0 :=
      ne_of_gt (lt_trans (by norm_num) (denom_pos hx hy (by unfold edge; linarith)))
    have he : ContinuousAt (fun s => eta (g s) (edge s (g s))) 0 := by
      unfold eta
      apply ContinuousAt.pow
      apply ContinuousAt.div
      · exact continuousAt_const.sub hg
      · unfold denom edge
        fun_prop
      · exact hd
    unfold quotient
    apply ContinuousAt.div
    · exact continuousAt_const.sub he
    · exact (continuousAt_const.mul hg).add
        (continuousAt_id.mul (continuousAt_const.add he))
    · simp only [zero_mul,add_zero]; linarith
  have hc : ContinuousAt f 0 :=
    (cont (fun _ => 1/2) continuousAt_const le_rfl (by norm_num)).min
      (cont (fun s => (4-s)/6) (by fun_prop) (by norm_num) (by norm_num))
  have h0 : f 0 = _ := show f 0 = (1-(7-4*Real.sqrt 3))/(8/3) by
    unfold f
    rw [show ((4:ℝ)-0)/6=2/3 by norm_num,endpoint_slope]
  rw [← h0]
  apply hc.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  have e (t) : rad s t (eta t (edge s t)) = s*quotient s t := by
    unfold rad quotient
    ring
  dsimp only [f,uniform]
  rw [e,e,← mul_min_of_nonneg _ _ hp.le,mul_div_cancel_left₀ _ hp.ne']

end DLP.Extensions

#print axioms DLP.Extensions.base_optimum
#print axioms DLP.Extensions.triangle_response
#print axioms DLP.Extensions.inverse_column
#print axioms DLP.Extensions.inverse_formula
#print axioms DLP.Extensions.variable_physical_local_log_budget
#print axioms DLP.Extensions.variable_physical_gibbs_uniform
#print axioms DLP.Extensions.maximize
#print axioms DLP.Extensions.global_bound
#print axioms DLP.Extensions.demand_optimum
#print axioms DLP.Extensions.square_loss
#print axioms DLP.Extensions.exact_loss
#print axioms DLP.Extensions.witness_bound
#print axioms DLP.Extensions.optimal_level
#print axioms DLP.Extensions.chord_eta
#print axioms DLP.Extensions.homogeneous
#print axioms DLP.Extensions.optimized_box
#print axioms DLP.Extensions.uniform_box
#print axioms DLP.Extensions.physical_deletion
#print axioms DLP.Extensions.improved_twelve
#print axioms DLP.Extensions.best_loss
#print axioms DLP.Extensions.endpoint_slope
#print axioms DLP.Extensions.uniform_slope
#print axioms DLP.Extensions.boundary_radius
