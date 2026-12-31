module
public import Mathlib.Tactic
public import Rows
import all WeightedCheck

open Finset Classical Filter Topology
noncomputable section
namespace DLP.LiuBridge.Global
open TripartiteCost
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

/-- The prices are read in cyclic order. a,b,c are reciprocal red densities.
    We use twice the face coefficients throughout. -/
private def fee (x y z a b c : ℝ) :=
  if x < 0 then min a b + (if y < 0 then a+c-min a b else 0) +
    (if z < 0 then b+c-min a b else 0)
  else (if y < 0 then b else 0)+(if z < 0 then a else 0)

private lemma pay3 {x y z a b c : ℝ} (p : 0 ≤ x+y+z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ x*fee x y z a b c + y*fee y z x b c a + z*fee z x y c a b := by
  by_cases i : x < 0 <;> by_cases j : y < 0 <;> by_cases k : z < 0 <;>
    simp only [fee,i,j,k,↓reduceIte,add_zero,zero_add,mul_zero]
  · linarith
  · linarith only [mul_nonneg p (add_nonneg ha hc)]
  · linarith only [mul_nonneg p (add_nonneg hb hc)]
  · linarith only [mul_nonneg p (le_min ha hb),
      mul_le_mul_of_nonneg_left (min_le_left a b) (not_lt.mp k),
      mul_le_mul_of_nonneg_left (min_le_right a b) (not_lt.mp j)]
  · linarith only [mul_nonneg p (add_nonneg ha hb)]
  · linarith only [mul_nonneg p (le_min hb hc),
      mul_le_mul_of_nonneg_left (min_le_left b c) (not_lt.mp i),
      mul_le_mul_of_nonneg_left (min_le_right b c) (not_lt.mp k)]
  · linarith only [mul_nonneg p (le_min hc ha),
      mul_le_mul_of_nonneg_left (min_le_left c a) (not_lt.mp j),
      mul_le_mul_of_nonneg_left (min_le_right c a) (not_lt.mp i)]
  · exact le_rfl

private def r (φ : Sym2 V → ℝ) (i : V) := C.redDegree φ i / C.order
private def d (φ : Sym2 V → ℝ) (i : V) := (r C φ i)⁻¹
private def rate (φ : Sym2 V → ℝ) (i j k : V) :=
  fee (φ s(i,j)) (φ s(j,k)) (φ s(k,i)) (d C φ i) (d C φ j) (d C φ k)
private def charge (φ : Sym2 V → ℝ) (i j : V) :=
  (∑ k ∈ C.link i j, rate C φ i j k)/C.order

omit [DecidableEq V] in
private lemma dnn (φ : Sym2 V → ℝ) (i : V) : 0 ≤ d C φ i :=
  inv_nonneg.mpr (div_nonneg (C.redDegree_nonneg φ i) C.order_nonneg)

private lemma charge_sym (φ : Sym2 V → ℝ) (i j : V) :
    charge C φ i j = charge C φ j i := by
  unfold charge
  rw [C.link_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  unfold rate fee
  rw [show s(j,i)=s(i,j) from Sym2.eq_swap,show s(k,j)=s(j,k) from Sym2.eq_swap,
    show s(i,k)=s(k,i) from Sym2.eq_swap,min_comm (d C φ j)]
  split <;> ring

variable {φ : Sym2 V → ℝ} {x y σ : ℝ}

omit [DecidableEq V] in
private lemma cycle_total (f : V → V → V → ℝ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma paid (hf : C.Covered φ) :
    0 ≤ ∑ i, ∑ j ∈ C.nbrs i, φ s(i,j)*charge C φ i j := by
  let f (i j k : V) := if C.Tri i j k then φ s(i,j)*rate C φ i j k else 0
  have cyc (i j k : V) : C.Tri i j k ↔ C.Tri j k i :=
    (C.tri_swap_left i j k).trans (C.tri_swap_right j i k)
  have h (i j k : V) : 0 ≤ f i j k+f j k i+f k i j := by
    unfold f
    by_cases t : C.Tri i j k
    · rw [ite_eq_left t,ite_eq_left ((cyc i j k).mp t),ite_eq_left ((cyc k i j).mpr t)]
      exact pay3 (by rw [show s(k,i)=s(i,k) from Sym2.eq_swap]; linarith only [hf i j k t])
        (dnn C φ i) (dnn C φ j) (dnn C φ k)
    simp only [← cyc i j k,cyc k i j,t,↓reduceIte,add_zero,le_refl]
  have eq (i : V) : (∑ j ∈ C.nbrs i, φ s(i,j)*charge C φ i j) =
      (∑ j, ∑ k, f i j k)/C.order := by
    rw [sum_div]
    refine (sum_congr rfl (g := fun j => (∑ k, f i j k)/C.order) ?_).trans
      (sum_subset (subset_univ _) ?_)
    · intro j _
      unfold charge f
      rw [← mul_div_assoc,mul_sum,← sum_filter]
      rfl
    intro j _ hj
    have z (k : V) : ¬ C.Tri i j k := fun t => hj (C.mem_nbrs.mpr (C.tri_adj t).1)
    simp [f,z]
  simp_rw [eq]
  rw [← sum_div]
  apply div_nonneg _ C.order_nonneg
  have t := sum_nonneg (s := univ) fun i _ => sum_nonneg (s := univ) fun j _ =>
    sum_nonneg (s := univ) fun k _ => h i j k
  simp only [sum_add_distrib] at t
  have g := cycle_total (fun (i j k : V) => f j k i)
  linarith only [t,cycle_total f,g]

private def group (φ : Sym2 V → ℝ) (i j : V) :=
  C.redLeft φ i j ∪ C.redLeft φ j i

private lemma blue_cost (φ : Sym2 V → ℝ) (i j : V) (blue : 0 ≤ φ s(i,j)) :
    charge C φ i j ≤ 2 := by
  have pay (a b : V) :
      (∑ k ∈ C.link a b, if φ s(a,k) < 0 then d C φ a else 0) ≤ C.order := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have sub : (C.link a b).filter (fun k => φ s(a,k) < 0) ⊆ C.redNbrs φ a := by
      intro k hk
      obtain ⟨t,l⟩ := mem_filter.mp hk
      exact (C.mem_redNbrs φ).mpr ⟨(C.tri_adj (C.mem_link.mp t)).2.1,l⟩
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (dnn C φ a)).trans ?_
    change C.redDegree φ a * d C φ a ≤ _
    have hn := C.order_pos a
    rcases (C.redDegree_nonneg φ a).eq_or_lt with hz|hz
    · rw [← hz,zero_mul]; exact hn.le
    unfold d r
    field_simp
    exact le_rfl
  have b := pay j i
  rw [C.link_comm] at b
  unfold charge rate fee
  simp only [ite_eq_right (not_lt.mpr blue)]
  rw [sum_add_distrib]
  have eq (k : V) : s(k,i) = s(i,k) := Sym2.eq_swap
  simp_rw [eq]
  exact (div_le_iff₀ (C.order_pos i)).mpr (by linarith only [b,pay i j])

private lemma group_split {i j : V} (neg : φ s(i,j) < 0) (hf : C.Covered φ)
    (h : r C φ i ≤ r C φ j) :
    C.order*charge C φ i j =
       sizeR (C.link i j)*d C φ j +
       sizeR (C.redLeft φ j i)*(d C φ i-d C φ j) +
       ∑ k ∈ group C φ i j, d C φ k := by
  have pos : 0 < r C φ i ∨ ¬ C.graph.Adj i j := by
    by_cases e : C.graph.Adj i j
    · exact .inl (div_pos (C.redDegree_pos φ e neg) (C.order_pos i))
    exact .inr e
  have eq (k : V) (hk : k ∈ C.link i j) :
      rate C φ i j k = d C φ j +
        (if k ∈ C.redLeft φ j i then d C φ i-d C φ j else 0) +
        (if k ∈ group C φ i j then d C φ k else 0) := by
    have t := C.mem_link.mp hk
    have t' := (C.tri_swap_left i j k).mp t
    have ht := hf i j k t
    have p := pos.resolve_right (not_not.mpr (C.tri_adj t).1)
    have dm : d C φ j ≤ d C φ i := by
      simpa only [one_div,d] using one_div_le_one_div_of_le p h
    simp only [rate,fee,ite_eq_left neg,min_eq_right dm,group,mem_union,C.mem_redLeft,t,t',
      true_and,show s(k,i) = s(i,k) from Sym2.eq_swap]
    by_cases a : φ s(i,k) < 0 <;> by_cases b : φ s(j,k) < 0 <;>
      simp [a,b]; linarith
  have sb : C.redLeft φ j i ⊆ C.link i j := by
    rw [C.link_comm]
    exact inter_subset_left
  have sg : group C φ i j ⊆ C.link i j := union_subset inter_subset_left sb
  unfold charge
  rw [mul_div_cancel₀ _ (C.order_pos i).ne',sum_congr rfl eq,sum_add_distrib,sum_add_distrib,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sb,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sg,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  rfl

private lemma harmonic {M t z y : ℝ} (hy : 0 ≤ y) (ht : 0 < t) (tu : t < 1)
    (h : z^2 ≤ M+y) :
    (1+z)^2/(1+y)-2 ≤ M*t⁻¹ + (M+t-1)*((1+y-t)⁻¹-t⁻¹) := by
  have a : 0 < 1+y-t := by linarith
  have b : 0 < 1+y := by linarith
  calc
    _ ≤ z^2/(1+y-t)+1/t-2 := by
      field_simp
      linarith only [sq_nonneg (1+y-t-t*z)]
    _ ≤ (M+y)/(1+y-t)+1/t-2 := by gcongr
    _ = _ := by rw [← one_div,← one_div]; field_simp; ring

private lemma red_sum (hd : C.Dense x y) (hf : C.Covered φ) (i j : V)
    (hj : j ∈ C.redNbrs φ i) : r C φ i + r C φ j ≤ 1+y := by
  obtain ⟨ij,ng⟩ := (C.mem_redNbrs φ).mp hj
  unfold r
  rw [← add_div]
  exact (div_le_iff₀ (C.order_pos i)).mpr (C.redDegree_add_le φ hd hf ij ng)

private lemma join_bound (A B : Finset V) : sizeR A + sizeR B - C.order ≤ sizeR (A ∩ B) := by
  have b := card_union_add_card_inter A B
  have h : sizeR (A ∪ B)+sizeR (A ∩ B)=sizeR A+sizeR B := by unfold sizeR; exact_mod_cast b
  have k : sizeR (A ∪ B) ≤ C.order := Nat.cast_le.mpr (card_le_univ _)
  linarith only [h,k]

private lemma joint (hd : C.Dense x y) (hf : C.Covered φ) (hy : 0 ≤ y)
    (hn : 0 < C.order) (S : Finset V) (hp : ∀ i ∈ S, 0 < r C φ i)
    {z : ℝ} (hz : z^2 ≤ sizeR S / C.order + y) :
    (1+z)^2/(1+y)-2 ≤ (∑ i ∈ S, d C φ i)/C.order := by
  have yp : 0 < 1+y := by positivity
  by_cases low : ∀ i ∈ S, r C φ i ≤ (1+y)/2
  · have a (i : V) (hi : i ∈ S) : 2/(1+y) ≤ d C φ i := by
      rw [show 2/(1+y)=1/((1+y)/2) by field_simp]
      simpa only [one_div,d] using one_div_le_one_div_of_le (hp i hi) (low i hi)
    have k := sum_le_sum a
    rw [sum_const,nsmul_eq_mul] at k
    refine le_trans ?_ (div_le_div_of_nonneg_right k hn.le)
    change _ ≤ sizeR S * _ / _
    field_simp
    have h := (le_div_iff₀ hn).mp (show z^2-y ≤ sizeR S/C.order by linarith only [hz])
    linarith only [h,mul_nonneg (sq_nonneg (1-z)) hn.le]
  push Not at low
  obtain ⟨i,hi,g⟩ := low
  obtain ⟨k,hk,mx⟩ := S.exists_max_image (r C φ) ⟨i,hi⟩
  let t := r C φ k
  have tp : 0 < t := hp k hk
  have tu : t < 1 := (div_lt_one hn).mpr (C.redDegree_lt_order φ k)
  have dp : 0 ≤ (1+y-t)⁻¹-t⁻¹ := by
    apply sub_nonneg.mpr
    have a : 0 < 1+y-t := by linarith only [tu,hy]
    have b : 1+y-t ≤ t := by unfold t; linarith only [g,mx i hi]
    simpa only [one_div,d] using one_div_le_one_div_of_le a b
  have a (j : V) (hj : j ∈ S) :
      t⁻¹ + (if j ∈ C.redNbrs φ k then (1+y-t)⁻¹-t⁻¹ else 0) ≤ d C φ j := by
    split
    next h =>
      rw [add_sub_cancel]
      have b : r C φ j ≤ 1+y-t := by unfold t; linarith only [red_sum C hd hf k j h]
      simpa only [one_div,d] using one_div_le_one_div_of_le (hp j hj) b
    rw [add_zero]
    simpa only [one_div,d] using one_div_le_one_div_of_le (hp j hj) (mx j hj)
  have w := sum_le_sum a
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at w
  have j := join_bound C S (C.redNbrs φ k)
  have te : t*C.order = sizeR (C.redNbrs φ k) := div_mul_cancel₀ _ hn.ne'
  refine (harmonic hy tp tu hz).trans ?_
  apply (le_div_iff₀ hn).mpr
  rw [add_mul,mul_right_comm _ t⁻¹ C.order,mul_right_comm _ (_-_) C.order,
    sub_mul,add_mul,div_mul_cancel₀ _ hn.ne',te,one_mul]
  unfold sizeR at *
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right j dp)).trans w

private lemma link_lower (hd : C.Dense x y) (i j : V) (ij : C.graph.Adj i j) :
    C.degree i+C.degree j-(1+y)*C.order ≤ sizeR (C.link i j) := by
  have h : C.degree i+C.degree j-C.order ≤ sizeR (C.common i j) :=
    join_bound C (C.nbrs i) (C.nbrs j)
  have z : sizeR (C.missing i j)+sizeR (C.link i j) = sizeR (C.common i j) := by
    unfold sizeR
    exact_mod_cast C.missing_card_add_link i j
  have m : sizeR (C.missing i j) ≤ y*C.order := hd.missing i j ij
  linarith only [z,m,h]

private lemma left_lower (hd : C.Dense x y) (φ : Sym2 V → ℝ) {i j : V}
    (ij : C.graph.Adj i j) :
    max 0 (r C φ i-(x+y)) ≤ sizeR (C.redLeft φ i j)/C.order := by
  refine max_le (div_nonneg (Nat.cast_nonneg _) C.order_nonneg) ?_
  have hr := C.redLeft_card_lower_raw φ hd ij
  unfold r sizeR
  rw [sub_le_iff_le_add,div_le_iff₀ (C.order_pos i),add_mul,div_mul_cancel₀ _ (C.order_pos i).ne']
  linarith only [hr]

/-- Every red edge sees the whole reciprocal-degree budget on the union
    of its two red sides. -/
private lemma red_charge (hx : 0 ≤ x) (reg : 4*x+3*y ≤ 1) (hd : C.Dense x y) (hf : C.Covered φ) (hy : 0 ≤ y)
    {i j : V} (ij : C.graph.Adj i j) (neg : φ s(i,j) < 0)
    (ord : r C φ i ≤ r C φ j) :
    let u := r C φ i
    let v := r C φ j
    let a := max u (x+y)
    let b := max v (x+y)
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ y ≤ z^2 ∧ z^2 = a+b-2*x-y ∧
      (1-2*x-y)/v ≤ charge C φ i j ∧
      (1-x)/b+(z^2+x)/a+(1+z)^2/(1+y)-4 ≤ charge C φ i j := by
  let u := r C φ i
  let v := r C φ j
  let a := max u (x+y)
  let b := max v (x+y)
  let S := group C φ i j
  have hn := C.order_pos i
  have up : 0 < u := div_pos (C.redDegree_pos φ ij neg) hn
  have vp : 0 < v := up.trans_le ord
  have ap : 0 < a := up.trans_le (le_max_left _ _)
  have bp : 0 < b := vp.trans_le (le_max_left _ _)
  have rp : ∀ l ∈ S, 0 < r C φ l := by
    intro l hl
    have t (i j : V) (h : l ∈ C.redLeft φ i j) : 0 < r C φ l := by
      obtain ⟨tri,g⟩ := (C.mem_redLeft φ).mp h
      rw [show s(i,l)=s(l,i) from Sym2.eq_swap] at g
      exact div_pos (C.redDegree_pos φ (C.tri_adj tri).2.1.symm g) hn
    exact (mem_union.mp hl).elim (t i j) (t j i)
  have dis : Disjoint (C.redLeft φ i j) (C.redLeft φ j i) := by
    refine disjoint_left.mpr fun l h g => ?_
    obtain ⟨t,n⟩ := (C.mem_redLeft φ).mp h
    linarith only [hf i j l t,n,((C.mem_redLeft φ).mp g).2,neg]
  have size : sizeR S = sizeR (C.redLeft φ i j)+sizeR (C.redLeft φ j i) := by
    unfold S group sizeR
    exact_mod_cast card_union_of_disjoint dis
  let M := a+b-2*x-y
  have low : y ≤ M := by
    unfold M
    linarith only [show x+y ≤ a from le_max_right _ _,show x+y ≤ b from le_max_right _ _]
  have high : M ≤ 1 := by
    have uv : u+v ≤ 1+y := red_sum C hd hf i j ((C.mem_redNbrs φ).mpr ⟨ij,neg⟩)
    have vv : v ≤ 1 := ((div_lt_one hn).mpr (C.redDegree_lt_order φ j)).le
    unfold M a b
    simp only [max_def]
    have o : u ≤ v := ord
    split_ifs <;> linarith
  let z := Real.sqrt M
  have zz : z^2 = M := Real.sq_sqrt (hy.trans low)
  have lb : M ≤ sizeR S / C.order + y := by
    rw [size,add_div]
    have l := left_lower C hd φ ij
    have g := left_lower C hd φ ij.symm
    unfold M a b u v
    simp only [max_def] at l g ⊢
    split_ifs at l g ⊢ <;> linarith
  have rv : 0 ≤ u⁻¹-v⁻¹ := sub_nonneg.mpr (by
    simpa only [one_div,d] using one_div_le_one_div_of_le up ord)
  have c : charge C φ i j = sizeR (C.link i j)/C.order*v⁻¹+
      sizeR (C.redLeft φ j i)/C.order*(u⁻¹-v⁻¹)+(∑ l ∈ S, d C φ l)/C.order := by
    apply mul_left_cancel₀ hn.ne'
    rw [group_split C neg hf ord]
    unfold d S u v
    field_simp
  have minq : 1-2*x-y ≤ sizeR (C.link i j)/C.order :=
    (le_div_iff₀ hn).mpr (by linarith only [link_lower C hd i j ij,hd.degree i,hd.degree j])
  have c0 : (1-2*x-y)/v+(b-(x+y))*(u⁻¹-v⁻¹)+(∑ l ∈ S, d C φ l)/C.order ≤
      charge C φ i j := by
    have vl : b-(x+y) ≤ sizeR (C.redLeft φ j i)/C.order := by
      unfold b v
      have g := left_lower C hd φ ij.symm
      simp only [max_def] at g ⊢
      split_ifs at g ⊢ <;> linarith
    rw [c,div_eq_mul_inv (1-2*x-y)]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right minq (inv_pos.mpr vp).le)
      (mul_le_mul_of_nonneg_right vl rv)) le_rfl
  refine ⟨z,Real.sqrt_nonneg _,by nlinarith only [zz,high],by rw [zz]; exact low,zz,?_,?_⟩
  · refine le_trans ?_ c0
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr (le_max_right _ _)) rv)) (div_nonneg (sum_nonneg fun k _ => dnn C φ k) hn.le)
  have p := joint C hd hf hy hn S rp (zz.trans_le lb)
  have qq : 0 ≤ 1-2*x-y := by linarith
  have adj : (1-x)/b+(z^2+x)/a-2 = (1-2*x-y)/b+(b-(x+y))*(a⁻¹-b⁻¹) := by
    rw [zz]
    unfold M
    field_simp
    ring
  have cut : (1-x)/b+(z^2+x)/a-2 ≤ (1-2*x-y)/v+(b-(x+y))*(u⁻¹-v⁻¹) := by
    rw [adj]
    rcases le_total (x+y) v with h|h
    · unfold b
      rw [max_eq_left h]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub (show a⁻¹ ≤ u⁻¹ by simpa only [one_div,d] using one_div_le_one_div_of_le up (show u ≤ a from le_max_left _ _)) le_rfl)
        (sub_nonneg.mpr h))
    unfold b
    rw [max_eq_right h,sub_self,zero_mul,zero_mul]
    exact add_le_add (div_le_div_of_nonneg_left qq vp h) le_rfl
  change (1-x)/b+(z^2+x)/a+(1+z)^2/(1+y)-4 ≤ _
  linarith only [cut,c0,p]

private def clip (φ : Sym2 V → ℝ) (y : ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => if φ s(i,j) < 0 then
    min 1 ((1+y)/2*min (d C φ i) (d C φ j)) else 0,by
      intro i j
      dsimp only
      rw [show s(i,j)=s(j,i) from Sym2.eq_swap,min_comm (d C φ i)]⟩

private lemma clipped (hd : C.Dense x y) (hy : 0 ≤ y) (hs : 0 < σ)
    (bal : 4*x+3*y+σ = 1) (hf : C.Covered φ) :
    0 ≤ ∑ i, ∑ j ∈ C.nbrs i, (1+σ/(1+y)*clip C φ y s(i,j))*φ s(i,j) := by
  have yp : 0 < 1+y := by positivity
  have ep : 0 ≤ σ/(1+y) := by positivity
  have star (i : V) : (∑ j ∈ C.nbrs i, clip C φ y s(i,j)) ≤ (1+y)/2*C.order := by
    simp only [clip,Sym2.lift_mk,← sum_filter]
    have eq : (C.nbrs i).filter (fun j => φ s(i,j) < 0) = C.redNbrs φ i := by
      ext j
      simp only [mem_filter,C.mem_nbrs,C.mem_redNbrs]
    rw [eq]
    have k : (∑ j ∈ C.redNbrs φ i, min 1 ((1+y)/2*min (d C φ i) (d C φ j))) ≤
        ∑ _j ∈ C.redNbrs φ i, (1+y)/2*d C φ i :=
      sum_le_sum fun j _ => (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    refine k.trans ?_
    rw [sum_const,nsmul_eq_mul]
    change C.redDegree φ i * _ ≤ _
    have hn := C.order_pos i
    rcases (C.redDegree_nonneg φ i).eq_or_lt with t|t
    · rw [← t,zero_mul]; positivity
    unfold d r
    field_simp
    linarith
  have w := lifted_dual C (fun e => 1+σ/(1+y)*clip C φ y e) (by
    intro i j _
    apply le_add_of_nonneg_right
    apply mul_nonneg ep
    simp only [clip,Sym2.lift_mk]
    split
    · exact le_min zero_le_one (mul_nonneg (by positivity) (le_min (dnn C φ i) (dnn C φ j)))
    exact le_rfl) (by
      intro i j ij
      rw [← sum_filter,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum]
      change 2*(C.degree i+σ/(1+y)*∑ l ∈ C.nbrs i, clip C φ y s(i,l)) ≤ 3*sizeR (C.link i j)
      have h := mul_le_mul_of_nonneg_left (star i) ep
      rw [show σ/(1+y)*((1+y)/2*C.order)=σ/2*C.order by field_simp] at h
      linarith only [h,hd.degree i,hd.degree j,link_lower C hd i j ij,
        congrArg (· * C.order) bal]) φ hf
  simpa only [Complex.nbrs,sum_filter,Complex.edgeSum] using w

private def Scalar (σ k x y : ℝ) : Prop :=
  ∀ (a b z : ℝ), 0 < a → 0 < b → 1/5 ≤ z → z ≤ 1 → y ≤ z^2 →
    a+b=z^2+2*x+y →
    2*((3+σ)/(3-σ))+2*k*(2*(1+y)/(3-σ)-min 1 ((1+y)/2*b⁻¹)) ≤
        (1-x)/b+(z^2+x)/a+(1+z)^2/(1+y)-4

private lemma edge_estimate (hd : C.Dense x y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 1/5 ≤ σ) (hu : σ < 1) (bal : 4*x+3*y+σ=1)
    {k : ℝ} (hk : 0 ≤ k) (cert : Scalar σ k x y)
    (hf : C.Covered φ) {i j : V} (ij : C.graph.Adj i j) (ng : φ s(i,j) < 0)
    (ord : r C φ i ≤ r C φ j) :
    2*((3+σ)/(3-σ))+2*k*(2*(1+y)/(3-σ)-clip C φ y s(i,j)) ≤ charge C φ i j := by
  have up : 0 < r C φ i := div_pos (C.redDegree_pos φ ij ng) (C.order_pos i)
  have vp := up.trans_le ord
  have sp : 0 < 3-σ := by linarith
  let a := max (r C φ i) (x+y)
  let b := max (r C φ j) (x+y)
  have vb : r C φ j ≤ b := le_max_left _ _
  have bp := vp.trans_le vb
  have ap : 0 < a := up.trans_le (le_max_left _ _)
  obtain ⟨z,hz,h1,h2,h3,q,l⟩ := red_charge C hx (by linarith) hd hf hy ij ng ord
  have eq : a+b=z^2+2*x+y := by unfold a b; linarith only [h3]
  have dm : d C φ j ≤ d C φ i := by
    simpa only [one_div,d] using one_div_le_one_div_of_le up ord
  have cl : min 1 ((1+y)/2*b⁻¹) ≤ clip C φ y s(i,j) := by
    simp only [clip,Sym2.lift_mk,ite_eq_left ng,min_eq_right dm]
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
      (by simpa only [one_div,d] using one_div_le_one_div_of_le vp vb) (by positivity))
  rcases le_total (1/5) z with h|h
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl cl) (by positivity))) ((cert a b z ap bp h h1 h2 eq).trans l)
  have z2 : z^2 ≤ 1/25 := by nlinarith only [h,hz]
  have b0 : b ≤ (1+y)/2 := by linarith only [eq,bal,hs,hy,z2,show x+y ≤ a from le_max_right _ _]
  have cl1 : 2*(1+y)/(3-σ) ≤ clip C φ y s(i,j) := by
    refine le_trans (b := 1) ((div_le_iff₀ sp).mpr (by linarith)) (le_trans (le_min le_rfl ?_) cl)
    rw [← div_eq_mul_inv]
    exact (one_le_div bp).mpr b0
  refine (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ 2*k) (sub_nonpos.mpr cl1))).trans (le_trans ?_ q)
  have b1 : 4*r C φ j ≤ 1-σ+5/25 := by
    linarith only [eq,z2,hy,vb,bal,show x+y ≤ a from le_max_right _ _]
  have b2 : 1+σ-1/25 ≤ 2*(1-2*x-y) := by linarith only [bal,hy]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ sp vp).mpr
  linarith only [mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ 3+σ),
    mul_le_mul_of_nonneg_left b2 sp.le,hs]

private lemma disc (hs : 0 < σ) (sm : σ ≤ 53/250) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bal : 4*x+3*y+σ=1) :
    let L := 3+σ
    let g := 1-2*y-σ
    let t := (1+y)/2
    ((1+t)*L+g*(x+y))^2 ≤ 4*t*(L+g)*L := by
  have ds (b : ℝ) (p : 0 ≤ b) (u : b ≤ 1) :
      0 ≤ -4*σ^4-52*σ^3*b-177*σ^2*b^2-52*σ*b^3-4*b^4-440*σ^3-312*σ^2*b-
        726*σ*b^2-44*b^3-2724*σ^2+1500*σ*b-1113*b^2-2720*σ+2320*b+704 := by
    have s2 := pow_le_pow_left₀ hs.le sm 2
    have s3 := pow_le_pow_left₀ hs.le sm 3
    have s4 := pow_le_pow_left₀ hs.le sm 4
    have b2 : b^2 ≤ b := by nlinarith
    have b3 : b^3 ≤ b := by nlinarith only [b2,mul_le_mul_of_nonneg_right b2 p]
    have b4 : b^4 ≤ b := by nlinarith only [b2,mul_le_mul_of_nonneg_right b3 p]
    linarith only [sm,s2,s3,s4,b2,b3,b4,p,mul_nonneg hs.le p,
      mul_le_mul_of_nonneg_right s3 p,mul_le_mul_of_nonneg_right s2 p,
      mul_le_mul s2 b2 (sq_nonneg b) (by norm_num),
      mul_le_mul sm b3 (by positivity) (by norm_num),mul_le_mul sm b2 (sq_nonneg b) (by norm_num)]
  dsimp only
  rw [show y=(1-σ-4*x)/3 by linarith]
  linarith only [ds (4*x) (by positivity) (by linarith)]

private lemma small (hs : 0 < σ) (sm : σ ≤ 53/250) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bal : 4*x+3*y+σ=1) (hd : C.Dense x y) (b : Sym2 V → ℝ)
    (hb : ∀ i j, C.graph.Adj i j → |b s(i,j)-1| ≤ σ/3) :
    ∃ w : Finset V → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ C.faces → w T = 0) ∧
      ∀ i j, C.graph.Adj i j → ∑ T ∈ C.faces with i ∈ T ∧ j ∈ T, w T = b s(i,j) := by
  let L := 3+σ
  let g := 1-2*y-σ
  let t := (1+y)/2
  have lp : 0 < L := by unfold L; positivity
  have gp : 0 ≤ g := by unfold g; linarith
  have tp : 0 < t := by unfold t; positivity
  have ep := div_nonneg gp lp.le
  refine robust_parametric C hd (by linarith) hs.le tp ep
    ((div_le_one lp).mpr (by unfold g L; linarith)) le_rfl (by unfold t; linarith) ?_ b ?_
  · intro n u
    have q : ((1+t)*L+g*(x+y))^2 ≤ 4*t*(L+g)*L := disc hs sm hx hy bal
    rw [div_mul_eq_mul_div g L,div_mul_eq_mul_div (g*u) L]
    apply (le_div_iff₀ lp).mpr
    apply le_of_mul_le_mul_left _ (show 0 < L+g by positivity)
    linarith only [sq_nonneg (2*(L+g)*u-((1+t)*L+g*(x+y))*n),
      mul_le_mul_of_nonneg_right q (sq_nonneg n)]
  intro i j ij
  refine (hb i j ij).trans (le_of_eq ?_)
  have den : 0 < 4*t+σ*(1+g/L) := by positivity
  apply (eq_div_iff den.ne').mpr
  unfold t
  field_simp
  unfold L g
  ring

private lemma large (hs : 1/5 ≤ σ) (hu : σ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bal : 4*x+3*y+σ=1) (hd : C.Dense x y)
    {k : ℝ} (hk : 0 ≤ k) (cert : Scalar σ k x y)
    (b : Sym2 V → ℝ) (hb : ∀ i j, C.graph.Adj i j → |b s(i,j)-1| ≤ σ/3) :
    ∃ w : Finset V → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ C.faces → w T = 0) ∧
      ∀ i j, C.graph.Adj i j → ∑ T ∈ C.faces with i ∈ T ∧ j ∈ T, w T = b s(i,j) := by
  have sp : 0 < σ := by linarith
  have lp : 0 < 3-σ := by linarith
  let h := 2*σ/(3-σ)
  have hp : 0 < h := by unfold h; positivity
  refine C.weights_of_negative_dual h hp.le ?_ b (fun i j ij => (hb i j ij).trans (le_of_eq ?_))
  · intro φ hf
    let γ := 2*k*(1+y)/σ
    have gn : 0 ≤ γ := by unfold γ; positivity
    have red (i j : V) (ij : C.graph.Adj i j) (ng : φ s(i,j) < 0) :
        2*((3+σ)/(3-σ))+2*k*(2*(1+y)/(3-σ)-clip C φ y s(i,j)) ≤ charge C φ i j := by
      rcases le_total (r C φ i) (r C φ j) with o|o
      · exact edge_estimate C hd hx hy hs hu bal hk cert hf ij ng o
      rw [charge_sym,show s(i,j)=s(j,i) from Sym2.eq_swap]
      exact edge_estimate C hd hx hy hs hu bal hk cert hf ij.symm
        (by rwa [show s(j,i)=s(i,j) from Sym2.eq_swap]) o
    have est (i j : V) (hj : j ∈ C.nbrs i) :
        φ s(i,j)*charge C φ i j + γ*((1+σ/(1+y)*clip C φ y s(i,j))*φ s(i,j)) ≤
        (2+γ)*(φ s(i,j)-h*max (-φ s(i,j)) 0) := by
      rcases lt_or_ge (φ s(i,j)) 0 with n|n
      · rw [max_eq_left (by linarith : 0 ≤ -φ s(i,j))]
        have idn : (2+γ)*(1+h)-γ*(1+σ/(1+y)*clip C φ y s(i,j)) =
            2*((3+σ)/(3-σ))+2*k*(2*(1+y)/(3-σ)-clip C φ y s(i,j)) := by
          unfold γ h
          have yp : 0 < 1+y := by positivity
          field_simp
          ring
        have z := red i j (C.mem_nbrs.mp hj) n
        rw [← idn] at z
        linarith only [mul_le_mul_of_nonpos_left z n.le]
      rw [max_eq_right (neg_nonpos.mpr n)]
      simp only [clip,Sym2.lift_mk,ite_eq_right (not_lt.mpr n)]
      linarith only [mul_le_mul_of_nonneg_left (blue_cost C φ i j n) n]
    have all := sum_le_sum (s := univ) fun i _ => sum_le_sum (est i)
    simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at all
    have w := (add_nonneg (paid C hf) (mul_nonneg gn (clipped C hd hy sp bal hf))).trans all
    have q := sub_nonneg.mp (nonneg_of_mul_nonneg_right w (by positivity : 0 < 2+γ))
    simpa only [Complex.nbrs,sum_filter,Complex.edgeSum] using q
  have den : 0 < 2+h := by positivity
  apply (eq_div_iff den.ne').mpr
  unfold h
  field_simp
  ring

namespace Poly
private structure Ops (α : Type) where
  nil : α
  plus : α → α → α
  times : α → α → α
  ok : α → Bool

private structure Sound {α : Type} (o : Ops α) (f : α → ℝ) : Prop where
  nil : f o.nil = 0
  plus : ∀ a b, f (o.plus a b) = f a + f b
  times : ∀ a b, f (o.times a b) = f a * f b
  ok : ∀ a, o.ok a = true → 0 ≤ f a

variable {α : Type} (o : Ops α) (f : α → ℝ) (x : ℝ)
private def plus : List α → List α → List α
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => o.plus a b :: plus as bs
private def times : List α → List α → List α
  | [], _ => []
  | a::as, bs => plus o (bs.map (o.times a)) (o.nil :: times as bs)
private def up : Ops (List α) := ⟨[], plus o, times o, fun as => as.all o.ok⟩
private def ev : List α → ℝ
  | [] => 0
  | a::as => f a + x * ev as

private lemma sound_up (h : Sound o f) (hx : 0 ≤ x) : Sound (up o) (ev f x) := by
  have add (as bs : List α) : ev f x (plus o as bs) = ev f x as + ev f x bs := by
    induction as generalizing bs with
    | nil => simp [plus,ev]
    | cons a as ih =>
      cases bs with
      | nil => simp [plus,ev]
      | cons b bs => rw [plus,ev,ev,ev,h.plus,ih]; ring
  have sc (a : α) (bs : List α) : ev f x (bs.map (o.times a)) = f a * ev f x bs := by
    induction bs with
    | nil => simp [ev]
    | cons b bs ih => rw [List.map_cons,ev,h.times,ih,ev]; ring
  refine ⟨rfl,add,?_,?_⟩
  · intro as bs
    change ev f x (times o as bs) = _
    induction as with
    | nil => simp [times,ev]
    | cons a as ih => rw [times,add,sc,ev,h.nil,ih,ev]; ring
  intro as
  change as.all o.ok = true → _
  induction as with
  | nil => simp [ev]
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true,ev]
    exact fun t => add_nonneg (h.ok a t.1) (mul_nonneg hx (ih t.2))

private def io : Ops ℤ := ⟨0, (·+·), (·*·), fun a => decide (0 ≤ a)⟩
private lemma sound_int : Sound io (fun i => (i:ℝ)) := by
  constructor <;> simp [io]

private abbrev P := List (List (List ℤ))
private def op := up (up (up io))
private def val (q t w : ℝ) := ev (ev (ev (fun i : ℤ => (i:ℝ)) w) t) q
private lemma correct {q t w : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    Sound op (val q t w) :=
  sound_up _ _ _ (sound_up _ _ _ (sound_up _ _ _ sound_int hw) ht) hq

private def co (n : ℤ) : P := [[[n]]]
private def X : P := [[],[[1]]]
private def Y : P := [[[],[1]]]
private def Z : P := [[[0,1]]]
private def plusP := op.plus
private def timesP := op.times
private def negP (a : P) := timesP (co (-1)) a
private def minusP (a b : P) := plusP a (negP b)
local infixl:65 " +ₚ " => plusP
local infixl:65 " -ₚ " => minusP
local infixl:70 " *ₚ " => timesP
private def sq (a : P) := a *ₚ a

/- Coordinates are scaled by 1200, 120 and 400. -/
private def test (sl su tl tu zl zu k j : ℤ) (mode : Bool) : P :=
  let D := co 1200 *ₚ (co 1 +ₚ X)
  let S := co sl +ₚ co su *ₚ X
  let E := co 1440 *ₚ (co 1 +ₚ Y)
  let F := co 400 *ₚ (co 1 +ₚ Z)
  let z := co zl +ₚ co zu *ₚ Z
  let x := (D -ₚ S) *ₚ (co (3*tl) +ₚ co (3*tu) *ₚ Y)
  let y := (D -ₚ S) *ₚ (co (4*(120-tl)) +ₚ co (4*(120-tu)) *ₚ Y)
  let A := D *ₚ E +ₚ y
  let B := co 3 *ₚ D -ₚ S
  let N := (co 90 *ₚ D -ₚ co 10 *ₚ S) *ₚ E +ₚ co (2*k) *ₚ
    (co (j-1) *ₚ B *ₚ E +ₚ co 2 *ₚ A)
  let f := co 5 *ₚ (D *ₚ E -ₚ x) +ₚ co (j*k) *ₚ A
  let g := sq z *ₚ D *ₚ E +ₚ x *ₚ sq F
  let H := (sq z *ₚ D *ₚ E +ₚ (co 2 *ₚ x +ₚ y) *ₚ sq F) *ₚ
    (N *ₚ A *ₚ sq F -ₚ co 5 *ₚ B *ₚ sq (F +ₚ z) *ₚ D *ₚ sq E) -ₚ
    (f *ₚ sq F +ₚ co 5 *ₚ g) *ₚ B *ₚ A *ₚ E *ₚ sq F
  if mode then co 20 *ₚ sq (B *ₚ A) *ₚ f *ₚ g *ₚ sq (E *ₚ F *ₚ sq F) -ₚ sq H
  else negP H

end Poly

open SimpleGraph
private lemma dual_necessary (C : Complex V) (φ b : Sym2 V → ℝ) (hf : C.Covered φ)
    (w : Finset V → ℝ) (hw : ∀ T, 0 ≤ w T)
    (load : ∀ u v, C.graph.Adj u v →
      ∑ T ∈ C.faces with u ∈ T ∧ v ∈ T, w T = b s(u,v)) :
    0 ≤ ∑ i, ∑ j ∈ C.nbrs i, b s(i,j)*φ s(i,j) := by
  let P (i j : V) (T : Finset V) := if i ∈ T ∧ j ∈ T then φ s(i,j) else 0
  have face (T : Finset V) (hT : T ∈ C.faces) :
      0 ≤ ∑ i, ∑ j ∈ C.nbrs i, P i j T := by
    have eq (i : V) : (∑ j ∈ C.nbrs i, P i j T) =
        if i ∈ T then (∑ j ∈ T, if C.graph.Adj i j then φ s(i,j) else 0) else 0 := by
      by_cases hi : i ∈ T
      · simp only [P,hi,true_and,↓reduceIte,← sum_filter,Complex.nbrs]
        rw [filter_mem_eq_inter]
        congr 1
        ext j
        simp [and_comm]
      simp [P,hi]
    simp_rw [eq]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    obtain ⟨i,j,k,_,_,_,rfl⟩ := card_eq_three.mp (C.face_valid T hT).2
    obtain ⟨ij,ik,jk⟩ := C.tri_adj hT
    have h1 : i ∉ ({j,k} : Finset V) := by simp [ij.ne,ik.ne]
    have h2 : j ∉ ({k} : Finset V) := by simp [jk.ne]
    simp only [sum_insert h1,sum_insert h2,sum_singleton]
    simp [ij,ik,jk,ij.symm,ik.symm,jk.symm,show s(j,i) = s(i,j) from Sym2.eq_swap,
      show s(k,i) = s(i,k) from Sym2.eq_swap,show s(k,j) = s(j,k) from Sym2.eq_swap]
    linarith only [hf i j k hT]
  have a (i j : V) (h : j ∈ C.nbrs i) :
      b s(i,j)*φ s(i,j) = ∑ T ∈ C.faces, w T * P i j T := by
    rw [← load i j (C.mem_nbrs.mp h),sum_mul,sum_filter]
    simp only [P,mul_ite,mul_zero]
  have eq (i : V) : (∑ j ∈ C.nbrs i, b s(i,j)*φ s(i,j)) =
      ∑ T ∈ C.faces, w T * ∑ j ∈ C.nbrs i, P i j T := by
    rw [sum_congr rfl (a i),sum_comm]
    simp only [mul_sum]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_nonneg fun T hT => ?_
  rw [← mul_sum]
  exact mul_nonneg (hw _) (face T hT)

private abbrev Vertex (m : ℕ) := Bool × Fin m
variable {m : ℕ}
private abbrev skeleton (m : ℕ) : SimpleGraph (Vertex m) := ⊤
private def host (m : ℕ) : Complex (Vertex m) where
  graph := skeleton m
  faces := univ.filter ((skeleton m).IsNClique 3)
  face_valid _ h := (mem_filter.mp h).2

private def tag (a b : ℝ) : Sym2 (Vertex m) → ℝ :=
  Sym2.lift ⟨fun i j => if i.1 = j.1 then a else b,by
    intro i j
    dsimp only
    simp only [eq_comm (a := i.1)]⟩

private lemma counts (i : Vertex m) (a b : ℝ) :
    (∑ j ∈ (host m).nbrs i, tag a b s(i,j)) = ((m:ℝ)-1)*a+m*b := by
  have eq : (host m).nbrs i = univ.erase i := by
    ext j
    simp [Complex.nbrs,host,skeleton,ne_comm]
  rw [eq,← add_left_inj (tag a b s(i,i)),sum_erase_add _ _ (mem_univ _)]
  simp only [Vertex,tag,Sym2.lift_mk,Fintype.sum_prod_type]
  cases i.1 <;> simp <;> ring

private lemma dense (hm : 0 < m) :
    (host m).Dense (1/(2*m:ℝ)) 0 := by
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  constructor
  · intro i
    have b := counts i 1 1
    have eq (u v : Vertex m) : tag 1 1 s(u,v) = 1 := by simp [tag]
    simp only [eq,sum_const,nsmul_eq_mul,mul_one] at b
    change _ ≤ (((host m).nbrs i).card : ℝ)
    rw [b]
    simp only [Complex.order,Vertex,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  intro i j ij
  have eq : (host m).missing i j = ∅ := by
    refine eq_empty_of_forall_notMem fun k hk => ?_
    obtain ⟨a,b⟩ := mem_sdiff.mp hk
    apply b
    rw [Complex.mem_link]
    change {i,j,k} ∈ univ.filter ((skeleton m).IsNClique 3)
    exact mem_filter.mpr ⟨mem_univ _,is3Clique_triple_iff.mpr ⟨ij,(host m).mem_common.mp a⟩⟩
  simp [eq]

private lemma necessary (hm : 0 < m) (r : ℝ) (w : Finset (Vertex m) → ℝ)
    (hw : ∀ T, 0 ≤ w T)
    (load : ∀ i j, (host m).graph.Adj i j →
      ∑ T ∈ (host m).faces with i ∈ T ∧ j ∈ T, w T = tag (1-r) (1+r) s(i,j)) :
    r ≤ 1/3 := by
  have cov : (host m).Covered (tag 2 (-1)) := by
    intro i j k _
    simp only [tag,Sym2.lift_mk]
    cases i.1 <;> cases j.1 <;> cases k.1 <;> norm_num
  have b := dual_necessary _ _ _ cov w hw load
  have eq (i j : Vertex m) : tag (1-r) (1+r) s(i,j) * tag 2 (-1) s(i,j) =
      tag ((1-r)*2) ((1+r)*(-1)) s(i,j) := by
    simp only [tag,Sym2.lift_mk]
    split <;> rfl
  simp_rw [eq,counts] at b
  rw [sum_const,nsmul_eq_mul,card_univ] at b
  have n : 0 < (Fintype.card (Vertex m) : ℝ) := by
    simp only [Vertex,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    positivity
  by_contra! t
  have a : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [nonneg_of_mul_nonneg_right b n,
    mul_nonneg (by linarith : 0 ≤ 3*(m:ℝ)-2) (by linarith : 0 ≤ r-1/3)]

public theorem complete_upper (hu : σ < 1) {ρ : ℝ} (box : BoxRadius σ ρ) : ρ ≤ 1/3 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2/(1-σ))
  have p : 0 < 1-σ := by linarith
  have mp : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have mn : 0 < m := by exact_mod_cast mp
  have h : 4*(1/(2*m:ℝ))+3*0+σ ≤ 1 := by
    field_simp
    linarith only [(div_lt_iff₀ p).mp hm]
  obtain ⟨w,hw,_,load⟩ := box.2 _ (dense mn) (by positivity) le_rfl h (tag (1-ρ) (1+ρ)) (by
    intro i j _
    simp only [tag,Sym2.lift_mk]
    split <;> apply abs_le.mpr <;> constructor <;> linarith only [box.1])
  exact necessary mn ρ w hw load

private def lhs (s x y z k j : ℝ) :=
  (z^2+2*x+y)*((18-2*s+2*k*((j-1)*(3-s)+2*(1+y)))*(1+y)-(3-s)*(1+z)^2)-
    ((1-x+j*k*(1+y))+(z^2+x))*((3-s)*(1+y))

private def target (s x y z k j : ℝ) (mode : Bool) :=
  if mode then 4*((3-s)*(1+y))^2*(1-x+j*k*(1+y))*(z^2+x)-(lhs s x y z k j)^2
  else -lhs s x y z k j

private def scaled (D S E F z x y k j : ℝ) (mode : Bool) :=
  let A := D*E+y
  let B := 3*D-S
  let N := (90*D-10*S)*E+2*k*((j-1)*B*E+2*A)
  let f := 5*(D*E-x)+j*k*A
  let g := z^2*D*E+x*F^2
  let H := (z^2*D*E+(2*x+y)*F^2)*(N*A*F^2-5*B*(F+z)^2*D*E^2)-
    (f*F^2+5*g)*B*A*E*F^2
  if mode then 20*(B*A)^2*f*g*(E*F*F^2)^2-H^2 else -H

namespace Poly
private lemma eval_test (sl su tl tu zl zu k j : ℤ) (mode : Bool) {q t w : ℝ}
    (hq : 0 ≤ q) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (ok : op.ok (test sl su tl tu zl zu k j mode) = true) :
    0 ≤ scaled (1200*(1+q)) (sl+su*q) (1440*(1+t)) (400*(1+w)) (zl+zu*w)
      ((1200*(1+q)-(sl+su*q))*(3*tl+3*tu*t))
      ((1200*(1+q)-(sl+su*q))*(4*(120-tl)+4*(120-tu)*t)) k j mode := by
  have h := correct hq ht hw
  have a := h.ok _ ok
  have c (n : ℤ) : val q t w (co n) = n := by simp [val,co,ev]
  have r1 : val q t w X = q := by simp [val,X,ev]
  have r2 : val q t w Y = t := by simp [val,Y,ev]
  have r3 : val q t w Z = w := by simp [val,Z,ev]
  simp only [test,sq,minusP,negP,plusP,timesP,apply_ite (val q t w),h.plus,h.times,
    c,r1,r2,r3,Int.cast_neg,Int.cast_one,Int.cast_ofNat,Int.cast_mul,Int.cast_sub,
    neg_one_mul,← sub_eq_add_neg] at a
  simpa only [scaled,pow_two] using a
end Poly

private lemma scale_ok {D E F s x y z k j : ℝ} {mode : Bool}
    (hd : 0 < D) (he : 0 < E) (hf : 0 < F)
    (ok : 0 ≤ scaled D (s*D) E F (z*F) (x*(D*E)) (y*(D*E)) (5*k) j mode) :
    0 ≤ target s x y z k j mode := by
  let A := D*E+y*(D*E)
  let B := 3*D-s*D
  let f := 5*(D*E-x*(D*E))+j*(5*k)*A
  let g := (z*F)^2*D*E+x*(D*E)*F^2
  let N := (90*D-10*(s*D))*E+2*(5*k)*((j-1)*B*E+2*A)
  let R := 5*D^3*E^3*F^4
  have hp : 0 < R := by unfold R; positivity
  have hh : ((z*F)^2*D*E+(2*(x*(D*E))+y*(D*E))*F^2)*
      (N*A*F^2-5*B*(F+z*F)^2*D*E^2)-(f*F^2+5*g)*B*A*E*F^2 =
      R*lhs s x y z k j := by unfold lhs N f g B A R; ring
  have gg : 20*(B*A)^2*f*g*(E*F*F^2)^2 =
      R^2*(4*((3-s)*(1+y))^2*(1-x+j*k*(1+y))*(z^2+x)) := by unfold f g A B R; ring
  unfold scaled at ok
  dsimp only at ok
  rw [hh,gg,mul_pow R,← mul_sub,← mul_neg] at ok
  unfold target
  split <;> split at ok <;> first | contradiction | skip
  · exact nonneg_of_mul_nonneg_right ok (by positivity)
  exact nonneg_of_mul_nonneg_right ok hp

private lemma extend {l u a b c d : ℝ} (p : ℝ → ℝ → ℝ → ℝ)
    (pc : ∀ i j k : ℝ, Continuous (fun t : ℝ => p t j k) ∧
      Continuous (fun t : ℝ => p i t k) ∧ Continuous (fun t : ℝ => p i j t))
    (hl : l < u) (ha : a < b) (hc : c < d)
    (test : ∀ i ∈ Set.Ico l u, ∀ j ∈ Set.Ico a b, ∀ k ∈ Set.Ico c d, 0 ≤ p i j k)
    (i j k : ℝ) (hi : i ∈ Set.Icc l u) (hj : j ∈ Set.Icc a b) (hk : k ∈ Set.Icc c d) :
    0 ≤ p i j k := by
  have go {x y t : ℝ} (f : ℝ → ℝ) (cf : Continuous f) (xy : x < y)
      (h : t ∈ Set.Icc x y) (g : ∀ v ∈ Set.Ico x y, 0 ≤ f v) : 0 ≤ f t := by
    have sb : Set.Ico x y ⊆ {v | 0 ≤ f v} := fun _ hv => g _ hv
    have cl := closure_minimal sb (isClosed_le continuous_const cf)
    rw [closure_Ico xy.ne] at cl
    exact cl h
  refine go (fun u => p u j k) (pc i j k).1 hl hi fun u hu => ?_
  refine go (fun v => p u v k) (pc u j k).2.1 ha hj fun v hv => ?_
  exact go _ (pc u v k).2.2 hc hk (test u hu v hv)

private lemma param {l u a : ℝ} (h : a ∈ Set.Ico l u) :
    ∃ t : ℝ, 0 ≤ t ∧ l+u*t=a*(1+t) := by
  have p := sub_pos.mpr h.2
  refine ⟨(a-l)/(u-a),div_nonneg (sub_nonneg.mpr h.1) p.le,?_⟩
  field_simp
  ring

private lemma leaf {sl su tl tu zl zu k j : ℤ} {mode : Bool}
    (hs : (sl:ℝ) < su) (ht : (tl:ℝ) < tu) (hz : (zl:ℝ) < zu)
    (ok : Poly.op.ok (Poly.test sl su tl tu zl zu k j mode) = true)
    {s t z : ℝ} (hsb : 1200*s ∈ Set.Icc (sl:ℝ) su)
    (it : 120*t ∈ Set.Icc (tl:ℝ) tu) (iz : 400*z ∈ Set.Icc (zl:ℝ) zu) :
    0 ≤ target s ((1-s)*t/4) ((1-s)*(1-t)/3) z (k/5) j mode := by
  let p (i u v : ℝ) := target (i/1200) ((1-i/1200)*(u/120)/4)
    ((1-i/1200)*(1-u/120)/3) (v/400) (k/5) j mode
  have pc (i u v : ℝ) : Continuous (fun x => p x u v) ∧
      Continuous (fun x => p i x v) ∧ Continuous (fun x => p i u x) := by
    cases mode <;> simp only [p,target,lhs,Bool.false_eq_true,↓reduceIte] <;>
      exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
  suffices h : 0 ≤ p (1200*s) (120*t) (400*z) by
    simpa only [p,mul_div_cancel_left₀ _ (by norm_num : (1200:ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by norm_num : (120:ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by norm_num : (400:ℝ) ≠ 0)] using h
  refine extend p pc hs ht hz ?_ _ _ _ hsb it iz
  intro i hi u hu v hv
  obtain ⟨a,ha,h1⟩ := param hi
  obtain ⟨b,hb,h2⟩ := param hu
  obtain ⟨c,hc,h3⟩ := param hv
  have h := Poly.eval_test sl su tl tu zl zu k j mode ha hb hc ok
  rw [h1,h3,show 3*(tl:ℝ)+3*tu*b = 3*(u*(1+b)) by linarith only [h2],
    show 4*(120-(tl:ℝ))+4*(120-tu)*b = 4*(120-u)*(1+b) by linarith only [h2]] at h
  unfold p
  refine scale_ok (D := 1200*(1+a)) (E := 1440*(1+b)) (F := 400*(1+c))
    (by positivity) (by positivity) (by positivity) ?_
  convert h using 2 <;> ring

private def Evidence (s x y z k j : ℝ) : Prop :=
  0 ≤ target s x y z k j false ∨ 0 ≤ target s x y z k j true

private lemma from_evidence {a b z k j : ℝ}
    (hu : σ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (x1 : x ≤ 1)
    (hk : 0 ≤ k) (hj : 0 ≤ j)
    (ap : 0 < a) (bp : 0 < b) (eq : a+b=z^2+2*x+y)
    (cert : Evidence σ x y z k j) :
    4+2*((3+σ)/(3-σ))+2*k*(j-1+2*(1+y)/(3-σ)) ≤
      (1-x+j*k*(1+y))/b+(z^2+x)/a+(1+z)^2/(1+y) := by
  let L := (3-σ)*(1+y)
  let f := 1-x+j*k*(1+y)
  let g := z^2+x
  let H := lhs σ x y z k j
  have sp : 0 < 3-σ := by linarith
  have yp : 0 < 1+y := by positivity
  have lp : 0 < L := mul_pos sp yp
  have fp : 0 ≤ f := add_nonneg (by linarith) (by positivity)
  have gp : 0 ≤ g := by unfold g; positivity
  have bound : H ≤ L*(a*f/b+b*g/a) := by
    have p : 0 ≤ L*(a*f/b+b*g/a) := by positivity
    rcases cert with n|n
    · exact (neg_nonneg.mp (show 0 ≤ -H from n)).trans p
    have q : H^2 ≤ 4*L^2*f*g := sub_nonneg.mp n
    have h : (L*(a*f/b+b*g/a))^2-4*L^2*f*g = (L*(a*f/b-b*g/a))^2 := by
      have idn (a b t : ℝ) : (t*(a+b))^2-4*t^2*(a*b) = (t*(a-b))^2 := by ring
      rw [show 4*L^2*f*g = 4*L^2*(a*f/b*(b*g/a)) by field_simp]
      exact idn _ _ _
    nlinarith only [p,q,h,sq_nonneg (L*(a*f/b-b*g/a))]
  let K := 4+2*((3+σ)/(3-σ))+2*k*(j-1+2*(1+y)/(3-σ))
  have ex : H = L*((a+b)*(K-(1+z)^2/(1+y))-f-g) := by
    rw [eq]
    unfold H lhs K L f g
    field_simp
    ring
  rw [ex] at bound
  have q := le_of_mul_le_mul_left bound lp
  change K ≤ f/b+g/a+_
  apply le_of_mul_le_mul_left _ (add_pos ap bp)
  rw [mul_add _ (f/b+g/a),mul_add _ (f/b),add_mul a b (f/b),add_mul a b (g/a),mul_div_cancel₀ _ bp.ne',
    mul_div_cancel₀ _ ap.ne']
  rw [← mul_div_assoc a f,← mul_div_assoc b g]
  linarith only [q]

private lemma scalar_of {k : ℝ} (hu : σ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (x1 : x ≤ 1) (hk : 0 ≤ k)
    (test : ∀ z : ℝ, 1/5 ≤ z → z ≤ 1 → y ≤ z^2 →
      Evidence σ x y z k 0 ∧ (k = 0 ∨ Evidence σ x y z k 1)) :
    Scalar σ k x y := by
  intro a b z ap bp hz hz1 hyz eq
  obtain ⟨e,q⟩ := test z hz hz1 hyz
  have p := from_evidence hu hx hy x1 hk le_rfl ap bp eq e
  simp only [zero_mul,add_zero] at p
  rw [min_def]
  split
  · linarith only [p]
  rcases q with rfl|q
  · linarith only [p]
  have r := from_evidence hu hx hy x1 hk zero_le_one ap bp eq q
  simp only [div_eq_mul_inv] at r ⊢
  linarith only [r]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff0_3 : Poly.op.ok (Poly.test 240 360 30 60 120 160 5 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff0_4 : Poly.op.ok (Poly.test 240 360 0 60 160 240 5 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff0_5 : Poly.op.ok (Poly.test 240 360 60 120 80 240 5 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff0_6 : Poly.op.ok (Poly.test 240 360 0 120 240 320 5 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff0_7 : Poly.op.ok (Poly.test 240 360 0 120 320 400 5 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff1_1 : Poly.op.ok (Poly.test 240 360 0 120 80 400 5 1 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff2_1 : Poly.op.ok (Poly.test 360 672 0 120 80 240 4 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff2_2 : Poly.op.ok (Poly.test 360 672 0 120 240 400 4 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff3_2 : Poly.op.ok (Poly.test 360 672 0 30 120 160 4 1 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff3_3 : Poly.op.ok (Poly.test 360 672 30 60 80 160 4 1 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff3_4 : Poly.op.ok (Poly.test 360 672 0 60 160 240 4 1 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff3_5 : Poly.op.ok (Poly.test 360 672 0 60 240 400 4 1 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff3_6 : Poly.op.ok (Poly.test 360 672 60 120 80 400 4 1 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff4_1 : Poly.op.ok (Poly.test 672 936 0 120 80 160 0 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff4_2 : Poly.op.ok (Poly.test 936 1068 0 120 80 100 0 0 false ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff4_3 : Poly.op.ok (Poly.test 936 1068 0 120 100 120 0 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff4_4 : Poly.op.ok (Poly.test 1068 1200 0 120 80 120 0 0 false ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff4_5 : Poly.op.ok (Poly.test 936 1200 0 120 120 160 0 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff4_6 : Poly.op.ok (Poly.test 672 1200 0 120 160 240 0 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff4_7 : Poly.op.ok (Poly.test 672 1200 0 120 240 320 0 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff4_8 : Poly.op.ok (Poly.test 672 1200 0 120 320 360 0 0 true ) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private lemma coeff4_9 : Poly.op.ok (Poly.test 672 1200 0 120 360 400 0 0 true ) = true := by decide +kernel

private lemma region0 {s t z : ℝ} (hs : 240 ≤ 1200*s) (hu : 1200*s ≤ 360)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : 1/5 ≤ z) (hz1 : z ≤ 1)
    (dom : (1-s)*(1-t)/3 ≤ z^2) :
    Evidence s ((1-s)*t/4) ((1-s)*(1-t)/3) z (5/5) 0 := by
  rcases le_total (400*z) 240 with e0|e0
  · rcases le_total (120*t) 60 with e1|e1
    · rcases le_total (400*z) 160 with e2|e2
      · rcases le_total (120*t) 30 with e3|e3
        · exfalso
          have f : z^2 ≤ (160/400)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          linarith only [f,dom,mul_le_mul (show 1-(360/1200:ℝ) ≤ 1-s by linarith)
            (show 1-(30/120:ℝ) ≤ 1-t by linarith) (by norm_num) (by linarith)]
        · rcases le_total (400*z) 120 with e4|e4
          · exfalso
            have f : z^2 ≤ (120/400)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
            linarith only [f,dom,mul_le_mul (show 1-(360/1200:ℝ) ≤ 1-s by linarith)
              (show 1-(60/120:ℝ) ≤ 1-t by linarith) (by norm_num) (by linarith)]
          · apply Or.inr
            have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff0_3
              (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
            simp only [Int.cast_ofNat,Int.cast_zero] at val
            exact val
      · apply Or.inr
        have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff0_4
          (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
        simp only [Int.cast_ofNat,Int.cast_zero] at val
        exact val
    · apply Or.inr
      have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff0_5
        (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
      simp only [Int.cast_ofNat,Int.cast_zero] at val
      exact val
  · rcases le_total (400*z) 320 with e1|e1
    · apply Or.inr
      have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff0_6
        (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
      simp only [Int.cast_ofNat,Int.cast_zero] at val
      exact val
    · apply Or.inr
      have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff0_7
        (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
      simp only [Int.cast_ofNat,Int.cast_zero] at val
      exact val

private lemma region1 {s t z : ℝ} (hs : 240 ≤ 1200*s) (hu : 1200*s ≤ 360)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : 1/5 ≤ z) (hz1 : z ≤ 1)
    (_dom : (1-s)*(1-t)/3 ≤ z^2) :
    Evidence s ((1-s)*t/4) ((1-s)*(1-t)/3) z (5/5) 1 := by
  apply Or.inr
  have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff1_1
    (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
  simp only [Int.cast_ofNat,Int.cast_one] at val
  exact val

private lemma region2 {s t z : ℝ} (hs : 360 ≤ 1200*s) (hu : 1200*s ≤ 672)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : 1/5 ≤ z) (hz1 : z ≤ 1)
    (_dom : (1-s)*(1-t)/3 ≤ z^2) :
    Evidence s ((1-s)*t/4) ((1-s)*(1-t)/3) z (4/5) 0 := by
  rcases le_total (400*z) 240 with e0|e0
  · apply Or.inr
    have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff2_1
      (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
    simp only [Int.cast_ofNat,Int.cast_zero] at val
    exact val
  · apply Or.inr
    have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff2_2
      (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
    simp only [Int.cast_ofNat,Int.cast_zero] at val
    exact val

private lemma region3 {s t z : ℝ} (hs : 360 ≤ 1200*s) (hu : 1200*s ≤ 672)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : 1/5 ≤ z) (hz1 : z ≤ 1)
    (dom : (1-s)*(1-t)/3 ≤ z^2) :
    Evidence s ((1-s)*t/4) ((1-s)*(1-t)/3) z (4/5) 1 := by
  rcases le_total (120*t) 60 with e0|e0
  · rcases le_total (400*z) 240 with e1|e1
    · rcases le_total (400*z) 160 with e2|e2
      · rcases le_total (120*t) 30 with e3|e3
        · rcases le_total (400*z) 120 with e4|e4
          · exfalso
            have f : z^2 ≤ (120/400)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
            linarith only [f,dom,mul_le_mul (show 1-(672/1200:ℝ) ≤ 1-s by linarith)
              (show 1-(30/120:ℝ) ≤ 1-t by linarith) (by norm_num) (by linarith)]
          · apply Or.inr
            have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff3_2
              (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
            simp only [Int.cast_ofNat,Int.cast_one] at val
            exact val
        · apply Or.inr
          have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff3_3
            (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
          simp only [Int.cast_ofNat,Int.cast_one] at val
          exact val
      · apply Or.inr
        have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff3_4
          (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
        simp only [Int.cast_ofNat,Int.cast_one] at val
        exact val
    · apply Or.inr
      have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff3_5
        (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
      simp only [Int.cast_ofNat,Int.cast_one] at val
      exact val
  · apply Or.inr
    have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff3_6
      (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
    simp only [Int.cast_ofNat,Int.cast_one] at val
    exact val

private lemma region4 {s t z : ℝ} (hs : 672 ≤ 1200*s) (hu : 1200*s ≤ 1200)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : 1/5 ≤ z) (hz1 : z ≤ 1)
    (_dom : (1-s)*(1-t)/3 ≤ z^2) :
    Evidence s ((1-s)*t/4) ((1-s)*(1-t)/3) z (0/5) 0 := by
  rcases le_total (400*z) 240 with e0|e0
  · rcases le_total (400*z) 160 with e1|e1
    · rcases le_total (1200*s) 936 with e2|e2
      · apply Or.inr
        have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff4_1
          (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
        simp only [Int.cast_zero] at val
        exact val
      · rcases le_total (400*z) 120 with e3|e3
        · rcases le_total (1200*s) 1068 with e4|e4
          · rcases le_total (400*z) 100 with e5|e5
            · apply Or.inl
              have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff4_2
                (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
              simp only [Int.cast_zero] at val
              exact val
            · apply Or.inr
              have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff4_3
                (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
              simp only [Int.cast_zero] at val
              exact val
          · apply Or.inl
            have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff4_4
              (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
            simp only [Int.cast_zero] at val
            exact val
        · apply Or.inr
          have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff4_5
            (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
          simp only [Int.cast_zero] at val
          exact val
    · apply Or.inr
      have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff4_6
        (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
      simp only [Int.cast_zero] at val
      exact val
  · rcases le_total (400*z) 320 with e1|e1
    · apply Or.inr
      have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff4_7
        (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
      simp only [Int.cast_zero] at val
      exact val
    · rcases le_total (400*z) 360 with e2|e2
      · apply Or.inr
        have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff4_8
          (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
        simp only [Int.cast_zero] at val
        exact val
      · apply Or.inr
        have val := leaf (s := s) (t := t) (z := z) (by norm_num) (by norm_num) (by norm_num) coeff4_9
          (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith) (by constructor <;> push_cast <;> linarith)
        simp only [Int.cast_zero] at val
        exact val

private lemma scalar_exists (hs : 1/5 ≤ σ) (hu : σ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bal : 4*x+3*y+σ=1) : ∃ k : ℝ, 0 ≤ k ∧ Scalar σ k x y := by
  let t := 4*x/(1-σ)
  have p : 0 < 1-σ := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := (div_le_one p).mpr (by linarith)
  have ex : (1-σ)*t/4=x := by unfold t; field_simp
  have ey : (1-σ)*(1-t)/3=y := by rw [mul_sub]; linarith only [bal,ex]
  have x1 : x ≤ 1 := by linarith
  rcases le_total (1200*σ) 360 with a|a
  · refine ⟨5/5,by norm_num,scalar_of hu hx hy x1 (by norm_num) ?_⟩
    intro z hz hz1 dom
    rw [← ey] at dom
    rw [← ex,← ey]
    exact ⟨region0 (by linarith) a ht ht1 hz hz1 dom,.inr (region1 (by linarith) a ht ht1 hz hz1 dom)⟩
  rcases le_total (1200*σ) 672 with b|b
  · refine ⟨4/5,by norm_num,scalar_of hu hx hy x1 (by norm_num) ?_⟩
    intro z hz hz1 dom
    rw [← ey] at dom
    rw [← ex,← ey]
    exact ⟨region2 a b ht ht1 hz hz1 dom,.inr (region3 a b ht ht1 hz hz1 dom)⟩
  refine ⟨0/5,by norm_num,scalar_of hu hx hy x1 (by norm_num) ?_⟩
  intro z hz hz1 dom
  rw [← ey] at dom
  rw [← ex,← ey]
  exact ⟨region4 b (by linarith) ht ht1 hz hz1 dom,.inl (by norm_num)⟩

/-- Uniform linear radius for arbitrary finite complexes and edge demands. -/
public theorem universal_third (hs : 0 < σ) (hu : σ < 1) : BoxRadius σ (σ/3) := by
  refine ⟨by positivity,?_⟩
  intro U _ _ H x y hd hx hy reg b hb
  let Y := (1-σ-4*x)/3
  have ge : y ≤ Y := by unfold Y; linarith
  have bal : 4*x+3*Y+σ=1 := by unfold Y; ring
  have he : H.Dense x Y := ⟨hd.degree,fun i j ij => (hd.missing i j ij).trans
    (mul_le_mul_of_nonneg_right ge H.order_nonneg)⟩
  rcases le_total σ (53/250) with sm|bg
  · exact small H hs sm hx (hy.trans ge) bal he b hb
  have h : 1/5 ≤ σ := by linarith
  obtain ⟨k,hk,cert⟩ := scalar_exists h hu hx (hy.trans ge) bal
  exact large H h hu hx (hy.trans ge) bal he hk cert b hb

public theorem radius_bounds (hs : 0 < σ) (hu : σ < 1) : σ/3 ≤ radius σ ∧ radius σ ≤ 1/3 := by
  have u : ∀ r ∈ {r | BoxRadius σ r}, r ≤ 1/3 := fun _ h => complete_upper hu h
  have m : σ/3 ∈ {r | BoxRadius σ r} := universal_third hs hu
  exact ⟨le_csSup ⟨_,u⟩ m,csSup_le ⟨_,m⟩ u⟩

public theorem radius_at_one : Tendsto radius (𝓝[<] (1:ℝ)) (𝓝 (1/3)) := by
  have n : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s ∧ s < 1 :=
    ((eventually_gt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const (3:ℝ)) tendsto_const_nhds
    (n.mono fun _ h => (radius_bounds h.1 h.2).1) (n.mono fun _ h => (radius_bounds h.1 h.2).2)

public theorem ratio_at_one :
    Tendsto (fun s => radius s / s) (𝓝[<] (1:ℝ)) (𝓝 (1/3)) := by
  have h := radius_at_one.div (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (1:ℝ))
    (s := Set.Iio 1))) (by simp)
  change Tendsto (fun s : ℝ => radius s / s) (𝓝[<] (1:ℝ)) (𝓝 ((1/3)/1)) at h
  rw [div_one] at h
  exact h

public theorem optimal_linear :
    sInf ((fun s => radius s / s) '' Set.Ioo (0:ℝ) 1) = 1/3 := by
  let S := (fun s => radius s / s) '' Set.Ioo (0:ℝ) 1
  have lb : ∀ r ∈ S, 1/3 ≤ r := by
    rintro _ ⟨s,⟨p,u⟩,rfl⟩
    exact (le_div_iff₀ p).mpr (by linarith only [(radius_bounds p u).1])
  refine le_antisymm (ge_of_tendsto ratio_at_one ?_)
    (le_csInf (Set.Nonempty.image _ (Set.nonempty_Ioo.mpr (by norm_num : (0:ℝ) < 1))) lb)
  filter_upwards [(eventually_gt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hp hu
  exact csInf_le (show BddBelow S from ⟨_,lb⟩) ⟨s,⟨hp,hu⟩,rfl⟩


end DLP.LiuBridge.Global

#print axioms DLP.LiuBridge.Global.pay3
#print axioms DLP.LiuBridge.Global.dnn
#print axioms DLP.LiuBridge.Global.charge_sym
#print axioms DLP.LiuBridge.Global.cycle_total
#print axioms DLP.LiuBridge.Global.paid
#print axioms DLP.LiuBridge.Global.blue_cost
#print axioms DLP.LiuBridge.Global.group_split
#print axioms DLP.LiuBridge.Global.harmonic
#print axioms DLP.LiuBridge.Global.red_sum
#print axioms DLP.LiuBridge.Global.join_bound
#print axioms DLP.LiuBridge.Global.joint
#print axioms DLP.LiuBridge.Global.link_lower
#print axioms DLP.LiuBridge.Global.left_lower
#print axioms DLP.LiuBridge.Global.red_charge
#print axioms DLP.LiuBridge.Global.clipped
#print axioms DLP.LiuBridge.Global.edge_estimate
#print axioms DLP.LiuBridge.Global.disc
#print axioms DLP.LiuBridge.Global.small
#print axioms DLP.LiuBridge.Global.large
#print axioms DLP.LiuBridge.Global.Poly.sound_up
#print axioms DLP.LiuBridge.Global.Poly.sound_int
#print axioms DLP.LiuBridge.Global.Poly.correct
#print axioms DLP.LiuBridge.Global.dual_necessary
#print axioms DLP.LiuBridge.Global.counts
#print axioms DLP.LiuBridge.Global.dense
#print axioms DLP.LiuBridge.Global.necessary
#print axioms DLP.LiuBridge.Global.complete_upper
#print axioms DLP.LiuBridge.Global.Poly.eval_test
#print axioms DLP.LiuBridge.Global.scale_ok
#print axioms DLP.LiuBridge.Global.extend
#print axioms DLP.LiuBridge.Global.param
#print axioms DLP.LiuBridge.Global.leaf
#print axioms DLP.LiuBridge.Global.from_evidence
#print axioms DLP.LiuBridge.Global.scalar_of
#print axioms DLP.LiuBridge.Global.coeff0_3
#print axioms DLP.LiuBridge.Global.coeff0_4
#print axioms DLP.LiuBridge.Global.coeff0_5
#print axioms DLP.LiuBridge.Global.coeff0_6
#print axioms DLP.LiuBridge.Global.coeff0_7
#print axioms DLP.LiuBridge.Global.coeff1_1
#print axioms DLP.LiuBridge.Global.coeff2_1
#print axioms DLP.LiuBridge.Global.coeff2_2
#print axioms DLP.LiuBridge.Global.coeff3_2
#print axioms DLP.LiuBridge.Global.coeff3_3
#print axioms DLP.LiuBridge.Global.coeff3_4
#print axioms DLP.LiuBridge.Global.coeff3_5
#print axioms DLP.LiuBridge.Global.coeff3_6
#print axioms DLP.LiuBridge.Global.coeff4_1
#print axioms DLP.LiuBridge.Global.coeff4_2
#print axioms DLP.LiuBridge.Global.coeff4_3
#print axioms DLP.LiuBridge.Global.coeff4_4
#print axioms DLP.LiuBridge.Global.coeff4_5
#print axioms DLP.LiuBridge.Global.coeff4_6
#print axioms DLP.LiuBridge.Global.coeff4_7
#print axioms DLP.LiuBridge.Global.coeff4_8
#print axioms DLP.LiuBridge.Global.coeff4_9
#print axioms DLP.LiuBridge.Global.region0
#print axioms DLP.LiuBridge.Global.region1
#print axioms DLP.LiuBridge.Global.region2
#print axioms DLP.LiuBridge.Global.region3
#print axioms DLP.LiuBridge.Global.region4
#print axioms DLP.LiuBridge.Global.scalar_exists
#print axioms DLP.LiuBridge.Global.universal_third
#print axioms DLP.LiuBridge.Global.radius_bounds
#print axioms DLP.LiuBridge.Global.radius_at_one
#print axioms DLP.LiuBridge.Global.ratio_at_one
#print axioms DLP.LiuBridge.Global.optimal_linear
-- FINAL-GLOBAL
