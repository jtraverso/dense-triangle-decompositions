module
public import Mathlib.Tactic
public import Clipping

open Finset Classical
noncomputable section
namespace DLP.LiuBridge.TripartiteCost
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

/- SATURACION §3.4. Counts are unnormalized, on three specified core
   classes A,B,D and a set S of exceptional vertices. -/

@[expose] public def sizeR (A : Finset V) : ℝ := A.card

@[expose] public def block (A B : Finset V) (f : V → V → ℝ) :=
  ∑ u ∈ A, ∑ v ∈ B, f u v

@[expose] public def box (A B D : Finset V) (f : V → V → V → ℝ) :=
  ∑ u ∈ A, ∑ v ∈ B, ∑ z ∈ D, f u v z

@[expose] public def across (A B D : Finset V) (f : V → V → ℝ) :=
  block A B f + block B D f + block D A f

@[expose] public def gap (u v : V) : ℝ := if C.graph.Adj u v then 0 else 1

@[expose] public def incident (u v z : V) : ℝ := if C.Tri u v z then 1 else 0

/-- Positive excess over the threshold on a present cross edge. -/
@[expose] public def overrun (φ : Sym2 V → ℝ) (t : ℝ) (u v : V) :=
  if C.graph.Adj u v then max 0 (φ s(u,v)+1-t) else 0

/-- A missing pair pays one. A present pair pays a fraction in [0,1]. -/
@[expose] public def share (φ : Sym2 V → ℝ) (t : ℝ) (u v : V) :=
  gap C u v + min 1 (overrun C φ t u v / (3-3*t))

@[expose] public def reserved (φ : Sym2 V → ℝ) (t : ℝ) (u v z : V) :=
  if z ∈ C.missing u v then 1-share C φ t u v else 0

omit [Fintype V] [DecidableEq V] in
private lemma share_range (φ : Sym2 V → ℝ) {t : ℝ} (ht : t < 1) (u v : V) :
    0 ≤ share C φ t u v ∧ share C φ t u v ≤ 1 := by
  have h : 0 < 3-3*t := by linarith
  by_cases a : C.graph.Adj u v
  · simp only [share,gap,overrun,a,↓reduceIte,zero_add]
    exact ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) h.le),min_le_left _ _⟩
  simp [share,gap,overrun,a]

omit [Fintype V] [DecidableEq V] in
private lemma absent_share (φ : Sym2 V → ℝ) (t : ℝ) {u v : V} (h : ¬ C.graph.Adj u v) :
    share C φ t u v = 1 := by simp [share,gap,overrun,h]

omit [Fintype V] [DecidableEq V] in
private lemma share_price (φ : Sym2 V → ℝ) {t : ℝ} (ht : t < 1) {u v : V}
    (h : C.graph.Adj u v) (hs : share C φ t u v < 1) :
    φ s(u,v)+1-t ≤ (3-3*t)*share C φ t u v := by
  have hp : 0 < 3-3*t := by linarith
  simp only [share,gap,overrun,h,↓reduceIte,zero_add] at hs ⊢
  rw [min_eq_right (le_of_lt ((min_lt_iff.mp hs).resolve_left (lt_irrefl _))),
    mul_div_cancel₀ _ hp.ne']
  exact le_max_right _ _

/-- Every permitted transversal triangle costs at least one unit, even
    if the price increase is split over all three edges. -/
public theorem face_share {φ : Sym2 V → ℝ} (hφ : C.Covered φ)
    {t : ℝ} (ht : t < 1) {u v z : V} (h : C.Tri u v z) :
    1 ≤ share C φ t u v + share C φ t v z + share C φ t z u := by
  have a := (share_range C φ ht u v).1
  have b := (share_range C φ ht v z).1
  have c := (share_range C φ ht z u).1
  by_contra! hlt
  obtain ⟨ha,hc,hb⟩ := C.tri_adj h
  have h₁ := share_price C φ ht ha (by linarith)
  have h₂ := share_price C φ ht hb (by linarith)
  have h₃ := share_price C φ ht hc.symm (by linarith)
  rw [show s(z,u) = s(u,z) from Sym2.eq_swap] at h₃
  linarith only [hφ u v z h,h₁,h₂,h₃,
    mul_lt_mul_of_pos_left hlt (show 0 < 3-3*t by linarith)]

private lemma reserve_nn (φ : Sym2 V → ℝ) {t : ℝ} (ht : t < 1) (u v z : V) :
    0 ≤ reserved C φ t u v z := by
  unfold reserved
  split
  · exact sub_nonneg.mpr (share_range C φ ht u v).2
  exact le_rfl

private lemma no_face (φ : Sym2 V → ℝ) (t : ℝ) {u v z : V}
    (a : C.graph.Adj u z) (b : C.graph.Adj v z) (h : ¬ C.Tri u v z) :
    reserved C φ t u v z = 1-share C φ t u v := by
  have hm : z ∈ C.missing u v := mem_sdiff.mpr
    ⟨C.mem_common.mpr ⟨a,b⟩,fun p => h (C.mem_link.mp p)⟩
  exact ite_eq_left hm

private lemma core_point {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {t : ℝ} (ht : t < 1)
    (u v z : V) :
    3 ≤ 3*(share C φ t u v + share C φ t v z + share C φ t z u) +
      (reserved C φ t u v z + reserved C φ t v z u + reserved C φ t z u v) := by
  have a := (share_range C φ ht u v).1
  have b := (share_range C φ ht v z).1
  have c := (share_range C φ ht z u).1
  have h₁ := reserve_nn C φ ht u v z
  have h₂ := reserve_nn C φ ht v z u
  have h₃ := reserve_nn C φ ht z u v
  by_cases h : C.Tri u v z
  · linarith [face_share C hφ ht h]
  by_cases p : C.graph.Adj u v
  · by_cases q : C.graph.Adj v z
    · by_cases r : C.graph.Adj z u
      · have i : ¬ C.Tri v z u := fun e =>
          h ((C.tri_swap_left u v z).mpr ((C.tri_swap_right v u z).mpr e))
        have j : ¬ C.Tri z u v := fun e =>
          h ((C.tri_swap_right u v z).mpr ((C.tri_swap_left u z v).mpr e))
        rw [no_face C φ t r.symm q h,no_face C φ t p.symm r i,no_face C φ t q.symm p j]
        linarith
      linarith [absent_share C φ t r]
    linarith [absent_share C φ t q]
  linarith [absent_share C φ t p]

private lemma exceptional_point (φ : Sym2 V → ℝ) {t : ℝ} (ht : t < 1) (u v z : V) :
    1 ≤ share C φ t u v + reserved C φ t u v z + incident C u v z +
      gap C u z + gap C v z := by
  have a := (share_range C φ ht u v).1
  have b := reserve_nn C φ ht u v z
  by_cases h : C.Tri u v z
  · simp only [incident,h,↓reduceIte,gap]
    split_ifs <;> linarith
  simp only [incident,h,↓reduceIte,gap]
  split_ifs with p q
  · linarith [no_face C φ t p q h]
  all_goals linarith

private lemma reserve_row {x y t : ℝ} (hd : C.Dense x y)
    (φ : Sym2 V → ℝ) (ht : t < 1) (A : Finset V) (u v : V) :
    (∑ z ∈ A, reserved C φ t u v z) ≤ (1-share C φ t u v)*(y*C.order) := by
  by_cases h : C.graph.Adj u v
  · refine le_trans (b := ∑ z, reserved C φ t u v z)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => reserve_nn C φ ht u v z)) ?_
    unfold reserved
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hd.missing u v h) (sub_nonneg.mpr (share_range C φ ht u v).2)
  simp [reserved,absent_share C φ t h]

private lemma gap_row {x y : ℝ} (hd : C.Dense x y) (A : Finset V) (z : V) :
    (∑ u ∈ A, gap C u z) ≤ x*C.order := by
  have hg (u : V) : gap C u z = 1 - (if u ∈ C.nbrs z then 1 else 0) := by
    by_cases h : C.graph.Adj u z
    · simp [gap,h,h.symm]
    simp [gap,h,show ¬ C.graph.Adj z u from fun e => h e.symm]
  refine le_trans (b := ∑ u, gap C u z)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => by unfold gap; split <;> norm_num)) ?_
  simp_rw [hg]
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ]
  change C.order*1 - C.degree z*1 ≤ _
  linarith only [hd.degree z]

omit [Fintype V] [DecidableEq V] in
private lemma rotate (A B D : Finset V) (f : V → V → V → ℝ) :
    box A B D (fun u v z => f v z u) = box B D A f := by
  unfold box
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_comm

omit [Fintype V] [DecidableEq V] in
private lemma cyclic (A B D : Finset V) (f : V → V → V → ℝ) :
    box A B D (fun u v z => f u v z + f v z u + f z u v) =
      box A B D f + box B D A f + box D A B f := by
  have r := rotate A B D f
  have s := rotate A B D (fun u v z => f v z u)
  rw [rotate B D A f] at s
  unfold box at *
  simp only [sum_add_distrib]
  rw [r,s]

omit [Fintype V] [DecidableEq V] in
private lemma box_pair (A B D : Finset V) (f : V → V → ℝ) :
    box A B D (fun u v _ => f u v) = sizeR D * block A B f := by
  simp only [box,block,sizeR,sum_const,nsmul_eq_mul,← mul_sum]

omit [Fintype V] [DecidableEq V] in
private lemma box_const (A B D : Finset V) (k : ℝ) :
    box A B D (fun _ _ _ => k) = k*sizeR A*sizeR B*sizeR D := by
  simp only [box,sizeR,sum_const,nsmul_eq_mul]
  ring

omit [Fintype V] [DecidableEq V] in
private lemma box_le (A B D : Finset V) {f g : V → V → V → ℝ}
    (h : ∀ u v z, f u v z ≤ g u v z) :
    box A B D f ≤ box A B D g :=
  sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun z _ => h u v z

private lemma core_count {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {t : ℝ} (ht : t < 1)
    (A B D : Finset V) :
    3*sizeR A*sizeR B*sizeR D ≤
      3*(sizeR D*block A B (share C φ t) + sizeR A*block B D (share C φ t) +
        sizeR B*block D A (share C φ t)) +
      (box A B D (reserved C φ t) + box B D A (reserved C φ t) + box D A B (reserved C φ t)) := by
  have h := box_le A B D (core_point C hφ ht)
  have p := cyclic A B D (fun u v _ => share C φ t u v)
  rw [box_pair,box_pair,box_pair] at p
  rw [box_const] at h
  rw [← p,← cyclic]
  unfold box at h ⊢
  simp only [sum_add_distrib,← mul_sum] at h ⊢
  exact h

private lemma reserve_pair {x y t : ℝ} (hd : C.Dense x y) (φ : Sym2 V → ℝ) (ht : t < 1)
    (A B D S : Finset V) (hDS : Disjoint D S) :
    box A B D (reserved C φ t) + box A B S (reserved C φ t) ≤
      (sizeR A*sizeR B-block A B (share C φ t))*(y*C.order) := by
  have h := sum_le_sum (s := A) fun u _ => sum_le_sum (s := B) fun v _ =>
    reserve_row C hd φ ht (D ∪ S) u v
  simp only [sum_union hDS,sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  unfold sizeR block box
  simpa only [mul_one] using h

private lemma gap_block {x y : ℝ} (hd : C.Dense x y) (A S : Finset V) :
    block A S (gap C) ≤ sizeR S*(x*C.order) := by
  unfold block
  rw [sum_comm]
  have h := sum_le_sum (s := S) fun z _ => gap_row C hd A z
  rw [sum_const,nsmul_eq_mul] at h
  exact h

private lemma side_count {x y t : ℝ} (hd : C.Dense x y) (φ : Sym2 V → ℝ) (ht : t < 1)
    (A B D S : Finset V) (hDS : Disjoint D S) :
    (sizeR S-y*C.order)*(sizeR A*sizeR B) + box A B D (reserved C φ t) ≤
    (sizeR S-y*C.order)*block A B (share C φ t) + box A B S (incident C) +
      (sizeR A+sizeR B)*sizeR S*(x*C.order) := by
  have h := box_le A B S (exceptional_point C φ ht)
  rw [box_const] at h
  have e : sizeR A*sizeR B*sizeR S ≤
      sizeR S*block A B (share C φ t) + box A B S (reserved C φ t) +
      box A B S (incident C) + sizeR B*block A S (gap C) + sizeR A*block B S (gap C) := by
    rw [← box_pair]
    unfold box sizeR at h
    unfold box block sizeR
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,one_mul] at h ⊢
    exact h
  have na : 0 ≤ sizeR A := Nat.cast_nonneg _
  have nb : 0 ≤ sizeR B := Nat.cast_nonneg _
  linarith only [e,reserve_pair C hd φ ht A B D S hDS,
    mul_le_mul_of_nonneg_left (gap_block C hd A S) nb,
    mul_le_mul_of_nonneg_left (gap_block C hd B S) na]

@[expose] public def exceptionalFaces (A B D S : Finset V) :=
  box A B S (incident C) + box B D S (incident C) + box D A S (incident C)

/-- Exact extension count. The same pair can pay a fraction of a face and
    keep the complementary fraction of its missing-face allowance. -/
public theorem extension_count {x y t : ℝ} (hd : C.Dense x y) {φ : Sym2 V → ℝ}
    (hφ : C.Covered φ) (ht : t < 1) (A B D S : Finset V)
    (hA : Disjoint A S) (hB : Disjoint B S) (hD : Disjoint D S) :
    sizeR A*sizeR B*(sizeR D + sizeR S-y*C.order) +
    sizeR B*sizeR D*(sizeR A + sizeR S-y*C.order) +
    sizeR D*sizeR A*(sizeR B + sizeR S-y*C.order) ≤
    (3*sizeR D+sizeR S-y*C.order)*block A B (share C φ t) +
    (3*sizeR A+sizeR S-y*C.order)*block B D (share C φ t) +
    (3*sizeR B+sizeR S-y*C.order)*block D A (share C φ t) +
    exceptionalFaces C A B D S + 2*(sizeR A+sizeR B+sizeR D)*sizeR S*(x*C.order) := by
  unfold exceptionalFaces
  linarith only [core_count C hφ ht A B D,side_count C hd φ ht A B D S hD,
    side_count C hd φ ht B D A S hA,side_count C hd φ ht D A B S hB]

private lemma base_point {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {t : ℝ} (ht : t < 1)
    (u v z : V) :
    1 ≤ share C φ t u v + share C φ t v z + share C φ t z u + reserved C φ t u v z := by
  have a := (share_range C φ ht u v).1
  have b := (share_range C φ ht v z).1
  have c := (share_range C φ ht z u).1
  have d := reserve_nn C φ ht u v z
  by_cases h : C.Tri u v z
  · linarith [face_share C hφ ht h]
  by_cases q : C.graph.Adj v z
  · by_cases r : C.graph.Adj z u
    · rw [no_face C φ t r.symm q h]
      linarith
    linarith [absent_share C φ t r]
  linarith [absent_share C φ t q]

private lemma base_count {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {t : ℝ} (ht : t < 1)
    (A B D : Finset V) :
    sizeR A*sizeR B*sizeR D ≤
      sizeR D*block A B (share C φ t) + sizeR A*block B D (share C φ t) +
      sizeR B*block D A (share C φ t) + box A B D (reserved C φ t) := by
  have h := box_le A B D (base_point C hφ ht)
  have p := cyclic A B D (fun u v _ => share C φ t u v)
  rw [box_pair,box_pair,box_pair] at p
  rw [box_const,one_mul] at h
  rw [← p]
  unfold box at h ⊢
  simp only [sum_add_distrib] at h ⊢
  exact h

/-- The unsaturated common-neighbor allowance on AB also controls
    the AAB and ABB nonfaces. J may be the union of the two base classes. -/
public theorem mixed_nonfaces {x y t : ℝ} (hd : C.Dense x y) {φ : Sym2 V → ℝ}
    (hφ : C.Covered φ) (ht : t < 1) (A B D J : Finset V) (hDJ : Disjoint D J) :
    sizeR A*sizeR B*sizeR J - box A B J (incident C) ≤
    sizeR A*sizeR B*(y*C.order-sizeR D) +
      (sizeR D+sizeR J-y*C.order)*block A B (share C φ t) +
      sizeR A*block B D (share C φ t) + sizeR B*block D A (share C φ t) +
      (sizeR A+sizeR B)*sizeR J*(x*C.order) := by
  linarith only [base_count C hφ ht A B D,side_count C hd φ ht A B D J hDJ]

omit [Fintype V] [DecidableEq V] in
private lemma block_nn {f : V → V → ℝ} (h : ∀ u v, 0 ≤ f u v) (A B : Finset V) :
    0 ≤ block A B f := sum_nonneg fun u _ => sum_nonneg fun v _ => h u v

omit [DecidableEq V] in
private lemma size_le (A : Finset V) : sizeR A ≤ C.order := Nat.cast_le.mpr (card_le_univ _)

/-- A single base controls the opposite class with no exceptional-row assumption. -/
public theorem class_upper {x y t : ℝ} (hd : C.Dense x y) (hy : 0 ≤ y)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (ht : t < 1) (hn : 0 < C.order)
    (A B D : Finset V) (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B) :
    sizeR D ≤ y*C.order + 16*across A B D (share C φ t)/C.order := by
  let g := share C φ t
  have pos (u v : V) : 0 ≤ g u v := (share_range C φ ht u v).1
  have p := block_nn pos A B
  have q := block_nn pos B D
  have r := block_nn pos D A
  have h := mixed_nonfaces C hd hφ ht A B D ∅ (by simp)
  simp only [sizeR,card_empty,Nat.cast_zero,mul_zero,add_zero,box,sum_empty,sum_const_zero,
    sub_zero] at h
  have aux : sizeR A*sizeR B*(sizeR D-y*C.order) ≤ C.order * across A B D g := by
    have h1 := mul_le_mul_of_nonneg_right ((sub_le_self _ (mul_nonneg hy hn.le)).trans
      (size_le C D)) p
    have h2 := mul_le_mul_of_nonneg_right (size_le C A) q
    have h3 := mul_le_mul_of_nonneg_right (size_le C B) r
    unfold across
    unfold g sizeR at h1 h2 h3 ⊢
    linarith only [h,h1,h2,h3]
  have h0 : 0 ≤ across A B D g := add_nonneg (add_nonneg p q) r
  rcases le_total (sizeR D) (y*C.order) with hD|hD
  · exact hD.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) h0) hn.le))
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ hn).mpr
  apply le_of_mul_le_mul_left _ hn
  have hab := mul_le_mul ha hb (by positivity) (by linarith)
  change C.order * ((sizeR D-y*C.order)*C.order) ≤ C.order*(16*across A B D g)
  linarith only [aux,mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr hD)]

omit [Fintype V] [DecidableEq V] in
/-- Total cost expressed using missing pairs and actual price increments. -/
public theorem share_total (φ : Sym2 V → ℝ) (t : ℝ) (A B D : Finset V) :
    across A B D (share C φ t) ≤
      across A B D (gap C) + across A B D (overrun C φ t)/(3-3*t) := by
  have h (U W : Finset V) : block U W (share C φ t) ≤
      block U W (gap C) + block U W (overrun C φ t)/(3-3*t) := by
    unfold block
    simp only [sum_div,← sum_add_distrib]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      add_le_add le_rfl (min_le_right _ _)
  unfold across
  rw [add_div,add_div]
  linarith only [h A B,h B D,h D A]

private lemma size_center {a b d n s y T : ℝ} (hn : 0 < n) (hs : 0 ≤ s)
    (hy : 3*y ≤ 1) (hT : 0 ≤ T) (ht : a+b+d+s = n)
    (ha : a ≤ y*n+16*T/n) (hb : b ≤ y*n+16*T/n) (hd : d ≤ y*n+16*T/n) :
    |d-n/3| ≤ s+32*T/n ∧ |d+s-y*n| ≤ s+32*T/n := by
  have p := mul_le_mul_of_nonneg_right hy hn.le
  have q := div_nonneg hT hn.le
  rw [mul_div_assoc 16] at ha hb hd
  rw [mul_div_assoc 32,abs_le,abs_le]
  constructor <;> constructor <;> linarith

private lemma base_product {a b d n s y R : ℝ} (hn : 0 ≤ n)
    (ha : |a-n/3| ≤ R) (hb : |b-n/3| ≤ R) (hb0 : 0 ≤ b) (hbn : b ≤ n)
    (hd : |d+s-y*n| ≤ R) :
    n^2/9*(d+s-y*n) ≤ a*b*(d+s-y*n)+4/3*n*R^2 := by
  have h : |n^2/9-a*b| ≤ 4/3*n*R := by
    obtain ⟨h1,h2⟩ := abs_le.mp ha
    obtain ⟨h3,h4⟩ := abs_le.mp hb
    have h5 := mul_le_mul_of_nonneg_right hbn ((abs_nonneg _).trans ha)
    apply abs_le.mpr
    constructor <;> linarith only [h5,mul_le_mul_of_nonneg_right h1 hb0,
      mul_le_mul_of_nonneg_right h2 hb0,mul_le_mul_of_nonneg_right h3 hn,
      mul_le_mul_of_nonneg_right h4 hn]
  have h1 := mul_le_mul h hd (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [← abs_mul] at h1
  linarith only [(le_abs_self _).trans h1]

private lemma upper_term {a n s y R P : ℝ} (h : |a-n/3| ≤ R)
    (hd : |a+s-y*n| ≤ R) (hp : 0 ≤ P) :
    (3*a+s-y*n)*P ≤ (2*n/3+3*R)*P := by
  apply mul_le_mul_of_nonneg_right _ hp
  linarith only [(abs_le.mp h).2,(abs_le.mp hd).2]

/-- A finite version of the extension inequality (H).
    R is determined by the exceptional set and the capped cross-edge cost. -/
public theorem extension_H {x y σ t : ℝ} (hd : C.Dense x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ σ) (hr : 4*x+3*y+σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (ht : t < 1) (hn : 0 < C.order)
    (A B D S : Finset V) (hA : Disjoint A S) (hB : Disjoint B S) (hD : Disjoint D S)
    (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B) (hc : C.order/4 ≤ sizeR D)
    (htot : sizeR A+sizeR B+sizeR D+sizeR S=C.order) :
    let T := across A B D (share C φ t)
    let R := sizeR S + 32*T/C.order
    (σ+4*x)*C.order^3 ≤ 6*C.order*T +
      (9*exceptionalFaces C A B D S - 2*sizeR S*C.order^2) +
      (36*C.order*R^2 + 27*R*T + 18*sizeR S*x*C.order^2) := by
  let g := share C φ t
  let T := across A B D g
  let R := sizeR S + 32*T/C.order
  have pos (u v : V) : 0 ≤ g u v := (share_range C φ ht u v).1
  have p := block_nn pos A B
  have q := block_nn pos B D
  have r := block_nn pos D A
  have h0 : 0 ≤ T := add_nonneg (add_nonneg p q) r
  have upA : sizeR A ≤ y*C.order+16*T/C.order := by
    have h := class_upper C hd hy hφ ht hn B D A hb hc
    rw [show T = across B D A (share C φ t) by unfold T g across; ring]
    exact h
  have upB : sizeR B ≤ y*C.order+16*T/C.order := by
    rw [show T = across D A B (share C φ t) by unfold T g across; ring]
    exact class_upper C hd hy hφ ht hn D A B hc ha
  have upD : sizeR D ≤ y*C.order+16*T/C.order := class_upper C hd hy hφ ht hn A B D ha hb
  have ns : 0 ≤ sizeR S := Nat.cast_nonneg _
  have h3 : 3*y ≤ 1 := by linarith
  obtain ⟨a,a'⟩ := size_center hn ns h3 h0 (show sizeR B+sizeR D+sizeR A+sizeR S =
    C.order by linarith) upB upD upA
  obtain ⟨b,b'⟩ := size_center hn ns h3 h0 (show sizeR D+sizeR A+sizeR B+sizeR S =
    C.order by linarith) upD upA upB
  obtain ⟨c,c'⟩ := size_center hn ns h3 h0 htot upA upB upD
  have count := extension_count C hd hφ ht A B D S hA hB hD
  have lhs : C.order^2/9*((σ+4*x)*C.order+2*sizeR S) ≤
      sizeR A*sizeR B*(sizeR D+sizeR S-y*C.order) +
      sizeR B*sizeR D*(sizeR A+sizeR S-y*C.order) +
      sizeR D*sizeR A*(sizeR B+sizeR S-y*C.order) + 4*C.order*R^2 := by
    have hsum := congrArg (fun z => C.order^2*z) htot
    unfold R
    linarith only [hsum,mul_le_mul_of_nonneg_right hr (pow_nonneg hn.le 3),
      base_product hn.le a b (Nat.cast_nonneg _) (size_le C B) c',
      base_product hn.le b c (Nat.cast_nonneg _) (size_le C D) a',
      base_product hn.le c a (Nat.cast_nonneg _) (size_le C A) b']
  have hcost : (3*sizeR D+sizeR S-y*C.order)*block A B g +
      (3*sizeR A+sizeR S-y*C.order)*block B D g +
      (3*sizeR B+sizeR S-y*C.order)*block D A g ≤ (2*C.order/3+3*R)*T := by
    have hT : T = block A B g + block B D g + block D A g := rfl
    have h1 := upper_term a a' q
    have h2 := upper_term b b' r
    have h4 := upper_term c c' p
    change _ ≤ (2*C.order/3+3*(sizeR S+32*T/C.order))*T
    linarith only [h1,h2,h4,congrArg (fun z => (2*C.order/3+3*(sizeR S+32*T/C.order))*z) hT]
  have he := mul_le_mul_of_nonneg_right (show sizeR A+sizeR B+sizeR D ≤ C.order by linarith)
    (mul_nonneg ns (mul_nonneg hx hn.le))
  change (σ+4*x)*C.order^3 ≤ 6*C.order*T + _ +
    (36*C.order*R^2 + 27*R*T + 18*sizeR S*x*C.order^2)
  unfold g at hcost
  linarith only [lhs,hcost,count,he]

@[expose] public def geomError (x : ℝ) (S : Finset V) (T : ℝ) :=
  let R := sizeR S + 32*T/C.order
  36*C.order*R^2 + 27*R*T + 18*sizeR S*x*C.order^2

omit [Fintype V] [DecidableEq V] in
private lemma gap_nn (u v : V) : 0 ≤ gap C u v := by unfold gap; split <;> norm_num

omit [DecidableEq V] in
public theorem share_payment (φ : Sym2 V → ℝ) {t : ℝ} (ht : t < 1)
    (A B D : Finset V) :
    3*C.order*(across A B D (share C φ t) - across A B D (gap C)) ≤
    C.order*across A B D (overrun C φ t) + 3*t*C.order*across A B D (share C φ t)
      - 3*t*C.order*across A B D (gap C) := by
  have h := (le_div_iff₀ (show 0 < 3-3*t by linarith)).mp
    (sub_le_iff_le_add'.mpr (share_total C φ t A B D))
  linarith only [mul_le_mul_of_nonneg_left h C.order_nonneg]

/-- The core extension and heavy-edge estimates in the scalar balance
    are now consequences of the complex hypotheses. Totals use n³ units. -/
public theorem balance_from_host {x y σ t : ℝ} (hd : C.Dense x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ σ) (hr : 4*x+3*y+σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (ht0 : 0 ≤ t) (ht : t < 1) (hn : 0 < C.order)
    (A B D S : Finset V) (hA : Disjoint A S) (hB : Disjoint B S) (hD : Disjoint D S)
    (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B) (hc : C.order/4 ≤ sizeR D)
    (htot : sizeR A+sizeR B+sizeR D+sizeR S=C.order)
    {G H F d W L Δ K c κ η ε : ℝ}
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hF : 0 ≤ F) (hdist : 0 ≤ d) (he : 0 ≤ ε)
    (hη : 0 < η) (hu : η ≤ 1/8) (hk : 0 < κ)
    (hkη : κ ≤ η) (hkA : κ*K ≤ 1/36) (hkc : κ ≤ 2*η*c)
    (hcore : -(x*C.order^3)+3*(C.order*across A B D (gap C))+G/36+H+F+W/3 ≤ Δ+ε)
    (hstar : 3/2*(9*exceptionalFaces C A B D S - 2*sizeR S*C.order^2) ≤ W+ε)
    (hstable : c*d ≤ W+ε)
    (hfit : L ≤ K*G+H+F+d/3+ε)
    (hh : C.order*across A B D (overrun C φ t) ≤ H)
    (hg : geomError C x S (across A B D (share C φ t)) ≤ ε)
    (htail : 3*t*C.order*across A B D (share C φ t) ≤ ε)
    (herr : 5*ε ≤ κ*(x*C.order^3+L+σ*C.order^3)) :
    (1/2-2*η)*(σ*C.order^3) ≤ Δ := by
  let T := across A B D (share C φ t)
  let b := across A B D (gap C)
  have h0 : 0 ≤ b := add_nonneg (add_nonneg (block_nn (gap_nn C) A B)
    (block_nn (gap_nn C) B D)) (block_nn (gap_nn C) D A)
  have hx' := mul_nonneg hx (pow_nonneg hn.le 3)
  have hs' := mul_nonneg hs (pow_nonneg hn.le 3)
  refine balance (h := C.order*(T-b)) hx' hs' (mul_nonneg hn.le h0) hG hH hF hdist he
    hη hu hk hkη hkA hkc hcore hstar hstable ?_ ?_ hfit herr
  · have h := extension_H C hd hx hy hs hr hφ ht hn A B D S hA hB hD ha hb hc htot
    dsimp only at h
    unfold geomError at hg
    unfold T b
    linarith only [h,hg]
  · have h := share_payment C φ ht A B D
    have h1 := mul_nonneg (show 0 ≤ 3*t*C.order by positivity) h0
    unfold b at h1
    unfold T b
    linarith only [h,h1,hh,htail]

/- SATURACION §3.3. A retained arm has price φ_zv + δ. The tests below
   discard an internal pair only when its price is too large. -/

@[expose] public def arm (φ : Sym2 V → ℝ) (δ : ℝ) (z v : V) :=
  φ s(z,v)+δ

@[expose] public def low (a : ℝ) : ℝ := if a < 1/2 then 1 else 0

@[expose] public def kept (φ : Sym2 V → ℝ) (δ : ℝ) (col : V → Fin 3) (z u v : V) : ℝ :=
  if C.Tri z u v ∧ φ s(u,v) ≤ (if col u = col v then 2 else -1) + δ then 1 else 0

@[expose] public def crossKept (φ : Sym2 V → ℝ) (δ : ℝ) (col : V → Fin 3) (z u v : V) :=
  if col u = col v then 0 else kept C φ δ col z u v

omit [Fintype V] [DecidableEq V] in
private lemma low_range (a : ℝ) : 0 ≤ low a ∧ low a ≤ 1 := by
  unfold low
  split <;> norm_num

omit [Fintype V] in
private lemma arm_point {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 ≤ δ)
    (col : V → Fin 3) (z u v : V)
    (hle : arm φ δ z u ≤ arm φ δ z v) :
    1/2 + (arm φ δ z u-1/2)*low (arm φ δ z v) +
      (1/2-arm φ δ z u)*crossKept C φ δ col z u v +
      2*max 0 (-1-arm φ δ z u)*(low (arm φ δ z v)*kept C φ δ col z u v) ≤
      arm φ δ z v := by
  unfold arm at *
  unfold crossKept kept low
  by_cases a : C.Tri z u v ∧ φ s(u,v) ≤ (if col u = col v then 2 else -1) + δ
  · have h := hφ z u v a.1
    rw [ite_eq_left a]
    have b := a.2
    split at b
    · rename_i he
      rw [ite_eq_left he]
      split
      · rcases max_choice 0 (-1-(φ s(z,u)+δ)) with f|f <;> rw [f] <;> linarith
      linarith
    rename_i he
    rw [ite_eq_right he]
    split <;> linarith
  rw [ite_eq_right a]
  split_ifs <;> linarith

omit [Fintype V] in
/-- Lower bound for a shifted star at a minimum arm, in units p per vertex.
    The two link thresholds allow a common absolute error r. -/
public theorem star_from_link {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 ≤ δ)
    (col : V → Fin 3) (z u : V) (R : Finset V) {p r : ℝ} (hpv : 0 ≤ p) (hr : 0 ≤ r)
    (hsize : |p*sizeR R-3| ≤ r)
    (hm : arm φ δ z u ≤ 1/2) (hle : ∀ v ∈ R, arm φ δ z u ≤ arm φ δ z v)
    (hdeg : 2-r ≤ p*(∑ v ∈ R, kept C φ δ col z u v))
    (hcross : 1-r ≤ p*(∑ v ∈ R, crossKept C φ δ col z u v)) :
    let m := arm φ δ z u
    let l := p * ∑ v ∈ R, low (arm φ δ z v)
    let W := p * ∑ v ∈ R, arm φ δ z v
    2-l/2+m*(l-1)+2*max 0 (-1-m)*max 0 (l-1) ≤
      W + r*(1-m+4*max 0 (-1-m)) := by
  let m := arm φ δ z u
  let L v := low (arm φ δ z v)
  let N := kept C φ δ col z u
  let X := crossKept C φ δ col z u
  let M := max 0 (-1-m)
  let l := p * ∑ v ∈ R, L v
  have h := sum_le_sum (s := R) fun v hv => arm_point C hφ hp col z u v (hle v hv)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  change sizeR R*(1/2)+(m-1/2)*(∑ v ∈ R, L v)+(1/2-m)*(∑ v ∈ R, X v)+
      2*M*(∑ v ∈ R, L v*N v) ≤ ∑ v ∈ R, arm φ δ z v at h
  have hn (v : V) : 0 ≤ N v ∧ N v ≤ 1 := by
    unfold N kept
    split_ifs <;> norm_num
  have hln : max 0 (l-1) ≤ p*(∑ v ∈ R, L v*N v)+2*r := by
    refine max_le (add_nonneg (mul_nonneg hpv (sum_nonneg fun v _ =>
      mul_nonneg (low_range _).1 (hn v).1)) (by positivity)) ?_
    have ha (v : V) : L v + N v - 1 ≤ L v*N v := by
      have hv : L v ≤ 1 := (low_range _).2
      linarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (hn v).2)]
    have hb := sum_le_sum (s := R) fun v _ => ha v
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hb
    change (∑ v ∈ R, L v) + (∑ v ∈ R, N v) - sizeR R ≤ _ at hb
    change 2-r ≤ p*(∑ v ∈ R, N v) at hdeg
    unfold l
    linarith only [mul_le_mul_of_nonneg_left hb hpv,(abs_le.mp hsize).2,hdeg]
  have h0 : 0 ≤ M := le_max_left _ _
  have hm0 : 0 ≤ 1/2-m := sub_nonneg.mpr hm
  change 1-r ≤ p*(∑ v ∈ R, X v) at hcross
  change 2-l/2+m*(l-1)+2*M*max 0 (l-1) ≤ (p*∑ v ∈ R, arm φ δ z v)+r*(1-m+4*M)
  have h1 := mul_le_mul_of_nonneg_left hln h0
  unfold l at h1 ⊢
  linarith only [h1,mul_le_mul_of_nonneg_left h hpv,
    mul_le_mul_of_nonneg_left hcross hm0,(abs_le.mp hsize).1]

@[expose] public def model (col : V → Fin 3) (u v : V) : ℝ :=
  if col u = col v then 2 else -1

@[expose] public def priceError (φ : Sym2 V → ℝ) (col : V → Fin 3) (u v : V) :=
  if C.graph.Adj u v then |φ s(u,v)-model col u v| else 0

/-- A finite row budget for a star. Only the row at u is needed. -/
public theorem retained_degree {x y : ℝ} (hd : C.Dense x y)
    (φ : Sym2 V → ℝ) {δ : ℝ} (hp : 0 < δ) (col : V → Fin 3) {z u : V}
    (hu : C.graph.Adj z u) (R : Finset V) :
    (1-2*x-y)*C.order - (C.order-sizeR R) -
      (∑ v ∈ R, priceError C φ col u v)/δ ≤ ∑ v ∈ R, kept C φ δ col z u v := by
  have point (v : V) : δ*(if v ∈ C.link z u then 1 else 0) ≤
      δ*kept C φ δ col z u v + priceError C φ col u v := by
    by_cases ht : v ∈ C.link z u
    · have hf := C.mem_link.mp ht
      have ha := (C.tri_adj hf).2.2
      simp only [ht,priceError,ha,kept,hf,true_and,↓reduceIte,mul_one]
      change δ ≤ δ*(if φ s(u,v) ≤ model col u v + δ then 1 else 0) +
        |φ s(u,v)-model col u v|
      split <;> linarith [le_abs_self (φ s(u,v)-model col u v),abs_nonneg (φ s(u,v)-model col u v)]
    simp only [ht,↓reduceIte,mul_zero]
    unfold kept priceError
    split_ifs <;> positivity
  have h := sum_le_sum (s := R) fun v _ => point v
  rw [← mul_sum,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,
    sum_add_distrib,← mul_sum] at h
  have hi : sizeR R + ((C.link z u).card : ℝ) - C.order ≤ ((R ∩ C.link z u).card : ℝ) := by
    have e : ((R ∪ C.link z u).card : ℝ) + (R ∩ C.link z u).card =
        sizeR R + (C.link z u).card := by
      unfold sizeR
      exact_mod_cast card_union_add_card_inter R (C.link z u)
    have f : ((R ∪ C.link z u).card : ℝ) ≤ C.order := Nat.cast_le.mpr (card_le_univ _)
    linarith
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith only [h,mul_le_mul_of_nonneg_left hi hp.le,
    mul_le_mul_of_nonneg_left (C.link_card_lower hd hu) hp.le]

private lemma cross_supply {x y : ℝ} (hd : C.Dense x y)
    (φ : Sym2 V → ℝ) {δ : ℝ} (hp : 0 < δ) (col : V → Fin 3)
    {z u : V} (hu : C.graph.Adj z u) (R : Finset V)
    {p r : ℝ} (hpv : 0 ≤ p)
    (hclass : p*sizeR (R.filter fun v => col u = col v) ≤ 1+r)
    (hrow : 2-r ≤ p*((1-2*x-y)*C.order - (C.order-sizeR R) -
      (∑ v ∈ R, priceError C φ col u v)/δ)) :
    1-2*r ≤ p*∑ v ∈ R, crossKept C φ δ col z u v := by
  have h := hrow.trans (mul_le_mul_of_nonneg_left (retained_degree C hd φ hp col hu R) hpv)
  have h1 (v : V) : kept C φ δ col z u v ≤ crossKept C φ δ col z u v +
      (if col u = col v then 1 else 0) := by
    unfold crossKept kept
    split_ifs <;> norm_num
  have h2 := sum_le_sum (s := R) fun v _ => h1 v
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h2
  unfold sizeR at hclass
  linarith only [h,mul_le_mul_of_nonneg_left h2 hpv,hclass]

/-- Direct geometric input for the minimum-arm estimate. -/
public theorem star_geometry {x y : ℝ} (hd : C.Dense x y)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 < δ)
    (col : V → Fin 3) {z u : V} (hu : C.graph.Adj z u) (R : Finset V)
    {p r : ℝ} (hpv : 0 ≤ p) (hr : 0 ≤ r)
    (hsize : |p*sizeR R-3| ≤ r)
    (hm : arm φ δ z u ≤ 1/2) (hle : ∀ v ∈ R, arm φ δ z u ≤ arm φ δ z v)
    (hclass : p*sizeR (R.filter fun v => col u = col v) ≤ 1+r)
    (hrow : 2-r ≤ p*((1-2*x-y)*C.order - (C.order-sizeR R) -
      (∑ v ∈ R, priceError C φ col u v)/δ)) :
    let m := arm φ δ z u
    let l := p * ∑ v ∈ R, low (arm φ δ z v)
    let W := p * ∑ v ∈ R, arm φ δ z v
    2-l/2+m*(l-1)+2*max 0 (-1-m)*max 0 (l-1) ≤
      W + 2*r*(1-m+4*max 0 (-1-m)) := by
  have h := hrow.trans (mul_le_mul_of_nonneg_left (retained_degree C hd φ hp col hu R) hpv)
  apply star_from_link C hφ hp.le col z u R hpv (show 0 ≤ 2*r by positivity)
    (by linarith) hm hle (by linarith)
  exact cross_supply C hd φ hp col hu R hpv hclass hrow

private lemma low_pair {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 < δ)
    (col : V → Fin 3) (z u v : V) (hne : col u ≠ col v) :
    incident C u v z + low (arm φ δ z u)*low (arm φ δ z v) ≤
      1 + priceError C φ col u v / δ := by
  have h0 : 0 ≤ priceError C φ col u v := by unfold priceError; split <;> positivity
  have hr := div_nonneg h0 hp.le
  have he := mul_le_mul (low_range (arm φ δ z u)).2 (low_range (arm φ δ z v)).2
    (low_range _).1 zero_le_one
  unfold incident
  split
  · rename_i ht
    have hz := (C.tri_swap_left u z v).mp ((C.tri_swap_right u v z).mp ht)
    have hk := hφ z u v hz
    unfold low arm
    split_ifs with a b
    · have hf := (C.tri_adj ht).1
      simp only [priceError,hf,↓reduceIte,model,hne]
      have h1 : (1:ℝ) ≤ |φ s(u,v)-(-1)| / δ := by
        apply (le_div_iff₀ hp).mpr
        linarith [le_abs_self (φ s(u,v)-(-1))]
      linarith
    all_goals linarith
  linarith

private lemma low_block {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 < δ)
    (col : V → Fin 3) (z : V) (A B : Finset V) (hne : ∀ u ∈ A, ∀ v ∈ B, col u ≠ col v) :
    block A B (fun u v => incident C u v z) +
      (∑ u ∈ A, low (arm φ δ z u))*(∑ v ∈ B, low (arm φ δ z v)) ≤
    sizeR A*sizeR B + block A B (priceError C φ col)/δ := by
  have h := sum_le_sum (s := A) fun u hu => sum_le_sum (s := B) fun v hv =>
    low_pair C hφ hp col z u v (hne u hu v hv)
  simp only [sum_add_distrib,← mul_sum,← sum_mul,← sum_div,sum_const,nsmul_eq_mul,mul_one] at h
  unfold block sizeR
  exact h

private lemma three_low {a b d U : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hua : a ≤ U) (hub : b ≤ U) (hud : d ≤ U) (hU : 1 ≤ U) :
    max 0 (a+b+d-1) ≤ a*b+b*d+d*a + (U^2-1) := by
  have h : U*(a+b+d)-U^2 ≤ a*b+b*d+d*a := by
    rcases le_total U (a+b) with h|h
    · linarith only [mul_nonneg (sub_nonneg.mpr hua) (sub_nonneg.mpr hub),
        mul_nonneg hd (sub_nonneg.mpr h)]
    linarith only [mul_nonneg ha hb,mul_nonneg (sub_nonneg.mpr hud) (sub_nonneg.mpr h)]
  refine max_le ?_ ?_
  · nlinarith [mul_nonneg ha hb,mul_nonneg hb hd,mul_nonneg hd ha]
  linarith only [h,mul_nonneg (sub_nonneg.mpr hU) (add_nonneg (add_nonneg ha hb) hd)]

/-- Geometric upper bound for the cross-class face mass at z, allowing
    arbitrary errors on the pairs between retained classes. -/
public theorem star_faces {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 < δ)
    (col : V → Fin 3) (z : V) (A B D : Finset V)
    (hab : ∀ u ∈ A, ∀ v ∈ B, col u ≠ col v)
    (hbd : ∀ u ∈ B, ∀ v ∈ D, col u ≠ col v)
    (hda : ∀ u ∈ D, ∀ v ∈ A, col u ≠ col v)
    {p r : ℝ} (hpv : 0 ≤ p) (hr : 0 ≤ r)
    (ha : p*sizeR A ≤ 1+r) (hb : p*sizeR B ≤ 1+r) (hd : p*sizeR D ≤ 1+r) :
    let L := fun u => low (arm φ δ z u)
    let l := p*(∑ u ∈ A, L u) + p*(∑ u ∈ B, L u) + p*(∑ u ∈ D, L u)
    p^2*across A B D (fun u v => incident C u v z) ≤ 3-max 0 (l-1) +
      (4*((1+r)^2-1)+p^2*across A B D (priceError C φ col)/δ) := by
  let L := fun u => low (arm φ δ z u)
  have bounds (U : Finset V) (hu : p*sizeR U ≤ 1+r) :
      0 ≤ p*(∑ u ∈ U, L u) ∧ p*(∑ u ∈ U, L u) ≤ 1+r := by
    refine ⟨mul_nonneg hpv (sum_nonneg fun _ _ => (low_range _).1),
      le_trans (mul_le_mul_of_nonneg_left ?_ hpv) hu⟩
    have h := sum_le_sum (s := U) fun u _ => (low_range (arm φ δ z u)).2
    rw [sum_const,nsmul_eq_mul,mul_one] at h
    exact h
  obtain ⟨a,a'⟩ := bounds A ha
  obtain ⟨b,b'⟩ := bounds B hb
  obtain ⟨d,d'⟩ := bounds D hd
  have h := three_low a b d a' b' d' (by linarith)
  have side (U W : Finset V) (hu : p*sizeR U ≤ 1+r) (hw : p*sizeR W ≤ 1+r) :
      p^2*(sizeR U*sizeR W) ≤ (1+r)^2 := by
    have h1 := mul_le_mul hu hw (mul_nonneg hpv (Nat.cast_nonneg _)) (by positivity)
    linarith only [h1]
  have sums := add_le_add (add_le_add (low_block C hφ hp col z A B hab)
    (low_block C hφ hp col z B D hbd)) (low_block C hφ hp col z D A hda)
  dsimp only
  unfold L at h
  unfold across
  simp only [add_div,mul_div_assoc]
  linarith only [h,mul_le_mul_of_nonneg_left sums (sq_nonneg p),side A B ha hb,
    side B D hb hd,side D A hd ha]

/-- First star inequality (F) for the actual faces of the retained set.
    The same ε pays for the minimum row and the errors of the three blocks. -/
public theorem star_cost {x y : ℝ} (hd : C.Dense x y)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 < δ)
    (col : V → Fin 3) (z : V) (A B D : Finset V)
    (hab : ∀ u ∈ A, ∀ v ∈ B, col u ≠ col v)
    (hbd : ∀ u ∈ B, ∀ v ∈ D, col u ≠ col v)
    (hda : ∀ u ∈ D, ∀ v ∈ A, col u ≠ col v)
    {p r ε : ℝ} (hpv : 0 ≤ p) (hr : 0 ≤ r) (he : r ≤ ε)
    (ha : p*sizeR A ≤ 1+r) (hb : p*sizeR B ≤ 1+r) (hc : p*sizeR D ≤ 1+r)
    (hcost : 4*((1+r)^2-1)+p^2*across A B D (priceError C φ col)/δ ≤ ε)
    (R : Finset V) (hR : R = A ∪ B ∪ D) (hne : R.Nonempty)
    (hadj : ∀ u ∈ R, C.graph.Adj z u)
    (hsize : |p*sizeR R-3| ≤ r)
    (hclass : ∀ u ∈ R, p*sizeR (R.filter fun v => col u = col v) ≤ 1+r)
    (hrow : ∀ u ∈ R, 2-r ≤ p*((1-2*x-y)*C.order - (C.order-sizeR R) -
      (∑ v ∈ R, priceError C φ col u v)/δ))
    (harm : ∀ u ∈ R, 2*r*(1-arm φ δ z u+4*max 0 (-1-arm φ δ z u)) ≤ ε) :
    3/2*(p^2*across A B D (fun u v => incident C u v z)-2) ≤
      (p*∑ v ∈ R, φ s(z,v)) + p*sizeR R*δ + 5/2*ε := by
  let L := fun v => low (arm φ δ z v)
  let l := p*∑ v ∈ R, L v
  let W := p*∑ v ∈ R, arm φ δ z v
  let Z := p^2*across A B D (fun u v => incident C u v z)
  have hd1 : Disjoint A B := disjoint_left.mpr fun u hu hv => hab u hu u hv rfl
  have hd2 : Disjoint (A ∪ B) D := by
    refine disjoint_left.mpr fun u hu hv => ?_
    rcases mem_union.mp hu with hu|hu
    · exact hda u hv u hu rfl
    exact hbd u hu u hv rfl
  have hsum : l = p*(∑ v ∈ A, L v) + p*(∑ v ∈ B, L v) + p*(∑ v ∈ D, L v) := by
    unfold l
    rw [hR,sum_union hd2,sum_union hd1,mul_add,mul_add]
  have hz : Z ≤ 3-max 0 (l-1)+ε := by
    rw [hsum]
    exact (star_faces C hφ hp col z A B D hab hbd hda hpv hr ha hb hc).trans
      (add_le_add le_rfl hcost)
  have hw : W = (p*∑ v ∈ R, φ s(z,v))+p*sizeR R*δ := by
    unfold W arm sizeR
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [← hw]
  obtain ⟨u,hu,hmin⟩ := exists_min_image R (arm φ δ z) hne
  rcases le_total (arm φ δ z u) (1/2) with h|h
  · have hh := star_geometry C hd hφ hp col (hadj u hu) R hpv hr hsize h hmin
      (hclass u hu) (hrow u hu)
    exact (star_bound h (hh.trans (add_le_add le_rfl (harm u hu))) hz).1
  have h1 := sum_le_sum (s := R) fun v hv => h.trans (hmin v hv)
  rw [sum_const,nsmul_eq_mul] at h1
  change sizeR R*(1/2) ≤ _ at h1
  have h2 : p*(sizeR R*(1/2)) ≤ W := mul_le_mul_of_nonneg_left h1 hpv
  change 3/2*(Z-2) ≤ _
  linarith only [h2,(abs_le.mp hsize).1,hz,le_max_left 0 (l-1),hr,he]

/- Pair accounts on a partition of the actual skeleton. -/
@[expose] public def price (φ : Sym2 V → ℝ) (u v : V) :=
  if C.graph.Adj u v then φ s(u,v) else 0

@[expose] public def diagonalBlocks (A B D : Finset V) (f : V → V → ℝ) :=
  block A A f + block B B f + block D D f

@[expose] public def coreChange (φ : Sym2 V → ℝ) (A B D : Finset V) :=
  diagonalBlocks A B D (fun u v => price C φ u v - 2*(1-gap C u v))/2 +
  across A B D (fun u v => price C φ u v + (1-gap C u v))

omit [Fintype V] in
private lemma block_union {A B : Finset V} (hab : Disjoint A B)
    (D : Finset V) (f : V → V → ℝ) :
    block (A ∪ B) D f = block A D f + block B D f := sum_union hab

omit [Fintype V] [DecidableEq V] in
private lemma block_symm (A B : Finset V) {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    block A B f = block B A f := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => hf u v

omit [Fintype V] in
private lemma split_pair {A B : Finset V} (hab : Disjoint A B)
    {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    block (A ∪ B) (A ∪ B) f = block A A f + block B B f + 2*block A B f := by
  rw [block_union hab,block_symm A (A ∪ B) hf,block_symm B (A ∪ B) hf,
    block_union hab,block_union hab,block_symm B A hf]
  ring

omit [Fintype V] in
private lemma split_core {A B D : Finset V} (hab : Disjoint A B)
    (hd : Disjoint (A ∪ B) D) {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    block (A ∪ B ∪ D) (A ∪ B ∪ D) f = diagonalBlocks A B D f + 2*across A B D f := by
  rw [split_pair hd hf,split_pair hab hf,block_union hab,block_symm A D hf]
  unfold diagonalBlocks across
  ring

omit [Fintype V] [DecidableEq V] in
private lemma price_symm (φ : Sym2 V → ℝ) (u v : V) : price C φ u v = price C φ v u := by
  unfold price
  rw [show s(u,v) = s(v,u) from Sym2.eq_swap]
  by_cases h : C.graph.Adj u v
  · simp [h,h.symm]
  simp [h,show ¬ C.graph.Adj v u from fun e => h e.symm]

omit [Fintype V] [DecidableEq V] in
private lemma gap_symm (u v : V) : gap C u v = gap C v u := by
  by_cases h : C.graph.Adj u v
  · simp [gap,h,h.symm]
  simp [gap,h,show ¬ C.graph.Adj v u from fun e => h e.symm]

private lemma missing_budget {x y : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x) (R : Finset V) :
    block R R (gap C) ≤ x*C.order^2 := by
  refine (gap_block C hd R R).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (size_le C R) (mul_nonneg hx C.order_nonneg)]

/-- All absent incidences, including the diagonal, are charged to the
    degree deficit. A missing cross pair returns three units. -/
public theorem model_cost {x y : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x)
    (φ : Sym2 V → ℝ) {A B D : Finset V} (hab : Disjoint A B) (hd' : Disjoint (A ∪ B) D) :
    -(x*C.order^2)+3*across A B D (gap C)+coreChange C φ A B D ≤
      block (A ∪ B ∪ D) (A ∪ B ∪ D) (price C φ)/2 := by
  have hm := missing_budget C hd hx (A ∪ B ∪ D)
  rw [split_core hab hd' (gap_symm C)] at hm
  rw [split_core hab hd' (price_symm C φ)]
  have inside (U : Finset V) :
      block U U (fun u v => price C φ u v - 2*(1-gap C u v)) =
      block U U (price C φ) - 2*(sizeR U^2-block U U (gap C)) := by
    simp only [block,sizeR,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,pow_two]
  have cross (U W : Finset V) :
      block U W (fun u v => price C φ u v + (1-gap C u v)) =
      block U W (price C φ) + (sizeR U*sizeR W-block U W (gap C)) := by
    simp only [block,sizeR,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  unfold coreChange
  unfold diagonalBlocks across at hm ⊢
  simp only [inside,cross]
  linarith only [hm,sq_nonneg (sizeR A-sizeR B),sq_nonneg (sizeR B-sizeR D),
    sq_nonneg (sizeR D-sizeR A)]

@[expose] public def armNorm (φ : Sym2 V → ℝ) (R : Finset V) (u : V) :=
  ∑ z ∈ R, |price C φ u z|

public theorem exceptional_internal {x y : ℝ} (hd : C.Dense x y)
    (hr : 4*x+3*y ≤ 1) (hy : 0 ≤ y)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (R S : Finset V)
    (hcov : R ∪ S = univ) (ht : 6*sizeR S ≤ C.order) :
    C.order*(block S S (fun u v => |price C φ u v|) - block S S (price C φ)) ≤
      12*sizeR S*∑ u ∈ S, armNorm C φ R u := by
  have hn (u : V) : 0 ≤ armNorm C φ R u := sum_nonneg fun _ _ => abs_nonneg _
  have point (u v : V) :
      C.order*(|price C φ u v| - price C φ u v) ≤ 6*(armNorm C φ R u+armNorm C φ R v) := by
    by_cases ha : C.graph.Adj u v
    · rw [price,ite_eq_left ha]
      rcases le_total 0 (φ s(u,v)) with hp|hp
      · rw [abs_of_nonneg hp,sub_self,mul_zero]
        exact mul_nonneg (by norm_num) (add_nonneg (hn u) (hn v))
      let T := C.link u v \ S
      have htR : T ⊆ R := by
        intro z hz
        exact (mem_union.mp (show z ∈ R ∪ S by rw [hcov]; exact mem_univ _)).resolve_right
          (mem_sdiff.mp hz).2
      have hc : C.order/3 ≤ sizeR T := by
        have h := card_sdiff_lower (C.link u v) S
        unfold T sizeR
        unfold sizeR at ht
        linarith only [h,ht,C.link_card_lower hd ha,
          mul_le_mul_of_nonneg_right hr C.order_nonneg,mul_nonneg hy C.order_nonneg]
      have h (z : V) (hz : z ∈ T) : -φ s(u,v) ≤ |price C φ u z|+|price C φ v z| := by
        have he := C.mem_link.mp (mem_sdiff.mp hz).1
        obtain ⟨_,b,c⟩ := C.tri_adj he
        rw [price,ite_eq_left b,price,ite_eq_left c]
        linarith only [hφ u v z he,le_abs_self (φ s(u,z)),le_abs_self (φ s(v,z))]
      have hs := sum_le_sum (s := T) h
      rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hs
      have hl (i : V) : (∑ z ∈ T, |price C φ i z|) ≤ armNorm C φ R i :=
        sum_le_sum_of_subset_of_nonneg htR (fun _ _ _ => abs_nonneg _)
      rw [abs_of_nonpos hp]
      unfold sizeR at hc
      linarith only [hs,hl u,hl v,mul_le_mul_of_nonneg_right hc (neg_nonneg.mpr hp)]
    rw [price,ite_eq_right ha,abs_zero,sub_zero,mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (hn u) (hn v))
  have h := sum_le_sum (s := S) fun u _ => sum_le_sum (s := S) fun v _ => point u v
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  unfold sizeR block
  linarith only [h]

/-- Lower bound for the actual price total. The factor 1/2 on the S×S
    block divides out its two orientations. -/
public theorem core_payment {x y : ℝ} (hd : C.Dense x y)
    (hr : 4*x+3*y ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ)
    {A B D S : Finset V} (hab : Disjoint A B) (hd' : Disjoint (A ∪ B) D)
    (hsep : Disjoint (A ∪ B ∪ D) S) (hcov : (A ∪ B ∪ D) ∪ S = univ)
    (ht : 6*sizeR S ≤ C.order) :
    let R := A ∪ B ∪ D;
    -(x*C.order^3) + 3*(C.order*across A B D (gap C)) +
      C.order*coreChange C φ A B D +
      C.order*block S S (fun u v => |price C φ u v|)/2 +
      C.order*block S R (price C φ) ≤
        C.order*edgeTotal C φ + 6*sizeR S*∑ u ∈ S, armNorm C φ R u := by
  have h := split_pair hsep (price_symm C φ)
  rw [hcov,block_symm (A ∪ B ∪ D) S (price_symm C φ)] at h
  have e : block univ univ (price C φ) = 2*edgeTotal C φ := by
    unfold block edgeTotal
    simp only [Complex.nbrs,sum_filter,price]
    ring
  rw [e] at h
  have h1 := model_cost C hd hx φ hab hd'
  have h2 := exceptional_internal C hd hr hy hφ _ _ hcov ht
  dsimp only
  linarith only [h2,mul_le_mul_of_nonneg_left h1 C.order_nonneg,
    congrArg (fun a => C.order*a) h]

/-- Conditional local ratio on a given partition, with the actual
    unordered edge totals. No extension-count hypothesis is supplied. -/
public theorem local_ratio {x y σ t : ℝ} (hd : C.Dense x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ σ) (hr : 4*x+3*y+σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (ht0 : 0 ≤ t) (ht : t < 1) (hn : 0 < C.order)
    (A B D S : Finset V)
    (hab : Disjoint A B) (hd' : Disjoint (A ∪ B) D)
    (hsep : Disjoint (A ∪ B ∪ D) S) (hcov : (A ∪ B ∪ D) ∪ S = univ)
    (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B) (hc : C.order/4 ≤ sizeR D)
    (hsz : 6*sizeR S ≤ C.order)
    {G H d L K c κ η ε : ℝ}
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hdist : 0 ≤ d) (he : 0 ≤ ε)
    (hη : 0 < η) (hu : η ≤ 1/8) (hk : 0 < κ)
    (hkη : κ ≤ η) (hkA : κ*K ≤ 1/36) (hkc : κ ≤ 2*η*c)
    (hcore : G/36+H ≤ C.order*coreChange C φ A B D+ε/2)
    (hss : 12*sizeR S*(∑ u ∈ S, armNorm C φ (A ∪ B ∪ D) u) ≤ ε)
    (hstar : 3/2*(9*exceptionalFaces C A B D S - 2*sizeR S*C.order^2) ≤
      3*C.order*block S (A ∪ B ∪ D) (price C φ)+ε)
    (hstable : c*d ≤ 3*C.order*block S (A ∪ B ∪ D) (price C φ)+ε)
    (hfit : L ≤ K*G+H+C.order*block S S (fun u v => |price C φ u v|)/2+d/3+ε)
    (hh : C.order*across A B D (overrun C φ t) ≤ H)
    (hg : geomError C x S (across A B D (share C φ t)) ≤ ε)
    (htail : 3*t*C.order*across A B D (share C φ t) ≤ ε)
    (herr : 5*ε ≤ κ*(x*C.order^3+L+σ*C.order^3))
    (hden : 2*redMass C φ+edgeTotal C φ ≤ (2/3+η)*C.order^2) :
    (3/4-5*η)*σ*(2*redMass C φ+edgeTotal C φ) ≤ edgeTotal C φ := by
  obtain ⟨hAB,hD⟩ := disjoint_union_left.mp hsep
  obtain ⟨hA,hB⟩ := disjoint_union_left.mp hAB
  have htot : sizeR A+sizeR B+sizeR D+sizeR S=C.order := by
    have h := congrArg Finset.card hcov
    rw [card_union_of_disjoint hsep,card_union_of_disjoint hd',card_union_of_disjoint hab,
      card_univ] at h
    unfold sizeR Complex.order
    exact_mod_cast h
  have hF : 0 ≤ C.order*block S S (fun u v => |price C φ u v|)/2 :=
    div_nonneg (mul_nonneg hn.le (block_nn (fun _ _ => abs_nonneg _) S S)) (by norm_num)
  have h1 := core_payment C hd (by linarith) hx hy hφ hab hd' hsep hcov hsz
  dsimp only at h1
  have h2 := balance_from_host C hd hx hy hs hr hφ ht0 ht hn A B D S hA hB hD ha hb hc
    htot hG hH hF hdist he hη hu hk hkη hkA hkc
    (Δ := C.order*edgeTotal C φ) (by linarith only [h1,hcore,hss]) hstar hstable hfit hh hg htail herr
  have h3 : (1/2-2*η)*σ*C.order^2 ≤ edgeTotal C φ := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h2]
  have h4 : 0 ≤ 3/4-5*η := by linarith
  linarith only [h3,mul_le_mul_of_nonneg_left hden (mul_nonneg h4 hs),
    mul_nonneg (mul_nonneg hη.le hs) (sq_nonneg C.order),
    mul_nonneg (mul_nonneg (sq_nonneg η) hs) (sq_nonneg C.order)]

/- Stability of the shifted arms. Counting with real weight p per vertex
   lets the same proof handle all retained orders. -/
@[expose] public def cell (col : V → Fin 3) (i : Fin 3) (v : V) : ℝ :=
  if col v = i then 1 else 0

@[expose] public def profile (col : V → Fin 3) (i : Fin 3) (v : V) :=
  3*cell col i v - 1

omit [Fintype V] [DecidableEq V] in
private lemma high_class (a : V → ℝ) (col : V → Fin 3) (R : Finset V) (p : ℝ) :
    ∃ i, p*sizeR R - (p*∑ v ∈ R, low (a v)) ≤
      3*(p*∑ v ∈ R, (1-low (a v))*cell col i v) := by
  let H (i : Fin 3) := p*∑ v ∈ R, (1-low (a v))*cell col i v
  have h : H 0 + H 1 + H 2 = p*sizeR R - (p*∑ v ∈ R, low (a v)) := by
    have point (v : V) : (1-low (a v))*cell col 0 v + (1-low (a v))*cell col 1 v +
        (1-low (a v))*cell col 2 v = 1-low (a v) := by
      unfold cell
      generalize col v = i
      fin_cases i <;> norm_num
    unfold H
    rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
    simp_rw [point]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,mul_sub]
    rfl
  by_contra! hh
  have small (i : Fin 3) : 3*H i < p*sizeR R - (p*∑ v ∈ R, low (a v)) := hh i
  linarith only [h,small 0,small 1,small 2]

omit [Fintype V] [DecidableEq V] in
private lemma shifted_profile (a : V → ℝ) (col : V → Fin 3) (R : Finset V)
    {p r E : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1/32)
    (hE : 0 ≤ E) (hE' : E ≤ 1/8) (hsize : |p*sizeR R-3| ≤ r)
    (hclass : ∀ i, 1-3*r ≤ p*∑ v ∈ R, cell col i v)
    (hW : (p*∑ v ∈ R, a v) ≤ E) (hL : 2-E ≤ p*∑ v ∈ R, low (a v))
    (hmin : ∀ v ∈ R, -1-2*E ≤ a v)
    (houtside : ∀ u ∈ R, a u < 1/2 →
      1-2*r ≤ p*∑ v ∈ R, (1-low (a v))*(1-cell col (col u) v))
    (X : V → ℝ) (hx : ∀ v ∈ R, X v = 0 ∨ (X v = 1 ∧ 2-2*E ≤ a v ∧ 1/2 ≤ a v))
    (hX : 1-2*r ≤ p*∑ v ∈ R, X v) :
    ∃ i, (p*∑ v ∈ R, |a v - profile col i v|) ≤ 24*(E+r) := by
  obtain ⟨i,hi⟩ := high_class a col R p
  obtain ⟨h₁,h₂⟩ := abs_le.mp hsize
  have hh (u : V) (hu : u ∈ R) (he : col u = i) : 1/2 ≤ a u := by
    by_contra! h
    have ho := houtside u hu h
    rw [he] at ho
    have sum : (p*∑ v ∈ R, (1-low (a v))*cell col i v) +
        (p*∑ v ∈ R, (1-low (a v))*(1-cell col i v)) =
        p*sizeR R - (p*∑ v ∈ R, low (a v)) := by
      rw [← mul_add,← sum_add_distrib]
      simp only [← mul_add,add_sub_cancel,mul_one]
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,mul_sub]
      rfl
    linarith only [ho,sum,hi,h₂,hL,hE',hr']
  have point (v : V) (hv : v ∈ R) :
      |a v - profile col i v| ≤ a v - (3*cell col i v - 1) +
        4*E+3*(1-low (a v)-X v) := by
    have ha := hmin v hv
    unfold profile cell low
    rcases hx v hv with h|⟨h,h',h''⟩
    · rw [h]
      by_cases e : col v = i
      · have h1 := hh v hv e
        rw [ite_eq_left e,ite_eq_right (not_lt.mpr h1)]
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      rw [ite_eq_right e]
      split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [h,ite_eq_right (not_lt.mpr h'')]
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨i,?_⟩
  have hs := sum_le_sum (s := R) point
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hs
  have hb : p*sizeR R ≤ 4 := by linarith
  unfold sizeR at h₂ hb
  linarith only [mul_le_mul_of_nonneg_left hs hp,hclass i,hW,hL,hX,h₂,
    mul_le_mul_of_nonneg_right hb hE,hE,hr]
omit [Fintype V] in
private lemma cross_value {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 ≤ δ)
    (col : V → Fin 3) (z u v : V) :
    crossKept C φ δ col z u v = 0 ∨ (crossKept C φ δ col z u v = 1 ∧
      col u ≠ col v ∧ 1 ≤ arm φ δ z u + arm φ δ z v) := by
  by_cases a : col u = col v
  · exact Or.inl (by simp [crossKept,a])
  rw [crossKept,ite_eq_right a]
  unfold kept
  rw [ite_eq_right a]
  split
  · rename_i h
    have ht := hφ z u v h.1
    unfold arm
    exact Or.inr ⟨rfl,a,by linarith [h.2]⟩
  exact Or.inl rfl

omit [Fintype V] in
private lemma deep_arm {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 ≤ δ)
    (col : V → Fin 3) (z u v : V)
    (hle : arm φ δ z u ≤ arm φ δ z v) :
    arm φ δ z u + 2*(-1-arm φ δ z u)*kept C φ δ col z u v +
      3*crossKept C φ δ col z u v ≤ arm φ δ z v := by
  unfold crossKept kept arm
  unfold arm at hle
  by_cases h : C.Tri z u v
  · have ht := hφ z u v h
    simp only [h,true_and]
    split_ifs <;> linarith
  simp [h,hle]

omit [Fintype V] in
private lemma deep_minimum {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 ≤ δ)
    (col : V → Fin 3) (z u : V) (R : Finset V)
    {p r : ℝ} (hpv : 0 ≤ p) (hsize : |p*sizeR R-3| ≤ r)
    (hm : arm φ δ z u ≤ -1) (hle : ∀ v ∈ R, arm φ δ z u ≤ arm φ δ z v)
    (hdeg : 2-r ≤ p*(∑ v ∈ R, kept C φ δ col z u v))
    (hcross : 1-2*r ≤ p*(∑ v ∈ R, crossKept C φ δ col z u v)) :
    -1-arm φ δ z u ≤ (p*∑ v ∈ R, arm φ δ z v) + (4-3*arm φ δ z u)*r := by
  have h := sum_le_sum (s := R) fun v hv => deep_arm C hφ hp col z u v (hle v hv)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  unfold sizeR at hsize
  linarith only [mul_le_mul_of_nonneg_left h hpv,hcross,
    mul_le_mul_of_nonneg_left hdeg (show 0 ≤ -1-arm φ δ z u by linarith),
    mul_le_mul_of_nonpos_left (abs_le.mp hsize).2 (show arm φ δ z u ≤ 0 by linarith)]

omit [Fintype V] [DecidableEq V] in
private lemma near_minimum {l m W r Z E : ℝ} (hr : 0 ≤ r) (hm : m ≤ 1/2)
    (hL : l ≤ 2+3*r) (hW : W+Z+5*r ≤ E) (he : E ≤ 1/8)
    (h : 2-l/2+m*(l-1)+2*max 0 (-1-m)*max 0 (l-1) ≤ W+Z) :
    0 ≤ E ∧ 2-E ≤ l ∧ |1+m| ≤ 2*E := by
  have hl : 1 ≤ l := by
    by_contra! ha
    rw [max_eq_left (by linarith : l-1 ≤ 0)] at h
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm) (sub_nonpos.mpr ha.le)]
  have hg := (star_bound hm h (C := 3-max 0 (l-1)+Z) le_rfl).2 hl
  have h0 := mul_nonneg (abs_nonneg (1+m)) (sub_nonneg.mpr hl)
  have h1 : 3/2 ≤ l := by linarith
  refine ⟨by linarith,by linarith,?_⟩
  linarith [mul_nonneg (abs_nonneg (1+m)) (sub_nonneg.mpr h1)]

omit [Fintype V] [DecidableEq V] in
private lemma coarse_profile (a : V → ℝ) (col : V → Fin 3) (R : Finset V)
    {p r E : ℝ} (hp : 0 ≤ p) (hr : r ≤ 1/32) (hE : 1/8 ≤ E)
    (hsize : |p*sizeR R-3| ≤ r) (hW : (p*∑ v ∈ R, a v) ≤ E)
    (hmin : ∀ v ∈ R, -1-E ≤ a v) :
    ∃ i, (p*∑ v ∈ R, |a v - profile col i v|) ≤ 112*E := by
  have point (v : V) (hv : v ∈ R) : |a v-profile col 0 v| ≤ a v + (4+2*E) := by
    have hl := hmin v hv
    unfold profile cell
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  have h := sum_le_sum (s := R) point
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have hs : p*sizeR R ≤ 49/16 := by linarith [(abs_le.mp hsize).2]
  unfold sizeR at hs
  exact ⟨0,by linarith only [hW,hE,mul_le_mul_of_nonneg_left h hp,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ 4+2*E by linarith)]⟩

/-- The second retained-star inequality. The distance is to one of the
    three actual color profiles. There is no assumption on the maximum price. -/
public theorem star_stability {x y : ℝ} (hd : C.Dense x y)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {δ : ℝ} (hp : 0 < δ)
    (col : V → Fin 3) (z : V) (R : Finset V) (hne : R.Nonempty)
    (hadj : ∀ u ∈ R, C.graph.Adj z u)
    {p r ε : ℝ} (hpv : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ 1/32)
    (hsize : |p*sizeR R-3| ≤ r)
    (hlower : ∀ i, 1-3*r ≤ p*∑ v ∈ R, cell col i v)
    (hclass : ∀ u ∈ R, p*sizeR (R.filter fun v => col u = col v) ≤ 1+r)
    (hrow : ∀ u ∈ R, 2-r ≤ p*((1-2*x-y)*C.order - (C.order-sizeR R) -
      (∑ v ∈ R, priceError C φ col u v)/δ))
    (harm : ∀ u ∈ R, r*(7+10*max 0 (-arm φ δ z u)) ≤ ε) :
    ∃ i, (p*∑ v ∈ R, |arm φ δ z v - profile col i v|) ≤
      112*((p*∑ v ∈ R, arm φ δ z v)+ε) := by
  let a := arm φ δ z
  let W := p*∑ v ∈ R, a v
  let E := W+ε
  obtain ⟨u,hu,hmin⟩ := exists_min_image R a hne
  let m := a u
  let l := p*∑ v ∈ R, low (a v)
  let X := crossKept C φ δ col z u
  have hW : W ≤ E := by
    have he : 0 ≤ ε := le_trans (mul_nonneg hr (by positivity)) (harm u hu)
    exact le_add_of_nonneg_right he
  have he : r*(7+10*max 0 (-m)) ≤ ε := harm u hu
  have hh (v : V) (hv : v ∈ R) := cross_supply C hd φ hp col (hadj v hv) R hpv
    (hclass v hv) (hrow v hv)
  have hX : 1-2*r ≤ p*∑ v ∈ R, X v := hh u hu
  have hdeg := (hrow u hu).trans (mul_le_mul_of_nonneg_left
    (retained_degree C hd φ hp col (hadj u hu) R) hpv)
  have hl : -1-E ≤ m ∨ -1 ≤ m := by
    rcases le_total m (-1) with h|h
    · have ha := deep_minimum C hφ hp.le col z u R hpv hsize h hmin hdeg hX
      change -1-m ≤ W+(4-3*m)*r at ha
      left
      unfold E
      linarith only [ha,he,mul_le_mul_of_nonneg_left
        (show 4-3*m ≤ 7+10*max 0 (-m) by linarith [le_max_right 0 (-m),le_max_left 0 (-m)]) hr]
    exact Or.inr h
  change ∃ i, (p*∑ v ∈ R, |a v-profile col i v|) ≤ 112*E
  rcases le_total (1/8) E with big|small
  · apply coarse_profile a col R hpv hr' big hsize hW
    intro v hv
    have hmv : m ≤ a v := hmin v hv
    rcases hl with hl|hl <;> linarith
  have hm : m ≤ 1/2 := by
    by_contra! h
    have h1 := sum_le_sum (s := R) fun v hv => h.le.trans (hmin v hv)
    rw [sum_const,nsmul_eq_mul] at h1
    have h2 : p*(sizeR R*(1/2)) ≤ W := mul_le_mul_of_nonneg_left h1 hpv
    linarith only [h2,(abs_le.mp hsize).1,hr',hW,small]
  have ho (i : V) (hi : i ∈ R) (hai : a i < 1/2) :
      1-2*r ≤ p*∑ v ∈ R, (1-low (a v))*(1-cell col (col i) v) := by
    refine (hh i hi).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) hpv)
    rcases cross_value C hφ hp.le col z i v with hz|⟨hz,hne',h1⟩
    · rw [hz]
      exact mul_nonneg (sub_nonneg.mpr (low_range _).2)
        (sub_nonneg.mpr (by unfold cell; split <;> norm_num))
    have high : 1/2 ≤ a v := by
      change 1 ≤ a i+a v at h1
      linarith
    rw [hz,low,ite_eq_right (not_lt.mpr high)]
    simp [cell,Ne.symm hne']
  have hL : l ≤ 2+3*r := by
    have hh' (v : V) : X v ≤ 1-low (a v) := by
      rcases cross_value C hφ hp.le col z u v with hz|⟨hz,_,h1⟩
      · exact hz.le.trans (sub_nonneg.mpr (low_range _).2)
      change 1 ≤ m+a v at h1
      unfold X low
      rw [hz,ite_eq_right (by linarith : ¬ a v < 1/2)]
      norm_num
    have h1 := hX.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum (s := R) fun v _ => hh' v) hpv)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,mul_sub] at h1
    unfold l
    unfold sizeR at hsize
    linarith only [h1,(abs_le.mp hsize).2]
  let Z := 2*r*(1-m+4*max 0 (-1-m))
  have hc : W+Z+5*r ≤ E := by
    have hm' : max 0 (-1-m) ≤ max 0 (-m) :=
      max_le (le_max_left _ _) (by linarith [le_max_right 0 (-m)])
    have h1 : 2*(1-m+4*max 0 (-1-m))+5 ≤ 7+10*max 0 (-m) := by linarith [le_max_right 0 (-m)]
    unfold E Z
    linarith only [he,mul_le_mul_of_nonneg_left h1 hr]
  have ht := star_geometry C hd hφ hp col (hadj u hu) R hpv hr hsize hm hmin
    (hclass u hu) (hrow u hu)
  obtain ⟨hE,hlo,hclose⟩ := near_minimum hr hm hL hc small ht
  have hmin' (v : V) (hv : v ∈ R) : -1-2*E ≤ a v := by
    have hmv : m ≤ a v := hmin v hv
    linarith only [hmv,(abs_le.mp hclose).1]
  have hx (v : V) (_ : v ∈ R) : X v = 0 ∨ (X v = 1 ∧ 2-2*E ≤ a v ∧ 1/2 ≤ a v) := by
    rcases cross_value C hφ hp.le col z u v with h|⟨h,_,h1⟩
    · exact Or.inl h
    change 1 ≤ m + a v at h1
    exact Or.inr ⟨h,by linarith [(abs_le.mp hclose).2],by linarith⟩
  obtain ⟨i,h⟩ := shifted_profile a col R hpv hr hr' hE small hsize hlower hW hlo hmin' ho X hx hX
  have hrE : r/2 ≤ E := by
    have hz : 2-l/2+m*(l-1)+2*max 0 (-1-m)*max 0 (l-1) ≤ W+Z := ht
    have hl1 : 1 ≤ l := by linarith
    have hg := (star_bound hm hz (C := 3-max 0 (l-1)+(W+Z-W)) (by linarith)).2 hl1
    linarith [mul_nonneg (abs_nonneg (1+m)) (sub_nonneg.mpr hl1)]
  exact ⟨i,by linarith⟩

/- One-sided truncation on the core. Every edge keeps the first t units
   of its increase, including edges whose remaining excess paid for (H). -/

@[expose] public def changeOn (φ : Sym2 V → ℝ) (col : V → Fin 3) (u v : V) :=
  if C.graph.Adj u v then φ s(u,v)-model col u v else 0

@[expose] public def capped (φ : Sym2 V → ℝ) (col : V → Fin 3) (t : ℝ) (u v : V) :=
  min t (changeOn C φ col u v)

omit [Fintype V] [DecidableEq V] in
public theorem cross_overrun (φ : Sym2 V → ℝ) (col : V → Fin 3)
    {t : ℝ} (ht : 0 ≤ t) {u v : V} (h : col u ≠ col v) :
    changeOn C φ col u v - capped C φ col t u v = overrun C φ t u v := by
  unfold capped changeOn overrun model
  rw [ite_eq_right h]
  by_cases a : C.graph.Adj u v
  · simp only [a,↓reduceIte]
    rcases le_total t (φ s(u,v)-(-1)) with h1|h1
    · rw [min_eq_left h1,max_eq_right (by linarith : 0 ≤ φ s(u,v)+1-t)]
      ring
    rw [min_eq_right h1,max_eq_left (by linarith : φ s(u,v)+1-t ≤ 0)]
    ring
  simp [a,min_eq_right ht]

/-- W consists of possible third vertices on which the three model
    prices add to zero. Only the errors in the two endpoint rows enter. -/
public theorem core_lower {x y : ℝ} (hd : C.Dense x y)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (col : V → Fin 3)
    {u v : V} (huv : C.graph.Adj u v) (W : Finset V)
    (hzero : ∀ z ∈ W, model col u v + model col u z + model col v z = 0)
    {t : ℝ} (ht : 0 ≤ t) (hsize : 0 < sizeR W-(2*x+y)*C.order)
    (hrows : (∑ z ∈ W, (priceError C φ col u z + priceError C φ col v z)) ≤
      t/2*(sizeR W-(2*x+y)*C.order)) :
    -(t/2) ≤ changeOn C φ col u v := by
  let I := W ∩ C.link u v
  have hI : sizeR W-(2*x+y)*C.order ≤ sizeR I := by
    have h : sizeR W + ((C.link u v).card : ℝ) - C.order ≤ sizeR I :=
      card_inter_lower W (C.link u v)
    linarith only [h,C.link_card_lower hd huv]
  have point (z : V) (hz : z ∈ I) :
      -changeOn C φ col u v ≤ priceError C φ col u z + priceError C φ col v z := by
    obtain ⟨hw,hl⟩ := mem_inter.mp hz
    have hf := C.mem_link.mp hl
    obtain ⟨_,h1,h2⟩ := C.tri_adj hf
    simp only [changeOn,priceError,huv,h1,h2,↓reduceIte]
    linarith only [hφ u v z hf,hzero z hw,
      le_abs_self (φ s(u,z)-model col u z),le_abs_self (φ s(v,z)-model col v z)]
  have h := (sum_le_sum (s := I) point).trans
    (sum_le_sum_of_subset_of_nonneg (show I ⊆ W from inter_subset_left) (fun z _ _ => by
      unfold priceError
      split_ifs <;> positivity))
  rw [sum_const,nsmul_eq_mul] at h
  change sizeR I * (-changeOn C φ col u v) ≤ _ at h
  apply le_of_mul_le_mul_left _ (hsize.trans_le hI)
  linarith only [h,hrows,mul_le_mul_of_nonneg_left hI ht]

omit [Fintype V] [DecidableEq V] in
private lemma cap_sum {a b d t : ℝ} (ha : -(t/2) ≤ a) (hb : -(t/2) ≤ b)
    (hd : -(t/2) ≤ d) (ht : 0 ≤ t) (hs : 0 ≤ a+b+d) :
    0 ≤ min t a + min t b + min t d := by
  rcases min_choice t a with h|h <;> rcases min_choice t b with i|i <;>
    rcases min_choice t d with j|j <;> rw [h,i,j] <;>
    linarith

/-- Truncation at t preserves a nonnegative sum on each mixed face.
    The bound below charges a nonface by 3t/2, regardless of large edges. -/
public theorem mixed_cap {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (col : V → Fin 3)
    {u v z : V} (hzero : model col u v + model col u z + model col v z = 0)
    {t : ℝ} (ht : 0 ≤ t)
    (ha : -(t/2) ≤ changeOn C φ col u v) (hb : -(t/2) ≤ changeOn C φ col u z)
    (hd : -(t/2) ≤ changeOn C φ col v z) :
    -(3*t/2)*(1-incident C u v z) ≤
      capped C φ col t u v + capped C φ col t u z + capped C φ col t v z := by
  unfold capped incident
  split
  · rename_i h
    rw [sub_self,mul_zero]
    apply cap_sum ha hb hd ht
    obtain ⟨a,b,d⟩ := C.tri_adj h
    simp only [changeOn,a,b,d,↓reduceIte]
    linarith only [hzero,hφ u v z h]
  have h : -(t/2) ≤ t := by linarith
  linarith only [le_min h ha,le_min h hb,le_min h hd]

/-- The whole positive tail cancels when comparing two scales. -/
public theorem cap_rescale {t : ℝ} (ht : 0 ≤ t) (d b : ℝ) :
    |d-b| - |d| ≤ |min t d-b| - |min t d| := by
  rcases le_total d t with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h,abs_of_nonneg ht,abs_of_nonneg (ht.trans h)]
  have a := abs_add_le (d-t) (t-b)
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at a
  rw [show d-t+(t-b) = d-b by ring] at a
  linarith

/-- One row budget controls every negative arm, including discarded rows.
    Positive prices are never truncated. -/
public theorem negative_arm {x y : ℝ} (hd : C.Dense x y)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (col : V → Fin 3)
    {z u : V} (hu : C.graph.Adj z u) (U : Finset V)
    {p : ℝ} (hp : 0 ≤ p)
    (hs : 1 ≤ p*(sizeR U-(2*x+y)*C.order)) :
    -φ s(z,u) ≤ 2+p*∑ v ∈ U, (|φ s(z,v)|+priceError C φ col u v) := by
  let I := U ∩ C.link z u
  have hi : 1 ≤ p*sizeR I := by
    have h : sizeR U + ((C.link z u).card : ℝ) - C.order ≤ sizeR I :=
      card_inter_lower U (C.link z u)
    exact hs.trans (mul_le_mul_of_nonneg_left (by linarith only [h,C.link_card_lower hd hu]) hp)
  have hnn (v : V) : 0 ≤ |φ s(z,v)|+priceError C φ col u v := by
    unfold priceError
    split <;> positivity
  rcases le_total 0 (-φ s(z,u)-2) with h|h
  · have point (v : V) (hv : v ∈ I) :
        -φ s(z,u)-2 ≤ |φ s(z,v)|+priceError C φ col u v := by
      have ht := C.mem_link.mp (mem_inter.mp hv).2
      have hm : model col u v ≤ 2 := by unfold model; split <;> norm_num
      rw [priceError,ite_eq_left (C.tri_adj ht).2.2]
      linarith only [hφ z u v ht,hm,le_abs_self (φ s(z,v)),le_abs_self (φ s(u,v)-model col u v)]
    have h1 := (sum_le_sum (s := I) point).trans
      (sum_le_sum_of_subset_of_nonneg (show I ⊆ U from inter_subset_left) (fun v _ _ => hnn v))
    rw [sum_const,nsmul_eq_mul] at h1
    unfold sizeR at hi
    linarith only [mul_le_mul_of_nonneg_right hi h,mul_le_mul_of_nonneg_left h1 hp]
  linarith only [h,mul_nonneg hp (sum_nonneg (s := U) fun v _ => hnn v)]

omit [Fintype V] in
/-- Restore the shifted and discarded arms in the second star estimate.
    The omitted positive mass pays for its own distance. -/
public theorem restore_profile (φ : Sym2 V → ℝ) (col : V → Fin 3)
    (z : V) (R J : Finset V) (hRJ : Disjoint R J)
    {p δ M ε : ℝ} (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hM : 0 ≤ M) (hneg : ∀ v ∈ J, -φ s(z,v) ≤ M)
    (h : ∃ i, (p*∑ v ∈ R, |arm φ δ z v-profile col i v|) ≤
      112*((p*∑ v ∈ R, arm φ δ z v)+ε)) :
    ∃ i, (p*∑ v ∈ R ∪ J, |φ s(z,v)-profile col i v|) ≤
      112*((p*∑ v ∈ R ∪ J, φ s(z,v))+ε) +
        113*p*sizeR R*δ + p*sizeR J*(2+113*M) := by
  obtain ⟨i,hi⟩ := h
  have a (v : V) : |φ s(z,v)-profile col i v| ≤ |arm φ δ z v-profile col i v|+δ := by
    unfold arm
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (φ s(z,v)+δ-profile col i v),
      neg_le_abs (φ s(z,v)+δ-profile col i v)]
  have b (v : V) (hv : v ∈ J) :
      |φ s(z,v)-profile col i v| ≤ 112*φ s(z,v)+(2+113*M) := by
    have hn := hneg v hv
    unfold profile cell
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  have h1 := sum_le_sum (s := R) fun v _ => a v
  have h2 := sum_le_sum (s := J) b
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h1
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h2
  unfold arm at hi h1
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hi
  refine ⟨i,?_⟩
  rw [sum_union hRJ,sum_union hRJ]
  unfold sizeR
  linarith only [hi,mul_le_mul_of_nonneg_left h1 hp,mul_le_mul_of_nonneg_left h2 hp]

omit [Fintype V] [DecidableEq V] in
private lemma lost_block (g : V → V → ℝ) (hg : ∀ u v, g u v ≤ 1) {A B U W : Finset V} (ha : A ⊆ U) (hb : B ⊆ W) :
    block U W g - block A B g ≤
      sizeR U*sizeR W - sizeR A*sizeR B := by
  let f (u v : V) := 1-g u v
  have nn (u v : V) : 0 ≤ f u v := sub_nonneg.mpr (hg u v)
  have h : block A B f ≤ block U W f := by
    unfold block
    have h1 (u : V) : (∑ v ∈ B, f u v) ≤ ∑ v ∈ W, f u v :=
      sum_le_sum_of_subset_of_nonneg hb (fun v _ _ => nn u v)
    exact (sum_le_sum (s := A) fun u _ => h1 u).trans
      (sum_le_sum_of_subset_of_nonneg ha (fun u _ _ => sum_nonneg fun v _ => nn u v))
  unfold block f at h
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  unfold block sizeR
  linarith only [h]

omit [Fintype V] in
/-- Restore the first star estimate, charging at most the number of
    additional cross pairs, with the same coefficient 3/2. -/
public theorem restore_cost (φ : Sym2 V → ℝ) (z : V)
    (g : V → V → ℝ) (hg : ∀ u v, g u v ≤ 1)
    {A B D U V' W : Finset V} (ha : A ⊆ U) (hb : B ⊆ V') (hd : D ⊆ W)
    (R J : Finset V) (hRJ : Disjoint R J)
    {p M ε : ℝ} (hp : 0 ≤ p) (hneg : ∀ v ∈ J, -φ s(z,v) ≤ M)
    (h : 3/2*(p^2*across A B D g-2) ≤
      (p*∑ v ∈ R, φ s(z,v))+ε) :
    3/2*(p^2*across U V' W g-2) ≤
      (p*∑ v ∈ R ∪ J, φ s(z,v))+ε+p*sizeR J*M+
        3/2*p^2*(sizeR U*sizeR V'+sizeR V'*sizeR W+sizeR W*sizeR U-
          (sizeR A*sizeR B+sizeR B*sizeR D+sizeR D*sizeR A)) := by
  have h1 := add_le_add (add_le_add (lost_block g hg ha hb) (lost_block g hg hb hd))
    (lost_block g hg hd ha)
  have h2 := sum_le_sum (s := J) hneg
  rw [sum_neg_distrib,sum_const,nsmul_eq_mul] at h2
  change -(∑ v ∈ J, φ s(z,v)) ≤ sizeR J*M at h2
  rw [sum_union hRJ]
  unfold across at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_left h1 (sq_nonneg p),mul_le_mul_of_nonneg_left h2 hp]

end DLP.LiuBridge.TripartiteCost

#print axioms DLP.LiuBridge.TripartiteCost.share_range
#print axioms DLP.LiuBridge.TripartiteCost.absent_share
#print axioms DLP.LiuBridge.TripartiteCost.share_price
#print axioms DLP.LiuBridge.TripartiteCost.face_share
#print axioms DLP.LiuBridge.TripartiteCost.reserve_nn
#print axioms DLP.LiuBridge.TripartiteCost.no_face
#print axioms DLP.LiuBridge.TripartiteCost.core_point
#print axioms DLP.LiuBridge.TripartiteCost.exceptional_point
#print axioms DLP.LiuBridge.TripartiteCost.reserve_row
#print axioms DLP.LiuBridge.TripartiteCost.gap_row
#print axioms DLP.LiuBridge.TripartiteCost.rotate
#print axioms DLP.LiuBridge.TripartiteCost.cyclic
#print axioms DLP.LiuBridge.TripartiteCost.box_pair
#print axioms DLP.LiuBridge.TripartiteCost.box_const
#print axioms DLP.LiuBridge.TripartiteCost.box_le
#print axioms DLP.LiuBridge.TripartiteCost.core_count
#print axioms DLP.LiuBridge.TripartiteCost.reserve_pair
#print axioms DLP.LiuBridge.TripartiteCost.gap_block
#print axioms DLP.LiuBridge.TripartiteCost.side_count
#print axioms DLP.LiuBridge.TripartiteCost.extension_count
#print axioms DLP.LiuBridge.TripartiteCost.base_point
#print axioms DLP.LiuBridge.TripartiteCost.base_count
#print axioms DLP.LiuBridge.TripartiteCost.mixed_nonfaces
#print axioms DLP.LiuBridge.TripartiteCost.block_nn
#print axioms DLP.LiuBridge.TripartiteCost.size_le
#print axioms DLP.LiuBridge.TripartiteCost.class_upper
#print axioms DLP.LiuBridge.TripartiteCost.share_total
#print axioms DLP.LiuBridge.TripartiteCost.size_center
#print axioms DLP.LiuBridge.TripartiteCost.base_product
#print axioms DLP.LiuBridge.TripartiteCost.upper_term
#print axioms DLP.LiuBridge.TripartiteCost.extension_H
#print axioms DLP.LiuBridge.TripartiteCost.gap_nn
#print axioms DLP.LiuBridge.TripartiteCost.share_payment
#print axioms DLP.LiuBridge.TripartiteCost.balance_from_host
#print axioms DLP.LiuBridge.TripartiteCost.low_range
#print axioms DLP.LiuBridge.TripartiteCost.arm_point
#print axioms DLP.LiuBridge.TripartiteCost.star_from_link
#print axioms DLP.LiuBridge.TripartiteCost.retained_degree
#print axioms DLP.LiuBridge.TripartiteCost.cross_supply
#print axioms DLP.LiuBridge.TripartiteCost.star_geometry
#print axioms DLP.LiuBridge.TripartiteCost.low_pair
#print axioms DLP.LiuBridge.TripartiteCost.low_block
#print axioms DLP.LiuBridge.TripartiteCost.three_low
#print axioms DLP.LiuBridge.TripartiteCost.star_faces
#print axioms DLP.LiuBridge.TripartiteCost.star_cost
#print axioms DLP.LiuBridge.TripartiteCost.block_union
#print axioms DLP.LiuBridge.TripartiteCost.block_symm
#print axioms DLP.LiuBridge.TripartiteCost.split_pair
#print axioms DLP.LiuBridge.TripartiteCost.split_core
#print axioms DLP.LiuBridge.TripartiteCost.price_symm
#print axioms DLP.LiuBridge.TripartiteCost.gap_symm
#print axioms DLP.LiuBridge.TripartiteCost.missing_budget
#print axioms DLP.LiuBridge.TripartiteCost.model_cost
#print axioms DLP.LiuBridge.TripartiteCost.exceptional_internal
#print axioms DLP.LiuBridge.TripartiteCost.core_payment
#print axioms DLP.LiuBridge.TripartiteCost.local_ratio
#print axioms DLP.LiuBridge.TripartiteCost.high_class
#print axioms DLP.LiuBridge.TripartiteCost.shifted_profile
#print axioms DLP.LiuBridge.TripartiteCost.cross_value
#print axioms DLP.LiuBridge.TripartiteCost.deep_arm
#print axioms DLP.LiuBridge.TripartiteCost.deep_minimum
#print axioms DLP.LiuBridge.TripartiteCost.near_minimum
#print axioms DLP.LiuBridge.TripartiteCost.coarse_profile
#print axioms DLP.LiuBridge.TripartiteCost.star_stability
#print axioms DLP.LiuBridge.TripartiteCost.cross_overrun
#print axioms DLP.LiuBridge.TripartiteCost.core_lower
#print axioms DLP.LiuBridge.TripartiteCost.cap_sum
#print axioms DLP.LiuBridge.TripartiteCost.mixed_cap
#print axioms DLP.LiuBridge.TripartiteCost.cap_rescale
#print axioms DLP.LiuBridge.TripartiteCost.negative_arm
#print axioms DLP.LiuBridge.TripartiteCost.restore_profile
#print axioms DLP.LiuBridge.TripartiteCost.lost_block
#print axioms DLP.LiuBridge.TripartiteCost.restore_cost
-- FINAL-TRIPCOST

