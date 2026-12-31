module
public import Mathlib.Tactic
public import Rigidity

open Finset Classical Filter Topology
noncomputable section
namespace DLP.LiuBridge
open TripartiteCost
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

/- Unnormalized row sums, but entries have been divided by 6Y. -/
@[expose] public def folded (a : ℝ) : ℝ := min a (1-a)
@[expose] public def sepRows (h : V → V → ℝ) (u v : V) :=
  ∑ z, |folded (h u z)-folded (h v z)|
@[expose] public def rowSum (h : V → V → ℝ) (u : V) := ∑ v, h u v
@[expose] public def rowBall (h : V → V → ℝ) (u : V) (r : ℝ) :=
  univ.filter fun v => sepRows h u v ≤ r
@[expose] public def rowZeros (h : V → V → ℝ) (u : V) (e r : ℝ) :=
  univ.filter fun v => h u v ≤ e ∧ sepRows h u v ≤ r
@[expose] public def linkDefect (h : V → V → ℝ) (u v : V) :=
  ∑ z, |h u z+h v z-incident C u v z|

omit [Fintype V] [DecidableEq V] in
private lemma sc_mono {A B : Finset V} (h : A ⊆ B) : sizeR A ≤ sizeR B :=
  Nat.cast_le.mpr (card_le_card h)

omit [Fintype V] in
private lemma sc_join (A B : Finset V) :
    sizeR (A ∪ B) + sizeR (A ∩ B) = sizeR A+sizeR B := by
  unfold sizeR
  exact_mod_cast card_union_add_card_inter A B

omit [Fintype V] in
private lemma sc_diff {A B : Finset V} (h : A ⊆ B) :
    sizeR (B \ A) = sizeR B-sizeR A := by
  unfold sizeR
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

omit [Fintype V] in
private lemma sc_dis {A B : Finset V} (h : Disjoint A B) :
    sizeR (A ∪ B) = sizeR A+sizeR B := by
  unfold sizeR
  exact_mod_cast card_union_of_disjoint h

omit [Fintype V] in
private lemma sc_remove (A B : Finset V) : sizeR A-sizeR B ≤ sizeR (A \ B) := by
  have h : A ⊆ (A \ B) ∪ B := by
    intro v hv
    by_cases b : v ∈ B
    · exact mem_union.mpr (.inr b)
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hv,b⟩))
  have k : 0 ≤ sizeR ((A \ B) ∩ B) := Nat.cast_nonneg _
  linarith only [k,sc_mono h,sc_join (A \ B) B]

omit [DecidableEq V] in
private lemma sc_all : sizeR (univ : Finset V) = C.order := by simp [sizeR,Complex.order]

omit [DecidableEq V] in
private lemma sc_max (A : Finset V) : sizeR A ≤ C.order :=
  (sc_mono (subset_univ A)).trans_eq (sc_all C)

omit [Fintype V] [DecidableEq V] in
private lemma sc_pos {A : Finset V} (h : 0 < sizeR A) : A.Nonempty :=
  card_pos.mp (Nat.cast_pos.mp h)

omit [DecidableEq V] in
private lemma sep_sym (h : V → V → ℝ) (u v : V) :
    sepRows h u v = sepRows h v u :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

omit [DecidableEq V] in
private lemma sep_tri (h : V → V → ℝ) (u v w : V) :
    sepRows h u w ≤ sepRows h u v + sepRows h v w := by
  unfold sepRows
  rw [← sum_add_distrib]
  exact sum_le_sum fun z _ => abs_sub_le _ _ _

omit [DecidableEq V] in
private lemma ball_in {h : V → V → ℝ} {u v : V} {a b : ℝ} (hv : sepRows h u v ≤ a) :
    rowBall h v b ⊆ rowBall h u (a+b) := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,(sep_tri h u v z).trans (add_le_add hv (mem_filter.mp hz).2)⟩

omit [DecidableEq V] in
private lemma ball_dis {h : V → V → ℝ} {u v : V} {a b : ℝ} (hv : a+b < sepRows h u v) :
    Disjoint (rowBall h u a) (rowBall h v b) := by
  refine disjoint_left.mpr fun z i j => ?_
  have ht := sep_tri h u z v
  rw [sep_sym h z v] at ht
  exact (not_le.mpr hv) (ht.trans (add_le_add (mem_filter.mp i).2 (mem_filter.mp j).2))

omit [DecidableEq V] in
private lemma zeros_sub (h : V → V → ℝ) (u : V) (e r : ℝ) :
    rowZeros h u e r ⊆ rowBall h u r :=
  fun _ hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2⟩

/-- Four pairwise distant typical rows cannot coexist. -/
public theorem three_centers (h : V → V → ℝ) (r : ℝ) (T : Finset V)
    (big : ∀ u ∈ T, C.order/4 < sizeR (rowBall h u r))
    (far : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → 2*r < sepRows h u v) :
    T.card ≤ 3 := by
  by_contra! ht
  have hd : Set.PairwiseDisjoint (↑T : Set V) (fun u => rowBall h u r) := by
    intro u hu v hv ne
    exact ball_dis (by linarith only [far u hu v hv ne])
  have h1 := sc_max C (T.biUnion fun u => rowBall h u r)
  unfold sizeR at h1
  rw [card_biUnion hd,Nat.cast_sum] at h1
  have h2 := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < T.card)) big
  rw [sum_const,nsmul_eq_mul] at h2
  unfold sizeR at h2
  have h3 : (4:ℝ) ≤ T.card := by exact_mod_cast (show 4 ≤ T.card by omega)
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 C.order_nonneg]

/- A good link gives many small entries in the two rows simultaneously.
   Nonedges in either row are allowed at this stage. -/
@[expose] public def rowLeak (h : V → V → ℝ) (u v : V) :=
  max 0 (sepRows h u v-12*(Fintype.card V : ℝ)*folded (h u v))

@[expose] public def tightPair (h : V → V → ℝ) (q e : ℝ) (u v : V) : Prop :=
  sepRows h u v ≤ e*C.order ∧ linkDefect C h u v ≤ e^2*C.order ∧
    ((C.link u v).card : ℝ) ≤ (q+e)*C.order ∧
    rowSum h u + rowSum h v ≤ (q+e)*C.order

@[expose] public def cleanRow (h : V → V → ℝ) (e : ℝ) (u : V) : Prop :=
  (∑ v, rowLeak h u v) ≤ e^2*C.order^2

@[expose] public def closeThirds (h : V → V → ℝ) (e : ℝ) (u v : V) :=
  univ.filter fun z => h u z ≤ e ∧ h v z ≤ e ∧ sepRows h u z ≤ 13*e*C.order

omit [DecidableEq V] in
private lemma leak_bound (h : V → V → ℝ) (u v : V) :
    sepRows h u v ≤ 12*C.order*folded (h u v)+rowLeak h u v :=
  sub_le_iff_le_add'.mp (le_max_right _ _)

public theorem common_small {h : V → V → ℝ} {q e : ℝ} (he : 0 < e)
    (hn : 0 < C.order) (nonneg : ∀ u v, 0 ≤ h u v)
    {u v : V} (a : cleanRow C h e u) (b : tightPair C h q e u v) :
    (1-q-3*e)*C.order ≤ sizeR (closeThirds C h e u v) := by
  let T := closeThirds C h e u v
  have pt (z : V) :
      e*C.order ≤ e*C.order*(if z ∈ T then 1 else 0) +
        e*C.order*(if z ∈ C.link u v then 1 else 0) +
        C.order*|h u z+h v z-incident C u v z|+rowLeak h u z := by
    have h0 : 0 ≤ rowLeak h u z := le_max_left _ _
    have hp := mul_nonneg hn.le (abs_nonneg (h u z+h v z-incident C u v z))
    by_cases m : z ∈ T
    · rw [ite_eq_left m]
      split <;> linarith only [h0,hp,mul_pos he hn]
    rw [ite_eq_right m]
    by_cases l : z ∈ C.link u v
    · rw [ite_eq_left l]
      linarith only [h0,hp]
    rw [ite_eq_right l,incident,ite_eq_right (mt C.mem_link.mpr l)]
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (h u z+h v z-0)) hn.le
    by_cases t : h u z+h v z ≤ e
    · have i : h u z ≤ e := by linarith only [t,nonneg v z]
      have j : h v z ≤ e := by linarith only [t,nonneg u z]
      have k : 13*e*C.order < sepRows h u z :=
        lt_of_not_ge fun k => m (mem_filter.mpr ⟨mem_univ _,i,j,k⟩)
      have fi : folded (h u z) ≤ e := (min_le_left _ _).trans i
      have lk : e*C.order ≤ rowLeak h u z := by
        linarith only [k,leak_bound C h u z,mul_le_mul_of_nonneg_left fi hn.le]
      linarith only [lk,mul_nonneg hn.le (abs_nonneg (h u z+h v z-0))]
    linarith only [hh,h0,mul_lt_mul_of_pos_left (lt_of_not_ge t) hn]
  have h1 := sum_le_sum (s := univ) fun z _ => pt z
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,card_univ,mul_one] at h1
  obtain ⟨_,b1,b2,_⟩ := b
  unfold linkDefect at b1
  unfold cleanRow at a
  apply le_of_mul_le_mul_left _ (mul_pos he hn)
  change _ ≤ e*C.order*sizeR T
  unfold sizeR
  change e*(C.order*C.order) ≤ _ at h1
  linarith only [h1,a,mul_le_mul_of_nonneg_left b1 hn.le,mul_le_mul_of_nonneg_left b2
    (mul_pos he hn).le]

/-- Two layers suffice. An endpoint in G has a partner in T, and an
    endpoint in T has a partner in B. The partners need not be unique. -/
public structure RowData (h : V → V → ℝ) (q e : ℝ) (B T G : Finset V) : Prop where
  pos : 0 < C.order
  scale : 0 < e
  tiny : e ≤ 1/10000
  lower : 7/12 ≤ q
  upper : q ≤ 2/3
  symm : ∀ u v, h u v = h v u
  range : ∀ u v, 0 ≤ h u v ∧ h u v ≤ 1
  degree : ∀ u, (3*q/2)*C.order ≤ C.degree u
  few : (1-e)*C.order ≤ sizeR G
  gt : G ⊆ T
  tb : T ⊆ B
  clean : ∀ u ∈ B, cleanRow C h e u
  first : ∀ u ∈ T, ∃ v ∈ B, tightPair C h q e u v
  second : ∀ u ∈ G, ∃ v ∈ T, tightPair C h q e u v
  compare : ∀ u ∈ B, ∀ v ∈ B, C.graph.Adj u v → h u v ≤ e →
    (q-6*e)*C.order + linkDefect C h u v ≤ rowSum h u+rowSum h v
  expand : ∀ (H : Finset V) (u : V) (r : ℝ),
    H ⊆ rowBall h u r → 2*sizeR H > sizeR (rowBall h u (r+e*C.order))+e*C.order →
    ∃ v ∈ H, ∃ z ∈ H, tightPair C h q e v z

variable {C} {h : V → V → ℝ} {q e : ℝ} {B T G : Finset V}

private lemma meet_lower (C : Complex V) (U W : Finset V) :
    sizeR U + sizeR W - C.order ≤ sizeR (U ∩ W) := by
  linarith only [sc_join U W,sc_max C (U ∪ W)]

omit [DecidableEq V] in
private lemma bmono {u : V} {r s : ℝ} (hrs : r ≤ s) :
    rowBall h u r ⊆ rowBall h u s :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans hrs⟩

private lemma small_supply (a : RowData C h q e B T G) {u : V} (hu : u ∈ T) :
    (1-q-3*e)*C.order ≤ sizeR (rowZeros h u e (13*e*C.order)) := by
  obtain ⟨v,_,hv⟩ := a.first u hu
  refine (common_small C a.scale a.pos (fun i j => (a.range i j).1)
    (a.clean u (a.tb hu)) hv).trans (sc_mono ?_)
  intro z hz
  obtain ⟨_,i,_,k⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_univ _,i,k⟩

public theorem typical_centers (a : RowData C h q e B T G) (U : Finset V) (hU : U ⊆ T)
    (far : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → 2*(13*e*C.order) < sepRows h u v) :
    U.card ≤ 3 := by
  refine three_centers C h _ U ?_ far
  intro u hu
  have l := (small_supply a (hU hu)).trans (sc_mono (zeros_sub h u e _))
  have k : 1/4 < 1-q-3*e := by linarith only [a.upper,a.tiny]
  linarith only [l,mul_lt_mul_of_pos_right k a.pos]

/-- All small present neighbors of a low row would have high row sum.
    The expansion estimate forces two of them to be partners. -/
public theorem small_side_lower (a : RowData C h q e B T G)
    {u : V} (hu : u ∈ T) (hs : sizeR (rowBall h u (14*e*C.order)) ≤ C.order/2) :
    (q/2-7*e)*C.order ≤ rowSum h u := by
  let Z := rowZeros h u e (13*e*C.order)
  let H := Z ∩ C.nbrs u ∩ G
  have h1 : q/2*C.order-4*e*C.order ≤ sizeR H := by
    have d : 3*q/2*C.order ≤ sizeR (C.nbrs u) := a.degree u
    have l : (1-q-3*e)*C.order ≤ sizeR Z := small_supply a hu
    unfold H
    linarith only [meet_lower C Z (C.nbrs u),meet_lower C (Z ∩ C.nbrs u) G,a.few,l,d]
  have h2 : H ⊆ rowBall h u (13*e*C.order) := fun _ m =>
    zeros_sub _ _ _ _ (mem_inter.mp (mem_inter.mp m).1).1
  have h3 : 2*sizeR H > sizeR (rowBall h u (13*e*C.order+e*C.order))+e*C.order := by
    rw [show 13*e*C.order+e*C.order=14*e*C.order by ring]
    linarith only [h1,hs,mul_lt_mul_of_pos_right (show 1/2+9*e < q by
      linarith only [a.lower,a.tiny]) a.pos]
  obtain ⟨v,hv,z,hz,b⟩ := a.expand H u _ h2 h3
  have low (j : V) (hj : j ∈ H) : (q-6*e)*C.order ≤ rowSum h u+rowSum h j := by
    obtain ⟨i,k⟩ := mem_inter.mp hj
    obtain ⟨m,l⟩ := mem_inter.mp i
    have f := a.compare u (a.tb hu) j (a.tb (a.gt k)) (C.mem_nbrs.mp l) (mem_filter.mp m).2.1
    exact le_trans (le_add_of_nonneg_right (show 0 ≤ linkDefect C h u j by
      unfold linkDefect; positivity)) f
  linarith only [low v hv,low z hz,b.2.2.2,mul_pos a.scale a.pos]

private lemma triangle_rows (a : RowData C h q e B T G) {u : V} (hu : u ∈ G)
    (hs : sizeR (rowBall h u (30*e*C.order)) ≤ C.order/2) :
    ∃ v z, linkDefect C h u v + linkDefect C h u z + linkDefect C h v z ≤ 45*e*C.order := by
  obtain ⟨v,hv,b⟩ := a.second u hu
  let Z := closeThirds C h e u v
  have wide : (1-q-3*e)*C.order ≤ sizeR Z :=
    common_small C a.scale a.pos (fun i j => (a.range i j).1) (a.clean u (a.tb (a.gt hu))) b
  have d (i : V) : 3*q/2*C.order ≤ sizeR (C.nbrs i) := a.degree i
  have nx : 0 < sizeR (Z ∩ C.nbrs u ∩ C.nbrs v ∩ G) := by
    linarith only [meet_lower C Z (C.nbrs u),meet_lower C (Z ∩ C.nbrs u) (C.nbrs v),
      meet_lower C (Z ∩ C.nbrs u ∩ C.nbrs v) G,wide,d u,d v,a.few,
      mul_lt_mul_of_pos_right (show 1+4*e < 2*q by linarith only [a.lower,a.tiny]) a.pos]
  obtain ⟨z,hz⟩ := sc_pos nx
  obtain ⟨k,hzg⟩ := mem_inter.mp hz
  obtain ⟨l,hvz⟩ := mem_inter.mp k
  obtain ⟨m,huz⟩ := mem_inter.mp l
  obtain ⟨_,h1,h2,h3⟩ := mem_filter.mp m
  obtain ⟨w,hw,c⟩ := a.second z hzg
  have sw : sizeR (rowBall h w (14*e*C.order)) ≤ C.order/2 := by
    have r : sepRows h u w ≤ 16*e*C.order :=
      (sep_tri _ _ z _).trans (by linarith only [h3,c.1,mul_pos a.scale a.pos])
    have j := sc_mono (ball_in (b := 14*e*C.order) r)
    rw [show 16*e*C.order+14*e*C.order=30*e*C.order by ring] at j
    exact j.trans hs
  have g := a.compare u (a.tb (a.gt hu)) z (a.tb (a.gt hzg)) (C.mem_nbrs.mp huz) h1
  have g' := a.compare v (a.tb hv) z (a.tb (a.gt hzg)) (C.mem_nbrs.mp hvz) h2
  refine ⟨v,z,?_⟩
  linarith only [g,g',small_side_lower a hw sw,b.2.2.2,c.2.2.2,b.2.1,mul_pos a.scale a.pos,
    mul_le_mul_of_nonneg_right (show e^2 ≤ e by nlinarith only [a.scale,a.tiny]) a.pos.le]


@[expose] public def rowTax (x : ℝ) := min (2*x) (1-x)

private lemma tax_alternative {x y z i j k : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) (hk : k = 0 ∨ k = 1) :
    folded x ≤ |x+y-i|+|x+z-j|+|y+z-k| ∨
    1/2-rowTax x ≤ |x+y-i|+|x+z-j|+|y+z-k| := by
  have r : folded x ≤ x := min_le_left _ _
  have s : folded x ≤ 1-x := min_le_right _ _
  rcases hi with rfl|rfl
  · left
    linarith only [r,le_abs_self (x+y-0),hy,abs_nonneg (x+z-j),abs_nonneg (y+z-k)]
  rcases hj with rfl|rfl
  · left
    linarith only [r,le_abs_self (x+z-0),hz,abs_nonneg (x+y-1),abs_nonneg (y+z-k)]
  rcases hk with rfl|rfl
  · left
    linarith only [s,neg_le_abs (x+y-1),abs_nonneg (x+z-1),le_abs_self (y+z-0),hz]
  right
  unfold rowTax
  rw [sub_le_comm]
  apply le_min <;> linarith only [le_abs_self (x+y-1),le_abs_self (x+z-1),
    neg_le_abs (x+y-1),neg_le_abs (x+z-1),le_abs_self (y+z-1),neg_le_abs (y+z-1)]

variable {p : ℝ}
private lemma distant_tax (a : RowData C h q e B T G)
    (hp : 0 < p) (h1 : p ≤ 1/100) (he : 20000*e ≤ p^2)
    {u : V} (hu : u ∈ G) (hs : sizeR (rowBall h u (30*e*C.order)) ≤ C.order/2)
    (W : Finset V) (hw : ∀ i ∈ W, p*C.order ≤ sepRows h u i) :
    sizeR W / 2 - p*C.order/10 ≤ ∑ i ∈ W, rowTax (h u i) := by
  obtain ⟨v,z,ht⟩ := triangle_rows a hu hs
  let d (i : V) := |h u i+h v i-incident C u v i| + |h u i+h z i-incident C u z i| +
    |h v i+h z i-incident C v z i|
  have dp (i : V) : 0 ≤ d i := by unfold d; positivity
  have point (i : V) (hi : i ∈ W) :
      p*C.order*(1/2-rowTax (h u i)) ≤ 12*C.order*d i+rowLeak h u i := by
    have ind (s t : V) : incident C s t i = 0 ∨ incident C s t i = 1 := by
      unfold incident
      split <;> simp
    have ht' : folded (h u i) ≤ d i ∨ 1/2-rowTax (h u i) ≤ d i :=
      tax_alternative (a.range v i).1 (a.range z i).1
        (ind u v) (ind u z) (ind v z)
    rcases ht' with r|r
    · have nn : 0 ≤ rowTax (h u i) := le_min (by linarith only [(a.range u i).1])
        (sub_nonneg.mpr (a.range u i).2)
      linarith only [leak_bound C h u i,hw i hi,mul_le_mul_of_nonneg_left r a.pos.le,
        mul_nonneg (mul_pos hp a.pos).le nn,mul_pos hp a.pos]
    have hn : 0 ≤ rowLeak h u i := le_max_left _ _
    exact (mul_le_mul_of_nonneg_left r (mul_pos hp a.pos).le).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show p ≤ 12 by linarith only [h1]) a.pos.le) (dp i)).trans (le_add_of_nonneg_right hn))
  have s := sum_le_sum point
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at s
  have b : ∑ i ∈ W, d i ≤ 45*e*C.order := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => dp i)).trans ?_
    simp only [d,sum_add_distrib]
    exact ht
  have c : ∑ i ∈ W, rowLeak h u i ≤ e^2*C.order^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left _ _)).trans
      (a.clean u (a.tb (a.gt hu)))
  have t : 540*e+e^2 ≤ p^2/10 := by nlinarith only [a.scale,a.tiny,he]
  apply le_of_mul_le_mul_left _ (mul_pos hp a.pos)
  unfold sizeR
  linarith only [s,c,mul_le_mul_of_nonneg_left b a.pos.le,
    mul_le_mul_of_nonneg_right t (sq_nonneg C.order)]

omit [DecidableEq V] in
private lemma sum_rectangle (f : V → V → ℝ) (nn : ∀ u v, 0 ≤ f u v)
    (sx : ∀ u v, f u v = f v u) {A W : Finset V} (h : Disjoint A W) :
    2*(∑ u ∈ A, ∑ v ∈ W, f u v) ≤ ∑ u, ∑ v, f u v := by
  classical
  have b : (∑ v ∈ W, ∑ u ∈ A, f v u) = ∑ u ∈ A, ∑ v ∈ W, f u v := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun u _ => sx _ _
  rw [two_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (A ∪ W))
    (fun i _ _ => sum_nonneg fun j _ => nn i j))
  rw [sum_union h]
  apply add_le_add
  · exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun j _ _ => nn i j
  rw [← b]
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun j _ _ => nn i j

private lemma row_scales (hp : 0 < p) (h1 : p ≤ 1/100) (he : 20000*e ≤ p^2) :
    100*e ≤ p := by nlinarith only [hp,h1,he]

private lemma small_ball_impossible (a : RowData C h q e B T G)
    (hp : 0 < p) (h1 : p ≤ 1/100) (he : 20000*e ≤ p^2)
    (mass : (∑ i, ∑ j, rowTax (h i j)) ≤ (1/6-p)*C.order^2)
    {u : V} (hu : u ∈ G) : C.order/2 < sizeR (rowBall h u (4*p*C.order)) := by
  by_contra! hs
  let U := rowBall h u (4*p*C.order)
  let W := univ \ U
  let A := rowZeros h u e (13*e*C.order) ∩ G
  have wn : C.order/2 ≤ sizeR W := by
    unfold W
    rw [sc_diff (subset_univ _),sc_all C]
    change sizeR U ≤ _ at hs
    linarith only [hs]
  have en : 100*e*C.order ≤ p*C.order :=
    mul_le_mul_of_nonneg_right (row_scales hp h1 he) a.pos.le
  have an : (1/3-p)*C.order ≤ sizeR A := by
    unfold A
    linarith only [meet_lower C (rowZeros h u e (13*e*C.order)) G,small_supply a (a.gt hu),
      a.few,mul_le_mul_of_nonneg_right a.upper a.pos.le,en,mul_pos a.scale a.pos]
  have inside (v : V) (hv : v ∈ A) : sepRows h u v ≤ 13*e*C.order :=
    (mem_filter.mp (mem_inter.mp hv).1).2.2
  have outside (i : V) (hi : i ∈ W) : 4*p*C.order < sepRows h u i :=
    lt_of_not_ge fun k => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,k⟩)
  have dis : Disjoint A W := disjoint_left.mpr fun i hi hj => by
    linarith only [inside i hi,outside i hj,en,mul_pos hp a.pos]
  have per (v : V) (hv : v ∈ A) :
      (1/4-p/10)*C.order ≤ ∑ i ∈ W, rowTax (h v i) := by
    have s : sizeR (rowBall h v (30*e*C.order)) ≤ C.order/2 := by
      refine le_trans (sc_mono ((ball_in (inside v hv)).trans (bmono ?_))) hs
      linarith only [en,mul_pos hp a.pos]
    refine le_trans (by linarith only [wn] : _ ≤ sizeR W/2-p*C.order/10)
      (distant_tax a hp h1 he (mem_inter.mp hv).2 s W ?_)
    intro i hi
    linarith only [outside i hi,inside v hv,sep_tri h u v i,en,mul_pos hp a.pos]
  have nn (i j : V) : 0 ≤ rowTax (h i j) :=
    le_min (by linarith only [(a.range i j).1]) (sub_nonneg.mpr (a.range i j).2)
  have ub := (sum_rectangle (fun i j => rowTax (h i j)) nn
    (fun i j => congrArg rowTax (a.symm i j)) dis).trans mass
  have lb := sum_le_sum per
  rw [sum_const,nsmul_eq_mul] at lb
  have k := mul_le_mul_of_nonneg_right an
    (mul_nonneg (show 0 ≤ 1/4-p/10 by linarith only [h1]) a.pos.le)
  have j : 1/6-p < 2*(1/3-p)*(1/4-p/10) := by nlinarith only [hp,sq_nonneg p]
  unfold sizeR at k
  linarith only [lb,k,ub,mul_lt_mul_of_pos_right j (pow_pos a.pos 2)]

public theorem row_diameter (a : RowData C h q e B T G)
    (hp : 0 < p) (h1 : p ≤ 1/100) (he : 20000*e ≤ p^2)
    (mass : (∑ i, ∑ j, rowTax (h i j)) ≤ (1/6-p)*C.order^2)
    {u v : V} (hu : u ∈ G) (hv : v ∈ G) : sepRows h u v ≤ 8*p*C.order := by
  by_contra! hf
  have d : Disjoint (rowBall h u (4*p*C.order)) (rowBall h v (4*p*C.order)) :=
    ball_dis (by linarith only [hf])
  have m := sc_max C (rowBall h u (4*p*C.order) ∪ rowBall h v (4*p*C.order))
  rw [sc_dis d] at m
  linarith only [m,small_ball_impossible a hp h1 he mass hu,
    small_ball_impossible a hp h1 he mass hv]

private lemma typical_sum (C : Complex V) (f : V → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (few : (1-e)*C.order ≤ sizeR G)
    (typ : ∀ i ∈ G, f i ≤ c*C.order) (bound : ∀ i, f i ≤ C.order) :
    (∑ i, f i) ≤ (c+e)*C.order^2 := by
  have i := sum_le_sum typ
  have j := sum_le_sum (s := univ \ G) fun v _ => bound v
  rw [sum_const,nsmul_eq_mul] at i j
  change _ ≤ sizeR (univ \ G)*C.order at j
  rw [sc_diff (subset_univ _),sc_all C] at j
  change _ ≤ sizeR G*(c*C.order) at i
  rw [← sum_sdiff (f := f) (subset_univ G)]
  linarith only [i,j,mul_le_mul_of_nonneg_right (sc_max C G) (mul_nonneg hc C.order_nonneg),
    mul_le_mul_of_nonneg_right few C.order_nonneg]

/-- Finite version of the one-group argument. -/
public theorem rows_binary (a : RowData C h q e B T G)
    (hp : 0 < p) (h1 : p ≤ 1/100) (he : 20000*e ≤ p^2)
    (mass : (∑ i, ∑ j, rowTax (h i j)) ≤ (1/6-p)*C.order^2) :
    (∑ i, ∑ j, folded (h i j)) ≤ 50*p*C.order^2 := by
  obtain ⟨u,hu⟩ := sc_pos ((mul_pos (show 0 < 1-e by linarith only [a.tiny]) a.pos).trans_le a.few)
  let Z := rowZeros h u e (13*e*C.order) ∩ G
  have big : C.order/4 ≤ sizeR Z := by
    unfold Z
    linarith only [meet_lower C (rowZeros h u e (13*e*C.order)) G,
      small_supply a (a.gt hu),a.few,
      mul_le_mul_of_nonneg_right (show 1/4 ≤ 1-q-4*e by linarith only [a.upper,a.tiny]) a.pos.le]
  have range (i j : V) : folded (h i j) ≤ 1 :=
    (min_le_left _ _).trans (a.range i j).2
  have bound (S : Finset V) (i : V) : (∑ j ∈ S, folded (h i j)) ≤ C.order := by
    have b := sum_le_sum (s := S) fun j _ => range i j
    rw [sum_const,nsmul_eq_mul,mul_one] at b
    exact b.trans (sc_max C S)
  have compare (S : Finset V) (i j : V) :
      (∑ k ∈ S, folded (h i k)) ≤ (∑ k ∈ S, folded (h j k))+sepRows h i j := by
    rw [← sub_le_iff_le_add',← sum_sub_distrib]
    exact (sum_le_sum (fun _ _ => le_abs_self _)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
  have b : (∑ i ∈ Z, folded (h u i)) ≤ e*C.order := by
    have t := sum_le_sum (s := Z) fun i hi =>
      (show folded (h u i) ≤ e from (min_le_left _ _).trans (mem_filter.mp (mem_inter.mp hi).1).2.1)
    rw [sum_const,nsmul_eq_mul,mul_comm] at t
    exact t.trans (mul_le_mul_of_nonneg_left (sc_max C Z) a.scale.le)
  have k := row_scales hp h1 he
  have c : (∑ i, ∑ j ∈ Z, folded (h i j)) ≤ (e+8*p+e)*C.order^2 := by
    refine typical_sum C _ (by linarith only [hp,a.scale]) a.few ?_ (bound Z)
    intro i hi
    linarith only [compare Z i u,b,row_diameter a hp h1 he mass hi hu]
  rw [sum_comm] at c
  have good : ∃ j ∈ Z, (∑ i, folded (h j i)) ≤ 40*p*C.order := by
    by_contra! bad
    have l := sum_lt_sum_of_nonempty (sc_pos (lt_of_lt_of_le (by linarith only [a.pos]) big)) bad
    rw [sum_const,nsmul_eq_mul] at l
    have lc : sizeR Z*(40*p*C.order) < ∑ j ∈ Z, ∑ i, folded (h i j) := by
      refine l.trans_eq (sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_)
      rw [a.symm j i]
    linarith only [lc,c,mul_le_mul_of_nonneg_right big
      (show 0 ≤ 40*p*C.order by have := a.pos; positivity),
      mul_le_mul_of_nonneg_right (show e+8*p+e ≤ 10*p by linarith only [k,hp]) (sq_nonneg C.order)]
  obtain ⟨j,hj,r⟩ := good
  refine le_trans (typical_sum C _ (c := 48*p) (by positivity) a.few ?_ (bound univ)) ?_
  · intro i hi
    linarith only [compare univ i j,r,row_diameter a hp h1 he mass hi (mem_inter.mp hj).2]
  exact mul_le_mul_of_nonneg_right (by linarith only [k,hp]) (sq_nonneg _)

/- Transferring marginal control to the two nested partner sets. -/
@[expose] public def spill (C : Complex V) (K : V → V → ℝ) (h : V → V → ℝ) (q e : ℝ) (u v : V) :=
  if tightPair C h q e u v then (0:ℝ) else K u v

private lemma capacity {K : V → V → ℝ} {m : ℝ}
    (mp : 0 < m) (nn : ∀ u v, 0 ≤ K u v) (sym : ∀ u v, K u v = K v u)
    (err : 2*(∑ u, |rowSum K u-m|)+(∑ u, ∑ v, spill (C := C) K h q e u v) ≤
      e*C.order*m/8)
    (H W : Finset V) (cov : ∀ u ∈ H, ∀ v, tightPair C h q e u v → v ∈ W) :
    sizeR H ≤ sizeR W+e*C.order/8 := by
  have marginal (U : Finset V) :
      |(∑ u ∈ U, rowSum K u)-sizeR U*m| ≤ ∑ u, |rowSum K u-m| := by
    unfold sizeR
    rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)
  have sn (i j : V) : 0 ≤ spill (C := C) K h q e i j := by
    unfold spill
    split
    · exact le_rfl
    exact nn _ _
  have cover (i : V) (hi : i ∈ H) :
      rowSum K i ≤ (∑ j ∈ W, K i j)+(∑ j, spill (C := C) K h q e i j) := by
    unfold rowSum
    rw [← univ_inter W,← filter_mem_eq_inter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ W
    · rw [ite_eq_left hj]
      exact le_add_of_nonneg_right (sn i j)
    rw [ite_eq_right hj,spill,ite_eq_right (mt (cov i hi j) hj),zero_add]
  have t := sum_le_sum cover
  rw [sum_add_distrib,sum_comm (s := H) (t := W)] at t
  have r : (∑ j ∈ W, ∑ i ∈ H, K i j) ≤ ∑ j ∈ W, rowSum K j := by
    refine sum_le_sum fun j _ => ?_
    exact (sum_congr rfl fun i (_ : i ∈ H) => sym i j).trans_le
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => nn j i)
  have s := sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (f := fun i => ∑ j, spill (C := C) K h q e i j) (fun i _ _ => sum_nonneg fun j _ => sn i j)
  apply le_of_mul_le_mul_right _ mp
  linarith only [t,r,s,(abs_le.mp (marginal H)).1,(abs_le.mp (marginal W)).2,err]

/-- No mixing assumption on the active pairs. Symmetry, the marginal
    error and the weight outside tight pairs suffice. -/
public theorem partner_layers {K : V → V → ℝ} {m : ℝ}
    (mp : 0 < m) (nn : ∀ u v, 0 ≤ K u v) (sym : ∀ u v, K u v = K v u)
    (err : 2*(∑ u, |rowSum K u-m|)+(∑ u, ∑ v, spill C K h q e u v) ≤ e*C.order*m/8)
    (hn : 0 < C.order) (ep : 0 < e) (tiny : e ≤ 1/10000)
    (l : 7/12 ≤ q) (r : q ≤ 2/3)
    (sh : ∀ u v, h u v = h v u) (rh : ∀ u v, 0 ≤ h u v ∧ h u v ≤ 1)
    (deg : ∀ u, 3*q/2*C.order ≤ C.degree u)
    (big : (1-e/8)*C.order ≤ sizeR B)
    (clean : ∀ i ∈ B, cleanRow C h e i)
    (compare : ∀ u ∈ B, ∀ v ∈ B, C.graph.Adj u v → h u v ≤ e →
      (q-6*e)*C.order+linkDefect C h u v ≤ rowSum h u+rowSum h v) :
    ∃ T G, RowData C h q e B T G := by
  have cap := capacity mp nn sym err
  let layer (S : Finset V) := B.filter fun i => ∃ j ∈ S, tightPair C h q e i j
  have bound (S : Finset V) :
      sizeR B - sizeR (layer S) ≤ C.order - sizeR S + e*C.order/8 := by
    have k : B.filter (fun i => ∃ j ∈ S, tightPair C h q e i j) ⊆ B := filter_subset _ _
    have c : sizeR (B \ layer S) ≤ sizeR (univ \ S)+e*C.order/8 := by
      apply cap
      intro i hi j hj
      obtain ⟨hb,ho⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨mem_univ _,fun hj' => ho (mem_filter.mpr ⟨hb,j,hj',hj⟩)⟩
    rw [sc_diff (show layer S ⊆ B from k),sc_diff (subset_univ S),sc_all C] at c
    exact c
  let T := layer B
  let G := layer T
  have tb : T ⊆ B := filter_subset _ _
  have gt : G ⊆ T := by
    intro i hi
    obtain ⟨a,j,b,c⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,j,tb b,c⟩
  have few : (1-e)*C.order ≤ sizeR G := by
    have f : sizeR B - sizeR T ≤ C.order - sizeR B + e*C.order/8 := bound B
    have g : sizeR B - sizeR G ≤ C.order - sizeR T + e*C.order/8 := bound T
    linarith only [f,g,big,mul_pos ep hn]
  refine ⟨T,G,hn,ep,tiny,l,r,sh,rh,deg,few,gt,tb,clean,
    fun _ hi => (mem_filter.mp hi).2,fun _ hi => (mem_filter.mp hi).2,compare,?_⟩
  intro H u t sub wide
  let U := rowBall h u (t+e*C.order)
  have sub' : H ⊆ U := sub.trans (bmono (le_add_of_nonneg_right (mul_pos ep hn).le))
  by_contra! no
  have c : sizeR H ≤ sizeR (U \ H)+e*C.order/8 := by
    apply cap
    intro i hi j hj
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,fun k => no i hi j k hj⟩
    exact (sep_tri _ _ i _).trans (add_le_add (mem_filter.mp (sub hi)).2 hj.1)
  rw [sc_diff sub'] at c
  change 2*sizeR H > sizeR U+e*C.order at wide
  linarith only [c,wide,mul_pos ep hn]

/- Reconstruction from two typical red neighbors. A red edge has at
    most n/3 common red neighbors, so its two degrees sum to at most
    4n/3. The variance bound uses no regularity assumption. -/
variable {R : V → Finset V} {d : ℝ}

private lemma red_sum_flip (sym : ∀ i j, j ∈ R i ↔ i ∈ R j) (f : V → ℝ) :
    (∑ i, ∑ j ∈ R i, f j) = ∑ i, sizeR (R i)*f i := by
  have a (i : V) : (∑ j ∈ R i, f j) = ∑ j, if i ∈ R j then f j else 0 := by
    rw [← univ_inter (R i),← filter_mem_eq_inter,sum_filter]
    exact sum_congr rfl fun j _ => by simp only [sym i j]
  simp_rw [a]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rfl

private lemma book_variance (C : Complex V) (sym : ∀ i j, j ∈ R i ↔ i ∈ R j)
    (book : ∀ i j, j ∈ R i → sizeR (R i ∩ R j) ≤ C.order/3) :
    (∑ i, (sizeR (R i)-2*C.order/3)^2) ≤
      (2*C.order/3)*(2*C.order^2/3-∑ i, sizeR (R i)) := by
  have t (i : V) :
      (∑ j ∈ R i, sizeR (R j)) ≤ sizeR (R i)*(4*C.order/3-sizeR (R i)) := by
    have b (j : V) (hj : j ∈ R i) : sizeR (R j) ≤ 4*C.order/3-sizeR (R i) := by
      linarith only [sc_join (R i) (R j),sc_max C (R i ∪ R j),book i j hj]
    have z := sum_le_sum b
    rw [sum_const,nsmul_eq_mul] at z
    exact z
  have b := sum_le_sum (s := univ) fun i _ => t i
  rw [red_sum_flip sym (fun j => sizeR (R j))] at b
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at b
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul,card_univ]
  simp only [sq] at *
  unfold Complex.order at *
  linarith only [b]

private lemma book_l1 (C : Complex V) (hn : 0 < C.order) (hd : 0 < d)
    (sym : ∀ i j, j ∈ R i ↔ i ∈ R j)
    (book : ∀ i j, j ∈ R i → sizeR (R i ∩ R j) ≤ C.order/3)
    (many : (2/3-d^2)*C.order^2 ≤ ∑ i, sizeR (R i)) :
    (∑ i, |sizeR (R i)-2*C.order/3|) ≤ d*C.order^2 := by
  have a (i : V) : 2*d*C.order*|sizeR (R i)-2*C.order/3| ≤
      (sizeR (R i)-2*C.order/3)^2 + (d*C.order)^2 := by
    nlinarith only [sq_nonneg (|sizeR (R i)-2*C.order/3|-d*C.order),
      sq_abs (sizeR (R i)-2*C.order/3)]
  have b := sum_le_sum (s := univ) fun i _ => a i
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at b
  have z := book_variance C sym book
  apply le_of_mul_le_mul_left _ (mul_pos hd hn)
  have k := mul_le_mul_of_nonneg_left many hn.le
  have g : 0 ≤ d^2*C.order^3 := by positivity
  unfold Complex.order at *
  linarith only [b,z,k,g]

omit [DecidableEq V] in
private lemma anchors (C : Complex V) (hn : 0 < C.order) (hd : 0 < d) (dt : d ≤ 1/1000)
    (l1 : (∑ i, |sizeR (R i)-2*C.order/3|) ≤ d*C.order^2) :
    ∃ a b, b ∈ R a ∧ (2/3-4*d)*C.order ≤ sizeR (R a) ∧
      (2/3-4*d)*C.order ≤ sizeR (R b) := by
  have pick (S : Finset V) (hs : C.order/2 ≤ sizeR S) :
      ∃ a ∈ S, (2/3-4*d)*C.order ≤ sizeR (R a) := by
    by_contra! h
    have pt (i : V) (hi : i ∈ S) :
        4*d*C.order ≤ |sizeR (R i)-2*C.order/3| := by
      linarith only [h i hi,neg_le_abs (sizeR (R i)-2*C.order/3)]
    have k := (sum_le_sum pt).trans ((sum_le_sum_of_subset_of_nonneg
      (subset_univ S) (fun _ _ _ => abs_nonneg _)).trans l1)
    rw [sum_const,nsmul_eq_mul] at k
    unfold sizeR at hs
    linarith only [k,mul_le_mul_of_nonneg_right hs (show 0 ≤ 4*d*C.order by positivity),
      mul_pos hd (pow_pos hn 2)]
  obtain ⟨a,_,ha⟩ := pick univ (by rw [sc_all C]; linarith only [hn])
  obtain ⟨b,hb,t⟩ := pick (R a) (by
    linarith only [ha,mul_le_mul_of_nonneg_right dt hn.le,hn])
  exact ⟨a,b,hb,ha,t⟩

private def cutMiss (R : V → Finset V) (a i j : V) : ℝ :=
  if i ∈ R a ∧ j ∉ R a ∧ j ∉ R i then 1 else 0

private lemma cut_sum (C : Complex V) (hd : 0 < d)
    (book : ∀ i j, j ∈ R i → sizeR (R i ∩ R j) ≤ C.order/3)
    (l1 : (∑ i, |sizeR (R i)-2*C.order/3|) ≤ d*C.order^2)
    {a : V} (ha : (2/3-4*d)*C.order ≤ sizeR (R a)) :
    (∑ i, ∑ j, cutMiss R a i j) ≤ 5*d*C.order^2 := by
  have pt (i : V) : (∑ j, cutMiss R a i j) ≤ 4*d*C.order+|sizeR (R i)-2*C.order/3| := by
    by_cases h : i ∈ R a
    · have eq : (∑ j, cutMiss R a i j) = sizeR (univ \ (R a ∪ R i)) := by
        unfold cutMiss
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        have s : (univ.filter fun j => i ∈ R a ∧ j ∉ R a ∧ j ∉ R i) =
            univ \ (R a ∪ R i) := by ext j; simp [h,not_or]
        rw [s]
        rfl
      rw [eq,sc_diff (subset_univ _),sc_all C]
      linarith only [ha,book a i h,sc_join (R a) (R i),neg_le_abs (sizeR (R i)-2*C.order/3)]
    simp only [cutMiss,h,false_and,↓reduceIte,sum_const_zero]
    exact add_nonneg (by have := C.order_nonneg; positivity) (abs_nonneg _)
  have k := sum_le_sum (s := univ) fun i _ => pt i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at k
  unfold Complex.order at *
  linarith only [k,l1]

private def splitColor (R : V → Finset V) (a b i : V) : Fin 3 :=
  if i ∈ R a then (if i ∈ R b then 2 else 1) else 0

private lemma split_size (C : Complex V) (hd : 0 < d)
    (book : ∀ i j, j ∈ R i → sizeR (R i ∩ R j) ≤ C.order/3)
    {a b : V} (hb : b ∈ R a) (sa : (2/3-4*d)*C.order ≤ sizeR (R a))
    (sb : (2/3-4*d)*C.order ≤ sizeR (R b)) (i : Fin 3) :
    sizeR (fiber (splitColor R a b) i) ≤ (1/3+4*d)*C.order := by
  have f (v : V) (s : (2/3-4*d)*C.order ≤ sizeR (R v)) :
      sizeR (univ \ R v) ≤ (1/3+4*d)*C.order := by
    rw [sc_diff (subset_univ _),sc_all C]
    linarith only [s]
  fin_cases i
  · refine le_trans (sc_mono ?_) (f a sa)
    intro j hj
    simp [fiber,splitColor] at hj ⊢
    grind
  · refine le_trans (sc_mono ?_) (f b sb)
    intro j hj
    simp [fiber,splitColor] at hj ⊢
    grind
  refine le_trans (sc_mono ?_) ((book a b hb).trans ?_)
  · intro j hj
    simp [fiber,splitColor] at hj ⊢
    grind
  linarith only [mul_nonneg hd.le C.order_nonneg]

@[expose] public def signPrice (R : V → Finset V) (i j : V) : ℝ :=
  if j ∈ R i then -1 else 2

omit [Fintype V] in
private lemma split_point (sym : ∀ i j, j ∈ R i ↔ i ∈ R j) (a b i j : V) :
    |signPrice R i j-model (splitColor R a b) i j| ≤
    3*((if j ∈ R i then 1 else 0)+(if splitColor R a b j = splitColor R a b i then 1 else 0)-1)+
    6*(cutMiss R a i j+cutMiss R a j i+cutMiss R b i j+cutMiss R b j i) := by
  have nn (x u v : V) : 0 ≤ cutMiss R x u v := by unfold cutMiss; split <;> norm_num
  have n := add_nonneg (add_nonneg (add_nonneg (nn a i j) (nn a j i)) (nn b i j)) (nn b j i)
  unfold signPrice model
  by_cases red : j ∈ R i
  · by_cases h : splitColor R a b i = splitColor R a b j
    · rw [ite_eq_left red,ite_eq_left h,ite_eq_left h.symm]
      norm_num [red]
      linarith only [n]
    rw [ite_eq_left red,ite_eq_right h,ite_eq_right (Ne.symm h)]
    norm_num [red]
    linarith only [n]
  by_cases h : splitColor R a b i = splitColor R a b j
  · rw [ite_eq_right red,ite_eq_left h,ite_eq_left h.symm]
    norm_num [red]
    linarith only [n]
  rw [ite_eq_right red,ite_eq_right h,ite_eq_right (Ne.symm h)]
  have rev : i ∉ R j := mt (sym i j).mpr red
  unfold splitColor at h
  by_cases ia : i ∈ R a <;> by_cases ja : j ∈ R a <;>
    by_cases ib : i ∈ R b <;> by_cases jb : j ∈ R b <;>
    simp [cutMiss,ia,ja,ib,jb,red,rev] at h ⊢ <;> norm_num at *

public theorem red_partition (C : Complex V) (hn : 0 < C.order) (hd : 0 < d) (dt : d ≤ 1/1000)
    (sym : ∀ i j, j ∈ R i ↔ i ∈ R j)
    (book : ∀ i j, j ∈ R i → sizeR (R i ∩ R j) ≤ C.order/3)
    (many : (2/3-d^2)*C.order^2 ≤ ∑ i, sizeR (R i)) :
    ∃ col : V → Fin 3, (∀ k, sizeR (fiber col k) ≤ 34/100*C.order) ∧
      (∑ i, ∑ j, |signPrice R i j-model col i j|) ≤ 135*d*C.order^2 := by
  have l1 := book_l1 C hn hd sym book many
  obtain ⟨a,b,hb,sa,sb⟩ := anchors C hn hd dt l1
  let col := splitColor R a b
  have sz (k : Fin 3) : sizeR (fiber col k) ≤ (1/3+4*d)*C.order :=
    split_size C hd book hb sa sb k
  refine ⟨col,fun k => (sz k).trans (mul_le_mul_of_nonneg_right (by linarith only [dt]) hn.le),?_⟩
  have count (S : Finset V) : (∑ j, if j ∈ S then (1:ℝ) else 0) = sizeR S := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have pt (i : V) : (∑ j, |signPrice R i j-model col i j|) ≤
      3*(|sizeR (R i)-2*C.order/3|+4*d*C.order)+
      6*((∑ j, cutMiss R a i j)+(∑ j, cutMiss R a j i)+
         (∑ j, cutMiss R b i j)+(∑ j, cutMiss R b j i)) := by
    have k := sum_le_sum (s := univ) fun j _ => split_point sym a b i j
    have eq : (∑ j, if col j = col i then (1:ℝ) else 0) = sizeR (fiber col (col i)) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rfl
    simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one] at k
    rw [count,eq] at k
    refine k.trans ?_
    have h := sz (col i)
    unfold Complex.order at *
    linarith only [h,le_abs_self (sizeR (R i)-2*↑(Fintype.card V)/3)]
  have u := sum_le_sum (s := univ) fun i _ => pt i
  have flip (v : V) : (∑ i, ∑ j, cutMiss R v j i) = ∑ i, ∑ j, cutMiss R v i j := sum_comm
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at u
  rw [flip a,flip b] at u
  have ca := cut_sum C hd book l1 sa
  have cb := cut_sum C hd book l1 sb
  unfold Complex.order at *
  linarith only [u,l1,ca,cb]

variable {φ : Sym2 V → ℝ} {x y σ : ℝ}
omit [DecidableEq V] in
private lemma red_mem (C : Complex V) (φ : Sym2 V → ℝ) (i j : V) :
    j ∈ C.redNbrs φ i ↔ C.graph.Adj i j ∧ φ s(i,j) < 0 := by
  simp [Complex.redNbrs,Complex.nbrs]

omit [DecidableEq V] in
private lemma red_sym (C : Complex V) (φ : Sym2 V → ℝ) (i j : V) :
    j ∈ C.redNbrs φ i ↔ i ∈ C.redNbrs φ j := by
  rw [red_mem,red_mem,Sym2.eq_swap]
  exact and_congr (C.graph.adj_comm i j) Iff.rfl

private lemma red_book (hd : C.Dense x y) (hy : y ≤ 1/3) (hf : C.Covered φ)
    (i j : V) (hij : j ∈ C.redNbrs φ i) :
    sizeR (C.redNbrs φ i ∩ C.redNbrs φ j) ≤ C.order/3 := by
  obtain ⟨ij,ij'⟩ := (red_mem C φ i j).mp hij
  have s : C.redNbrs φ i ∩ C.redNbrs φ j ⊆ C.missing i j := by
    intro k hk
    obtain ⟨l,r⟩ := mem_inter.mp hk
    obtain ⟨ik,ik'⟩ := (red_mem C φ i k).mp l
    obtain ⟨jk,jk'⟩ := (red_mem C φ j k).mp r
    refine mem_sdiff.mpr ⟨C.mem_common.mpr ⟨ik,jk⟩,?_⟩
    intro h
    linarith only [hf i j k (C.mem_link.mp h),ij',ik',jk']
  exact (sc_mono s).trans ((hd.missing i j ij).trans
    (by linarith only [mul_le_mul_of_nonneg_right hy C.order_nonneg]))

@[expose] public def binaryLoss (C : Complex V) (φ : Sym2 V → ℝ) :=
  ∑ i, ∑ j, fitPair C φ i j (signPrice (C.redNbrs φ) i j)

/-- Tripartite reconstruction measured in exactly the objective of O6-L5. -/
public theorem reconstruct (hd : C.Dense x y) (hy : y ≤ 1/3) (hf : C.Covered φ)
    (hn : 0 < C.order) (dp : 0 < d) (dt : d ≤ 1/1000)
    (many : (2/3-d^2)*C.order^2 ≤ ∑ i, C.redDegree φ i) :
    ∃ col : V → Fin 3, (∀ k, sizeR (fiber col k) ≤ 34/100*C.order) ∧
      2*lossAt C φ col 1 ≤ binaryLoss C φ + 135*d*C.order^2 := by
  obtain ⟨col,sz,err⟩ := red_partition C hn dp dt (red_sym C φ) (red_book hd hy hf) many
  refine ⟨col,sz,?_⟩
  let R := C.redNbrs φ
  have pt (i j : V) : fitPair C φ i j (1*model col i j) ≤
      fitPair C φ i j (signPrice R i j)+|signPrice R i j-model col i j| := by
    rw [one_mul]
    unfold fitPair
    split
    · exact abs_sub_le _ _ _
    exact le_add_of_nonneg_right (abs_nonneg _)
  have b := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pt i j
  simp only [sum_add_distrib,R] at b
  unfold lossAt block binaryLoss
  linarith only [b,err]

omit [DecidableEq V] in
private lemma fit_row (C : Complex V) (φ : Sym2 V → ℝ) (f : V → ℝ) (i : V) :
    (∑ j, fitPair C φ i j (f j)) = ∑ j ∈ C.nbrs i, |φ s(i,j)-f j| := by
  simp only [Complex.nbrs,sum_filter,fitPair]

private lemma density_from_fit (hd : C.Dense x y) (φ : Sym2 V → ℝ) :
    2*(1-x)*C.order^2 ≤ 2*edgeTotal C φ + binaryLoss C φ + 3*∑ i, C.redDegree φ i := by
  let R := C.redNbrs φ
  have pt (i : V) (j : V) (_hj : j ∈ C.nbrs i) :
      (2:ℝ) ≤ φ s(i,j) + |φ s(i,j)-signPrice R i j| + 3*(if j ∈ R i then 1 else 0) := by
    unfold signPrice
    split
    · linarith only [neg_le_abs (φ s(i,j)- -1)]
    linarith only [neg_le_abs (φ s(i,j)-2)]
  have row (i : V) : 2*((1-x)*C.order) ≤ (∑ j ∈ C.nbrs i, φ s(i,j)) +
      (∑ j, fitPair C φ i j (signPrice R i j)) + 3*C.redDegree φ i := by
    have s : C.nbrs i ∩ R i = R i := inter_eq_right.mpr (filter_subset _ _)
    have b := sum_le_sum (pt i)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,
      filter_mem_eq_inter,s,sum_const,nsmul_eq_mul,mul_one] at b
    rw [fit_row]
    refine le_trans ?_ b
    change _ ≤ C.degree i * 2
    linarith only [hd.degree i]
  have b := sum_le_sum (s := univ) fun i _ => row i
  simp only [sum_const,nsmul_eq_mul,card_univ,sum_add_distrib,← mul_sum,R] at b
  unfold edgeTotal binaryLoss Complex.order
  unfold Complex.order at b
  linarith only [b]

private lemma binary_point {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |t-(if t < 0 then -1 else 2)| ≤ 3*|t-(3*a-1)|+9*folded a := by
  have l := le_abs_self (t-(3*a-1))
  have r := neg_le_abs (t-(3*a-1))
  unfold folded
  rcases le_total a (1-a) with k|k
  · rw [min_eq_left k]
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  rw [min_eq_right k]
  split <;> apply abs_le.mpr <;> constructor <;> linarith

@[expose] public def rowError (C : Complex V) (φ : Sym2 V → ℝ) (h : V → V → ℝ) :=
  ∑ i, ∑ j ∈ C.nbrs i, |φ s(i,j)-(3*h i j-1)|

private lemma binary_fit (C : Complex V) (φ : Sym2 V → ℝ)
    (rh : ∀ u v, 0 ≤ h u v ∧ h u v ≤ 1) :
    binaryLoss C φ ≤ 3*rowError C φ h + 9*(∑ i, ∑ j, folded (h i j)) := by
  unfold binaryLoss rowError
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [fit_row]
  have nn (j : V) : 0 ≤ folded (h i j) :=
    le_min (rh i j).1 (sub_nonneg.mpr (rh i j).2)
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ (C.nbrs i)) (fun j _ _ => nn j)) (by norm_num : (0:ℝ) ≤ 9)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  simp only [signPrice,red_mem,C.mem_nbrs.mp hj,true_and]
  exact binary_point (rh i j).1 (rh i j).2

private lemma tax_budget (C : Complex V) (φ : Sym2 V → ℝ)
    (off : ∀ i j, ¬ C.graph.Adj i j → h i j = 0) :
    3*(∑ i, ∑ j, rowTax (h i j)) + 6*redMass C φ + 2*edgeTotal C φ ≤
      2*C.order^2 + 4*rowError C φ h := by
  have pt (i j : V) :
      3*rowTax (h i j) + 3*max (-φ s(i,j)) 0 + φ s(i,j) ≤ 2+4*|φ s(i,j)-(3*h i j-1)| := by
    have l := le_abs_self (φ s(i,j)-(3*h i j-1))
    have r := neg_le_abs (φ s(i,j)-(3*h i j-1))
    unfold rowTax
    rcases le_total 0 (-φ s(i,j)) with k|k
    · rw [max_eq_left k]
      linarith only [l,r,min_le_left (2*h i j) (1-h i j)]
    rw [max_eq_right k]
    linarith only [l,r,min_le_right (2*h i j) (1-h i j)]
  have row (i : V) :
      3*(∑ j, rowTax (h i j)) + 3*(∑ j ∈ C.nbrs i, max (-φ s(i,j)) 0) +
      (∑ j ∈ C.nbrs i, φ s(i,j)) ≤ 2*C.order+4*(∑ j ∈ C.nbrs i, |φ s(i,j)-(3*h i j-1)|) := by
    have b := sum_le_sum (s := C.nbrs i) fun j _ => pt i j
    simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at b
    have k : (∑ j ∈ C.nbrs i, rowTax (h i j)) = ∑ j, rowTax (h i j) := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      rw [off i j (mt C.mem_nbrs.mpr hj)]
      norm_num [rowTax]
    rw [k] at b
    have s := sc_max C (C.nbrs i)
    unfold sizeR at s
    linarith only [s,b]
  have k := sum_le_sum (s := univ) fun i _ => row i
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at k
  unfold redMass edgeTotal rowError Complex.order
  unfold Complex.order at k
  linarith only [k]

/-- From the two partner layers and the normalized price estimates to
    the local rigidity bound. The neighborhood is uniform in the order. -/
public theorem slope_from_rows (hd : C.Dense x y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < σ) (hr : 4*x+3*y+σ ≤ 1) (hf : C.Covered φ)
    (xl : x < 1/8) (a : RowData C h q e B T G) (off : ∀ i j, ¬ C.graph.Adj i j → h i j = 0)
    (hp : 0 < p) (he : 20000*e ≤ p^2) (dp : 0 < d) (dt : d ≤ 1/1000)
    (pd : 1000*p ≤ d^2) (sp : σ ≤ p)
    {ε : ℝ} (ep : 0 < ε) (et : 3360000000000000*ε ≤ 1/40) (de : 1000*d ≤ ε^10)
    (err : rowError C φ h ≤ p*C.order^2)
    (neg : (1/4+2*p)*C.order^2 ≤ redMass C φ)
    (price : 0 ≤ edgeTotal C φ) (price' : edgeTotal C φ ≤ p*C.order^2) :
    (5/8)*σ*(2*redMass C φ+edgeTotal C φ) ≤ edgeTotal C φ := by
  have dd : d^2 ≤ d := by nlinarith only [dt,dp]
  have pp : 0 < p*C.order^2 := mul_pos hp (pow_pos a.pos 2)
  have ps := mul_le_mul_of_nonneg_right pd (sq_nonneg C.order)
  have ds := mul_le_mul_of_nonneg_right dd (sq_nonneg C.order)
  have mass : (∑ i, ∑ j, rowTax (h i j)) ≤ (1/6-p)*C.order^2 := by
    linarith only [tax_budget C φ off,price,err,neg,pp]
  have g := rows_binary a hp (by linarith only [pd,dd,dt]) he mass
  have b : binaryLoss C φ ≤ 453*p*C.order^2 := by
    linarith only [binary_fit C φ a.range,g,err]
  have r := density_from_fit hd φ
  have red : C.order^2/2 < ∑ i, C.redDegree φ i := by
    linarith only [r,b,price',ps,ds,pp,mul_le_mul_of_nonneg_right dt (sq_nonneg C.order),
      mul_le_mul_of_nonneg_right xl.le (sq_nonneg C.order)]
  have up := edwards_red C hd hy hf red
  have xx : x*C.order^2 ≤ 228*p*C.order^2 := by
    linarith only [r,b,price',up,pp,
      mul_le_mul_of_nonneg_right (show 4*x+3*y ≤ 1 by linarith only [hs,hr]) (sq_nonneg C.order)]
  have many : (2/3-d^2)*C.order^2 ≤ ∑ i, C.redDegree φ i := by
    linarith only [r,b,price',xx,ps,pp]
  obtain ⟨col,sz,loss⟩ := reconstruct hd (by linarith only [hr,hx,hs]) hf a.pos dp dt many
  have budget : (x+σ)*C.order^2+4*lossAt C φ col 1 ≤ ε^10*C.order^2 := by
    linarith only [xx,b,loss,ps,ds,pp,mul_le_mul_of_nonneg_right sp (sq_nonneg C.order),
      mul_le_mul_of_nonneg_right de (sq_nonneg C.order)]
  have k := near_model C hd hx hy hs hr hf a.pos col sz
    (by norm_num : (0:ℝ) < 1/40) (by norm_num) ep et budget
  norm_num at k
  linarith only [k]

variable {w : Sym2 V → ℝ}

/- Change of units for the clipped matrix. -/
private def reduced (C : Complex V) (φ w : Sym2 V → ℝ) (i j : V) :=
  clipped C φ w i j / (6*cubeMass C w)

omit [DecidableEq V] in
private lemma rescale (C : Complex V) (φ : Sym2 V → ℝ) (hy : 0 < cubeMass C w)
    (i j : V) : 6*cubeMass C w*reduced C φ w i j = clipped C φ w i j := by
  unfold reduced
  exact mul_div_cancel₀ _ (by positivity)

omit [DecidableEq V] in
private lemma rescale_min (C : Complex V) (φ : Sym2 V → ℝ) (hy : 0 < cubeMass C w)
    (i j : V) : 6*cubeMass C w*folded (reduced C φ w i j) =
      min (clipped C φ w i j) (6*cubeMass C w-clipped C φ w i j) := by
  unfold folded
  rw [mul_min_of_nonneg _ _ (by positivity),mul_sub,mul_one,rescale C φ hy]

omit [DecidableEq V] in
private lemma rescale_row (C : Complex V) (φ : Sym2 V → ℝ) (hy : 0 < cubeMass C w)
    (i : V) : 6*cubeMass C w*rowSum (reduced C φ w) i = rowTotal C φ w i := by
  unfold rowSum rowTotal
  rw [mul_sum]
  exact sum_congr rfl fun j _ => rescale C φ hy i j

omit [DecidableEq V] in
private lemma rescale_sep (C : Complex V) (φ : Sym2 V → ℝ) (hy : 0 < cubeMass C w)
    (i j : V) : 6*cubeMass C w*sepRows (reduced C φ w) i j = rowDist C φ w i j := by
  unfold sepRows rowDist
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have z : 0 ≤ 6*cubeMass C w := by positivity
  nth_rw 1 [← abs_of_nonneg z]
  rw [← abs_mul,mul_sub,rescale_min C φ hy,rescale_min C φ hy]

private lemma rescale_link (C : Complex V) (φ : Sym2 V → ℝ) (hy : 0 < cubeMass C w)
    (i j : V) : 6*cubeMass C w*linkDefect C (reduced C φ w) i j = faceError C φ w i j := by
  unfold linkDefect faceError
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have z : 0 ≤ 6*cubeMass C w := by positivity
  nth_rw 1 [← abs_of_nonneg z]
  rw [← abs_mul,mul_sub,mul_add,rescale C φ hy,rescale C φ hy]
  simp [incident,Complex.mem_link,mul_ite]

omit [DecidableEq V] in
private lemma rescale_leak (C : Complex V) (φ : Sym2 V → ℝ) (hy : 0 < cubeMass C w)
    (i j : V) : 6*cubeMass C w*rowLeak (reduced C φ w) i j = rowExcess C φ w i j := by
  unfold rowLeak rowExcess
  change _ * max 0 (_-12*C.order*_) = _
  rw [mul_max_of_nonneg _ _ (by positivity),mul_zero,mul_sub,rescale_sep C φ hy,
      mul_left_comm (6*cubeMass C w),rescale_min C φ hy]

variable {τ θ : ℝ}

private lemma cost_props (hd : C.Dense x y)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i j, C.graph.Adj i j → 0 ≤ starSlack C φ w s(i,j))
    (hy : 0 < cubeMass C w) {i j : V} (hij : C.graph.Adj i j) :
    6*cubeMass C w*linkDefect C (reduced C φ w) i j ≤ pairCost C φ w x y i j ∧
    0 ≤ pairCost C φ w x y i j := by
  have nn : 0 ≤ missingBoth C i j := sub_nonneg.mpr (sc_max C _)
  have b := (pair_control C hd hw hs hij).1
  rw [rescale_link C φ hy]
  have d : 0 ≤ faceError C φ w i j := sum_nonneg fun _ _ => abs_nonneg _
  constructor <;> linarith only [d,b,mul_nonneg hy.le nn]

private lemma tight_of_cost (hd : C.Dense x y)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i j, C.graph.Adj i j → 0 ≤ starSlack C φ w s(i,j))
    (hy : 0 < cubeMass C w) (ep : 0 < e) (et : e ≤ 1/10000)
    (k : 1-2*x-y ≤ q+e/2)
    {i j : V} (hij : C.graph.Adj i j)
    (small : pairCost C φ w x y i j ≤ 6*cubeMass C w*(e^2*C.order)) :
    tightPair C (reduced C φ w) q e i j := by
  have b := (cost_props hd hw hs hy hij).1
  obtain ⟨_,f,g⟩ := pair_control C hd hw hs hij
  have t : 6*cubeMass C w*(e^2*C.order) ≤ 6*cubeMass C w*(e/2*C.order) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith only [ep,et])
      C.order_nonneg) (by positivity)
  have r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k C.order_nonneg)
    (show 0 ≤ 6*cubeMass C w by positivity)
  have s : 0 < 6*cubeMass C w := by positivity
  refine ⟨?_,le_of_mul_le_mul_left (b.trans small) s,?_,?_⟩
  · apply le_of_mul_le_mul_left _ s
    rw [rescale_sep C φ hy]
    linarith only [f,small,t,mul_nonneg s.le (mul_nonneg ep.le C.order_nonneg)]
  · apply le_of_mul_le_mul_left _ s
    unfold pairCost at small
    have d : 0 ≤ faceError C φ w i j := sum_nonneg fun _ _ => abs_nonneg _
    linarith only [small,d,r,t]
  apply le_of_mul_le_mul_left _ s
  rw [mul_add,rescale_row C φ hy,rescale_row C φ hy]
  linarith only [(abs_le.mp g).2,r,small,t]

private def traffic (C : Complex V) (w : Sym2 V → ℝ) (i j : V) :=
  if C.graph.Adj i j then C.order*sampleMass C w s(i,j)/2 else 0

private lemma traffic_err (C : Complex V) (w : Sym2 V → ℝ) :
    (∑ i, |rowSum (traffic C w) i-cubeMass C w|) ≤
      2*C.order*variation C w+levelError C w := by
  have pt (i : V) : |rowSum (traffic C w) i-cubeMass C w| ≤
      C.order*|fairMass C w i-starLoad C w i^3|+|C.order*level C w i-cubeMass C w| := by
    have h : rowSum (traffic C w) i = C.order*fairMass C w i := by
      unfold rowSum traffic fairMass starLoad
      rw [← sum_filter,← sum_div,← mul_sum,mul_div_assoc]
      rfl
    rw [h]
    refine (abs_sub_le _ (C.order*level C w i) _).trans (add_le_add ?_ le_rfl)
    rw [← mul_sub,abs_mul,abs_of_nonneg C.order_nonneg]
    exact le_rfl
  have s := sum_le_sum (s := univ) fun i _ => pt i
  rw [sum_add_distrib,← mul_sum] at s
  unfold variation levelError
  linarith only [s]

private lemma traffic_spill (hd : C.Dense x y)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i j, C.graph.Adj i j → 0 ≤ starSlack C φ w s(i,j))
    (hy : 0 < cubeMass C w) (ep : 0 < e) (et : e ≤ 1/10000)
    (k : 1-2*x-y ≤ q+e/2) :
    (6*cubeMass C w*(e^2*C.order))*
      (∑ i, ∑ j, spill C (traffic C w) (reduced C φ w) q e i j) ≤
      C.order*activeLoss C φ w x y := by
  let A := 6*cubeMass C w*(e^2*C.order)
  have pt (i j : V) : A*spill C (traffic C w) (reduced C φ w) q e i j ≤
      if C.graph.Adj i j then C.order*(sampleMass C w s(i,j)*pairCost C φ w x y i j)/2 else 0 := by
    unfold spill traffic
    by_cases hij : C.graph.Adj i j
    · rw [ite_eq_left hij,ite_eq_left hij]
      have sn : 0 ≤ sampleMass C w s(i,j) := by
        simp only [sampleMass,Sym2.lift_mk]
        exact mul_nonneg (hw _) (by positivity)
      have nn := mul_nonneg C.order_nonneg sn
      split
      · rw [mul_zero]
        exact div_nonneg (mul_nonneg C.order_nonneg (mul_nonneg sn (cost_props hd hw hs hy hij).2))
          (by norm_num)
      next bad =>
        have big : A ≤ pairCost C φ w x y i j :=
          (lt_of_not_ge (mt (tight_of_cost hd hw hs hy ep et k hij) bad)).le
        linarith only [mul_le_mul_of_nonneg_left big nn]
    simp [hij]
  have s := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pt i j
  simp only [← mul_sum,← sum_filter,← sum_div] at s
  unfold activeLoss Complex.nbrs
  rw [← mul_div_assoc]
  exact s

private lemma clean_bulk (hn : 0 < C.order) (hy : 0 < cubeMass C w)
    (ep : 0 < e) (et : e ≤ 1/10000)
    (lev : levelError C w ≤ e^3/100*C.order*cubeMass C w)
    (leak : (∑ i, ∑ j, rowExcess C φ w i j) ≤ e^3/100*C.order^3*cubeMass C w) :
    ∃ B : Finset V, (1-e/8)*C.order ≤ sizeR B ∧
      (∀ i ∈ B, cleanRow C (reduced C φ w) e i) ∧
      (∀ i ∈ B, shortfall C w i ≤ e*cubeMass C w) := by
  let U := univ.filter fun i => cleanRow C (reduced C φ w) e i ∧ shortfall C w i ≤ e*cubeMass C w
  refine ⟨U,?_,fun _ hi => (mem_filter.mp hi).2.1,fun _ hi => (mem_filter.mp hi).2.2⟩
  let b := e^2*C.order^2*cubeMass C w
  have pt (i : V) : b ≤ (if i ∈ U then b else 0) +
      C.order^2*|C.order*level C w i-cubeMass C w|+∑ j, rowExcess C φ w i j := by
    have l := mul_nonneg (sq_nonneg C.order) (abs_nonneg (C.order*level C w i-cubeMass C w))
    have r : 0 ≤ ∑ j, rowExcess C φ w i j := sum_nonneg fun _ _ => le_max_left _ _
    by_cases hi : i ∈ U
    · rw [ite_eq_left hi]
      linarith only [l,r]
    rw [ite_eq_right hi]
    by_cases a : cleanRow C (reduced C φ w) e i
    · have t : e*cubeMass C w < shortfall C w i := lt_of_not_ge fun m =>
        hi (mem_filter.mpr ⟨mem_univ _,a,m⟩)
      have z : shortfall C w i ≤ |C.order*level C w i-cubeMass C w| :=
        max_le (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _)
      unfold b
      linarith only [r,mul_le_mul_of_nonneg_left (t.le.trans z) (sq_nonneg C.order),
        mul_le_mul_of_nonneg_right (show e^2 ≤ e by nlinarith only [ep,et])
          (mul_nonneg (sq_nonneg C.order) hy.le)]
    unfold cleanRow at a
    have z := mul_le_mul_of_nonneg_left (lt_of_not_ge a).le (show 0 ≤ 6*cubeMass C w by positivity)
    rw [mul_sum] at z
    simp_rw [rescale_leak C φ hy] at z
    unfold b
    linarith only [l,r,z]
  have s := sum_le_sum (s := univ) fun i _ => pt i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,← mul_sum] at s
  change C.order*b ≤ sizeR U*b+C.order^2*levelError C w+_ at s
  apply le_of_mul_le_mul_right _ (show 0 < b by unfold b; positivity)
  unfold b at *
  linarith only [s,leak,mul_le_mul_of_nonneg_left lev (sq_nonneg C.order),
    show 0 < e^3*C.order^3*cubeMass C w by positivity]

private lemma assemble_rows (hd : C.Dense x y) (hx : 0 ≤ x) (xl : x < 1/8)
    (hn : 0 < C.order) (hf : C.Covered φ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i j, C.graph.Adj i j → 0 ≤ starSlack C φ w s(i,j))
    (hy : 0 < cubeMass C w) (ep : 0 < e) (et : e ≤ 1/10000)
    (lo : q = 2*(1-x)/3) (lk : q ≤ 1-2*x-y) (k : 1-2*x-y ≤ q+e/2)
    (var : variation C w ≤ e^3/100*cubeMass C w)
    (lev : levelError C w ≤ e^3/100*C.order*cubeMass C w)
    (act : activeLoss C φ w x y ≤ e^3/100*C.order*(cubeMass C w)^2)
    (leak : (∑ i, ∑ j, rowExcess C φ w i j) ≤ e^3/100*C.order^3*cubeMass C w) :
    ∃ B T G, RowData C (reduced C φ w) q e B T G := by
  have es : e^3 ≤ e := pow_le_of_le_one ep.le (by linarith only [et]) (by decide)
  obtain ⟨U,big,clean,short⟩ := clean_bulk hn hy ep et lev leak
  have sn (i j : V) : 0 ≤ traffic C w i j := by
    unfold traffic
    split
    · simp only [sampleMass,Sym2.lift_mk]
      exact div_nonneg (mul_nonneg hn.le (mul_nonneg (hw _) (by positivity))) (by norm_num)
    exact le_rfl
  have sym (i j : V) : traffic C w i j = traffic C w j i := by
    simp only [traffic,C.graph.adj_comm i j,show s(i,j) = s(j,i) from Sym2.eq_swap]
  have b := traffic_spill hd hw hs hy ep et k
  have sp : (∑ i, ∑ j, spill C (traffic C w) (reduced C φ w) q e i j) ≤
      e*C.order*cubeMass C w/100 := by
    apply le_of_mul_le_mul_left _ (show 0 < 6*cubeMass C w*(e^2*C.order) by positivity)
    linarith only [b,mul_le_mul_of_nonneg_left act hn.le,
      show 0 < e^3*C.order^2*(cubeMass C w)^2 by positivity]
  refine ⟨U,partner_layers (C := C) (h := reduced C φ w) (q := q) hy sn sym ?_ hn ep et (by linarith only [lo,xl])
    (by linarith only [lo,hx]) ?_ ?_ ?_ big clean ?_⟩
  · linarith only [sp,traffic_err C w,lev,mul_le_mul_of_nonneg_left var hn.le,
      mul_le_mul_of_nonneg_right es (mul_pos hn hy).le,mul_pos ep (mul_pos hn hy)]
  · intro i j
    simp only [reduced,clipped,C.graph.adj_comm i j,show s(i,j) = s(j,i) from Sym2.eq_swap]
  · intro i j
    unfold reduced clipped
    have a : 0 < 6*cubeMass C w := by positivity
    split
    next h => exact ⟨div_nonneg (le_min a.le (mul_nonneg hn.le (hs i j h))) a.le,
      (div_le_one a).mpr (min_le_left _ _)⟩
    simp
  · intro i
    rw [show 3*q/2 = 1-x by linarith only [lo]]
    exact hd.degree i
  intro i hi j hj hij small
  have z := ((cost_props hd hw hs hy hij).1).trans (pair_clipping C x y hf hw hs i j)
  have m := mul_le_mul_of_nonneg_left small (show 0 ≤ 6*cubeMass C w by positivity)
  rw [rescale C φ hy] at m
  apply le_of_mul_le_mul_left _ (show 0 < 6*cubeMass C w by positivity)
  rw [mul_add,mul_add _ (rowSum _ _) _,rescale_row C φ hy,rescale_row C φ hy]
  linarith only [z,lev,mul_le_mul_of_nonneg_left m hn.le,
    mul_le_mul_of_nonneg_left (short i hi) hn.le,mul_le_mul_of_nonneg_left (short j hj) hn.le,
    mul_le_mul_of_nonneg_right lk (mul_pos hn hy).le,
    mul_le_mul_of_nonneg_right es (mul_pos hn hy).le,mul_pos ep (mul_pos hn hy)]

omit [DecidableEq V] in
private lemma scale_price (C : Complex V) (φ : Sym2 V → ℝ) {k : ℝ} (kp : 0 < k) :
    edgeTotal C (fun t => k*φ t) = k*edgeTotal C φ ∧
    redMass C (fun t => k*φ t) = k*redMass C φ := by
  unfold redMass edgeTotal
  constructor
  · simp only [← mul_sum,mul_div_assoc]
  have z (x : ℝ) : max (-(k*x)) 0 = k*max (-x) 0 := by
    rw [mul_max_of_nonneg _ _ kp.le,mul_neg,mul_zero]
  simp only [z,← mul_sum,mul_div_assoc]

omit [DecidableEq V] in
private lemma scale_loss (C : Complex V) (φ : Sym2 V → ℝ) (hy : 0 < cubeMass C w) :
    2*cubeMass C w*rowError C (fun t => C.order/(2*cubeMass C w)*φ t) (reduced C φ w) =
    ∑ i, ∑ j ∈ C.nbrs i, |C.order*φ s(i,j)-(clipped C φ w i j-2*cubeMass C w)| := by
  unfold rowError
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  nth_rw 1 [← abs_of_pos (show 0 < 2*cubeMass C w by positivity)]
  rw [← abs_mul]
  congr 1
  have k : 2*cubeMass C w*(C.order/(2*cubeMass C w)) = C.order := mul_div_cancel₀ _ (by positivity)
  rw [mul_sub,← mul_assoc (2*cubeMass C w) (C.order/(2*cubeMass C w)),k]
  linarith only [rescale C φ hy i j]

private lemma price_bounds (hd : C.Dense x y) (hx : 0 ≤ x)
    (hs : 0 < σ) (hr : 4*x+3*y+σ ≤ 1) (hf : C.Covered φ)
    (hw : ∀ i, 0 ≤ w i)
    (hk : ∀ i j, C.graph.Adj i j →
      0 ≤ starSlack C φ w s(i,j) ∧ w s(i,j)*starSlack C φ w s(i,j) = 0)
    (hy : 0 < cubeMass C w) (hv : variation C w ≤ θ*cubeMass C w)
    (ht : θ ≤ 1/3) (hst : σ ≤ τ) (hm : 0 < redMass C φ)
    (fail : (2+13*τ)*edgeTotal C φ ≤ σ*(2*redMass C φ+edgeTotal C φ)) :
    0 < C.order ∧ 0 ≤ edgeTotal C φ ∧ edgeTotal C φ ≤ σ*C.order*cubeMass C w ∧
    (1/2+3*τ)*C.order*cubeMass C w ≤ redMass C φ := by
  have up := price_mass_bound C hd hf hw hk
  change 2*redMass C φ ≤ _ at up
  have y1 : y ≤ 1/3 := by linarith only [hr,hx,hs]
  have b : redMass C φ ≤ C.order*cubeMass C w := by
    linarith only [up,mul_le_mul_of_nonneg_left hv C.order_nonneg,
      mul_le_mul_of_nonneg_right ht (mul_nonneg C.order_nonneg hy.le),
      mul_le_mul_of_nonneg_right y1 (mul_nonneg C.order_nonneg hy.le)]
  have hn := pos_of_mul_pos_left (hm.trans_le b) hy.le
  have r : 0 ≤ remainder C w := by
    unfold remainder edgeTotal
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_) (by norm_num)
    exact mul_nonneg (hw _) (by simp only [edgeDefect,Sym2.lift_mk]; positivity)
  have g : 0 ≤ degreeLoss C w x := by
    unfold degreeLoss starLoad
    exact sum_nonneg fun i _ => mul_nonneg
      (pow_nonneg (sum_nonneg fun _ _ => hw _) _) (sub_nonneg.mpr (hd.degree i))
  have lb : σ*C.order*cubeMass C w ≤ 2*edgeTotal C φ := by
    linarith only [degree_budget C hd hs.le hr hf hw hk,g,mul_nonneg hn.le r]
  have s : 0 ≤ edgeTotal C φ := by linarith only [lb,mul_pos hs (mul_pos hn hy)]
  have hτ := hs.trans_le hst
  have t : (2+12*τ)*edgeTotal C φ ≤ 2*σ*redMass C φ := by
    linarith only [fail,mul_le_mul_of_nonneg_right hst s]
  refine ⟨hn,s,?_,?_⟩
  · linarith only [t,mul_le_mul_of_nonneg_left b hs.le,
      mul_nonneg hτ.le s]
  apply le_of_mul_le_mul_left _ hs
  linarith only [t,mul_le_mul_of_nonneg_left lb (show 0 ≤ 2+12*τ by positivity)]

private lemma transfer_loss {z t : ℝ} (ht : 0 < τ) (hk : 10000000*θ ≤ e^3*τ)
    (he : 0 < e) (hz : 0 ≤ z) {k : ℝ} (kp : 0 ≤ k) (ku : k ≤ 61988)
    (bound : τ*t ≤ k*θ*z) : t ≤ e^3/100*z := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [bound,mul_le_mul_of_nonneg_right hk (mul_nonneg kp hz),
    mul_le_mul_of_nonneg_right ku (mul_nonneg (mul_nonneg (pow_nonneg he.le 3) ht.le) hz),
    mul_nonneg (mul_nonneg (pow_nonneg he.le 3) ht.le) hz]

private lemma extract_rows (hd : C.Dense x y) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < σ) (hr : 4*x+3*y+σ = 1)
    (hf : C.Covered φ) (hm : 0 < redMass C φ)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hp : 0 < p) (pt : 2*p ≤ τ)
    (ep : 0 < e) (et : e ≤ 1/10000) (he : 20000*e ≤ p^2)
    (th : 0 < θ) (te : 10000000*θ ≤ e^3*τ) (tt : 64*θ ≤ τ^2)
    (se : σ ≤ e) (small : 945*σ ≤ θ^10*τ)
    (dp : 0 < d) (dt : d ≤ 1/1000) (pd : 1000*p ≤ d^2)
    {ε : ℝ} (εp : 0 < ε) (εt : 3360000000000000*ε ≤ 1/40) (de : 1000*d ≤ ε^10)
    (fail : (2+13*τ)*edgeTotal C φ ≤ σ*(2*redMass C φ+edgeTotal C φ)) : False := by
  have h8 : 8*θ ≤ τ := by nlinarith only [ht,ht1,tt]
  obtain ⟨_,xl,_⟩ := near_slope_density C hd hx hy hs hr.le hf hm th ht1 ht tt small fail
  obtain ⟨w,hw,_,_,hk,Y,hv,hj,ha,_,herr⟩ :=
    near_slope_clipping C hd hx hy hs hr.le hf hm th h8 ht1 small fail
  have e3 : e^3 ≤ e := pow_le_of_le_one ep.le (by linarith only [et]) (by decide)
  have le : e ≤ p := by nlinarith only [he,hp,pt,ht1]
  obtain ⟨hn,pr,up,low⟩ := price_bounds hd hx hs hr.le hf hw hk Y hv (by linarith)
    (by linarith only [se,le,pt,hp]) hm fail
  have hsl := fun i j h => (hk i j h).1
  have row := uniform_row_excess C hd hf hw hsl th.le ht.le ht1 Y hv hj ha
  have lev := transfer_loss ht te ep (show 0 ≤ C.order*cubeMass C w by positivity)
    (by norm_num : (0:ℝ) ≤ 64) (by norm_num) (by linarith only [hj] : τ*levelError C w ≤ _)
  have act := transfer_loss ht te ep (show 0 ≤ C.order*(cubeMass C w)^2 by positivity)
    (by norm_num : (0:ℝ) ≤ 794) (by norm_num) (by linarith only [ha] : τ*activeLoss C φ w x y ≤ _)
  have leak := transfer_loss ht te ep (show 0 ≤ C.order^3*cubeMass C w by positivity)
    (by norm_num : (0:ℝ) ≤ 61988) (by norm_num)
    (by linarith only [row] : τ*(∑ i, ∑ j, rowExcess C φ w i j) ≤ _)
  have var : variation C w ≤ e^3/100*cubeMass C w := by
    refine hv.trans (mul_le_mul_of_nonneg_right ?_ Y.le)
    linarith only [te,mul_le_mul_of_nonneg_left ht1 (pow_nonneg ep.le 3),pow_pos ep 3]
  obtain ⟨B,T,G,a⟩ := assemble_rows hd hx (by linarith only [ht,xl]) hn hf hw hsl Y ep et
    rfl (by linarith only [hr,hs]) (by linarith only [hr,se,ep]) var
    (by linarith only [lev]) (by linarith only [act]) (by linarith only [leak])
  let k := C.order/(2*cubeMass C w)
  have kp : 0 < k := by unfold k; positivity
  have ke : k*(2*cubeMass C w)=C.order := div_mul_cancel₀ _ (by positivity)
  have cov : C.Covered (fun t => k*φ t) := by
    intro i j l h
    simpa only [mul_add] using mul_nonneg kp.le (hf i j l h)
  obtain ⟨tot,red⟩ := scale_price C φ kp
  have neg : (1/4+2*p)*C.order^2 ≤ redMass C (fun t => k*φ t) := by
    rw [red]
    have b := congrArg (fun u => u*((1/2+3*τ)*C.order)) ke
    linarith only [b,mul_le_mul_of_nonneg_left low kp.le,
      mul_le_mul_of_nonneg_right pt (sq_nonneg C.order),mul_nonneg hp.le (sq_nonneg C.order)]
  have bound : edgeTotal C (fun t => k*φ t) ≤ p*C.order^2 := by
    rw [tot]
    have b := congrArg (fun u => u*(σ*C.order)) ke
    linarith only [b,mul_le_mul_of_nonneg_left up kp.le,
      mul_le_mul_of_nonneg_right (se.trans le) (sq_nonneg C.order),mul_nonneg hp.le (sq_nonneg C.order)]
  have cost : rowError C (fun t => k*φ t) (reduced C φ w) ≤ p*C.order^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*cubeMass C w by positivity)
    unfold k
    rw [scale_loss C φ Y]
    apply le_of_mul_le_mul_left _ ht
    have ec : 525*θ ≤ 2*p*τ := by
      linarith only [te,th,mul_le_mul_of_nonneg_right (e3.trans le) ht.le]
    linarith only [herr,mul_le_mul_of_nonneg_right ec (show 0 ≤ C.order^2*cubeMass C w by positivity)]
  have off (i j : V) (h : ¬ C.graph.Adj i j) : reduced C φ w i j = 0 := by
    simp [reduced,clipped,h]
  have s := slope_from_rows hd hx hy hs hr.le cov (by linarith only [xl,ht]) a off hp he
    dp dt pd (se.trans le) εp εt de cost neg (by rw [tot]; exact mul_nonneg kp.le pr) bound
  rw [tot,red] at s
  have s' : (5/8)*σ*(2*redMass C φ+edgeTotal C φ) ≤ edgeTotal C φ := by
    apply le_of_mul_le_mul_left _ kp
    linarith only [s]
  linarith only [s',fail,mul_nonneg ht.le pr,mul_pos hs hm,mul_nonneg hs.le pr]

public theorem robust_rows (C : Complex V) {d₁ d₂ σ τ : ℝ} (hd : C.Dense d₁ d₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hp' : 0 < p) (pt : 2*p ≤ τ)
    (ep : 0 < e) (et : e ≤ 1/10000) (he : 20000*e ≤ p^2)
    (th : 0 < θ) (te : 10000000*θ ≤ e^3*τ) (tt : 64*θ ≤ τ^2)
    (se : σ ≤ e) (small : 945*σ ≤ θ^10*τ)
    (dp : 0 < d) (dt : d ≤ 1/1000) (pd : 1000*p ≤ d^2)
    {ε : ℝ} (εp : 0 < ε) (εt : 3360000000000000*ε ≤ 1/40) (de : 1000*d ≤ ε^10)
    (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ σ/(2+13*τ)) :
    ∃ w : Finset V → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ C.faces → w T = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ T ∈ C.faces with u ∈ T ∧ v ∈ T, w T = b s(u,v) := by
  rcases hs.eq_or_lt with hz|hpos
  · subst σ
    apply robust_quartic C hd le_rfl hr (show (0:ℝ) < 1 by norm_num)
      (by positivity) (by linarith) b
    simpa only [zero_div] using hb
  let K := 2+13*τ-σ
  have hK : 0 < K := by unfold K; linarith only [ht,hr,hd₁,hd₂]
  apply C.weights_of_negative_dual (2*σ/K) (by positivity) _ b
  · intro u v huv
    rw [show 2*σ/K/(2+2*σ/K) = σ/(2+13*τ) by
      have he : 0 < 2+2*σ/K := by positivity
      have hp : 0 < 2+13*τ := by positivity
      field_simp
      unfold K
      ring]
    exact hb u v huv
  intro φ hφ
  have h : 2*σ*redMass C φ ≤ K*edgeTotal C φ := by
    by_contra! hfail
    have hp : 0 < redMass C φ := by
      have hsum : -edgeTotal C φ ≤ redMass C φ := by
        unfold redMass edgeTotal
        rw [← neg_div,← sum_neg_distrib]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        refine sum_le_sum fun u _ => ?_
        rw [← sum_neg_distrib]
        exact sum_le_sum fun v _ => le_max_left _ _
      by_contra! h0
      linarith only [hfail,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*σ by positivity) h0,
        mul_nonneg hK.le (show 0 ≤ edgeTotal C φ by linarith)]
    unfold K at hfail
    let y' := (1-4*d₁-σ)/3
    have yl : d₂ ≤ y' := by unfold y'; linarith only [hr]
    have den : C.Dense d₁ y' := ⟨hd.degree,fun i j ij =>
      (hd.missing i j ij).trans (mul_le_mul_of_nonneg_right yl C.order_nonneg)⟩
    exact extract_rows den hd₁ (hd₂.trans yl) hpos (by unfold y'; ring) hφ hp ht ht1 hp' pt
      ep et he th te tt se small dp dt pd εp εt de (by linarith only [hfail])
  have scale (f : Sym2 V → ℝ) : edgeTotal C f = C.edgeSum f/2 := by
    simp only [edgeTotal,Complex.nbrs,sum_filter,Complex.edgeSum]
  unfold redMass at h
  rw [scale,scale] at h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hK).mpr
  linarith only [h]

/-- The cutoff depends only on the requested slope. -/
public theorem universal_half_lower {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {U : Type*} [Fintype U] [DecidableEq U]
      (H : Complex U) {d₁ d₂ σ : ℝ}, H.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      0 ≤ σ → σ ≤ ε → 4*d₁+3*d₂+σ ≤ 1 →
      ∀ b : Sym2 U → ℝ, (∀ u v, H.graph.Adj u v → |b s(u,v)-1| ≤ c*σ) →
      ∃ w : Finset U → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ H.faces → w T = 0) ∧
        ∀ u v, H.graph.Adj u v →
          ∑ T ∈ H.faces with u ∈ T ∧ v ∈ T, w T = b s(u,v) := by
  let τ := (1-2*c)/7
  have ht : 0 < τ := by unfold τ; linarith
  have ht1 : τ ≤ 1 := by unfold τ; linarith
  let ε := (1:ℝ)/10^18
  let d := ε^10/1000
  let p := min (d^2/1000) (τ/2)
  let e := p^2/20000
  let θ := min (τ^2/64) (e^3*τ/10000000)
  have εp : 0 < ε := by unfold ε; positivity
  have dp : 0 < d := by unfold d; positivity
  have pp : 0 < p := lt_min (by positivity) (by positivity)
  have ep : 0 < e := by unfold e; positivity
  have tp : 0 < θ := lt_min (by positivity) (by positivity)
  have pt : 2*p ≤ τ := by unfold p; linarith only [min_le_right (d^2/1000) (τ/2)]
  have et : e ≤ 1/10000 := by unfold e; nlinarith only [pt,ht1,pp]
  have te : 10000000*θ ≤ e^3*τ := by
    unfold θ; linarith only [min_le_right (τ^2/64) (e^3*τ/10000000)]
  have tt : 64*θ ≤ τ^2 := by
    unfold θ; linarith only [min_le_left (τ^2/64) (e^3*τ/10000000)]
  have pd : 1000*p ≤ d^2 := by unfold p; linarith only [min_le_left (d^2/1000) (τ/2)]
  refine ⟨min e (θ^10*τ/945),lt_min ep (by positivity),?_⟩
  intro U _ _ H d₁ d₂ σ hd hd₁ hd₂ hs hu hr b hb
  have small : 945*σ ≤ θ^10*τ := by linarith only [hu.trans (min_le_right _ _)]
  apply robust_rows H hd hd₁ hd₂ hs hr ht ht1 pp pt ep et (by unfold e; linarith only [])
    tp te tt (hu.trans (min_le_left _ _)) small dp (by norm_num [d,ε]) pd
    εp (by norm_num [ε]) (by unfold d; linarith only []) b
  intro u v huv
  refine (hb u v huv).trans ((le_div_iff₀ (by positivity)).mpr ?_)
  have h : c*(2+13*τ) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hc'.le ht.le,ht,
      show 7*τ = 1-2*c by unfold τ; ring]
  linarith only [mul_le_mul_of_nonneg_right h hs]

/- Upper bound. Four classes with a matching in each class realize a
    sequence of slacks with successive ratios tending to one. -/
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

namespace MatchingCut
private abbrev Vertex (m : ℕ) := Bool × Bool × Fin m × Bool
variable {m : ℕ}
private def skeleton (m : ℕ) : SimpleGraph (Vertex m) where
  Adj i j := i.1 ≠ j.1 ∨ i.2.1 ≠ j.2.1 ∨ (i.2.2.1 = j.2.2.1 ∧ i.2.2.2 ≠ j.2.2.2)
  symm := ⟨by
    rintro i j (h|h|⟨h,l⟩)
    · exact .inl h.symm
    · exact .inr (.inl h.symm)
    exact .inr (.inr ⟨h.symm,l.symm⟩)⟩
  loopless := ⟨by intro i; simp⟩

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
    (∑ j ∈ (host m).nbrs i, tag a b s(i,j)) = (2*m+1:ℝ)*a+4*m*b := by
  rcases i with ⟨x,y,z,t⟩
  unfold Complex.nbrs
  rw [sum_filter]
  simp only [Vertex,tag,Sym2.lift_mk,Fintype.sum_prod_type,host,skeleton]
  cases x <;> cases y <;> cases t <;>
    simp [sum_add_distrib] <;> ring

private lemma dense (hm : 0 < m) :
    (host m).Dense ((2*m-1:ℝ)/(8*m)) 0 := by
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
    r*(4*m+1) ≤ 1 := by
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
  linarith only [nonneg_of_mul_nonneg_right b n]

end MatchingCut

/-- Uniform feasibility over finite hosts. The supremum below is taken
    over nonnegative radii, with slack at least σ. -/
@[expose] public def BoxRadius (σ r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ {U : Type} [Fintype U] [DecidableEq U]
    (H : Complex U) {x y : ℝ}, H.Dense x y → 0 ≤ x → 0 ≤ y →
    4*x+3*y+σ ≤ 1 →
    ∀ b : Sym2 U → ℝ, (∀ u v, H.graph.Adj u v → |b s(u,v)-1| ≤ r) →
    ∃ w : Finset U → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ H.faces → w T = 0) ∧
      ∀ u v, H.graph.Adj u v →
        ∑ T ∈ H.faces with u ∈ T ∧ v ∈ T, w T = b s(u,v)

@[expose] public def radius (σ : ℝ) := sSup {r | BoxRadius σ r}

open MatchingCut in
public theorem matching_upper (hs : 0 < σ) (hu : σ ≤ 1/2) {r : ℝ} (box : BoxRadius σ r) :
    r ≤ σ/(2-3*σ) := by
  let m := ⌊1/(2*σ)⌋₊
  have mp : 0 < m := Nat.floor_pos.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have mm : (1:ℝ) ≤ m := by exact_mod_cast mp
  have lo : (m:ℝ) ≤ 1/(2*σ) := Nat.floor_le (by positivity)
  have hi : 1/(2*σ) < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have s1 := (le_div_iff₀ (by positivity)).mp lo
  have s2 := (div_lt_iff₀ (by positivity)).mp hi
  have hr : 4*((2*m-1:ℝ)/(8*m))+3*0+σ ≤ 1 := by
    field_simp
    linarith only [s1]
  have h := box.2 _ (dense mp) (div_nonneg (by linarith only [mm]) (by positivity))
    le_rfl hr (tag (1-r) (1+r))
  obtain ⟨w,hw,_,load⟩ := h (by
    intro i j _
    simp only [tag,Sym2.lift_mk]
    split <;> apply abs_le.mpr <;> constructor <;> linarith only [box.1])
  apply (le_div_iff₀ (by linarith only [hu])).mpr
  linarith only [mul_le_mul_of_nonneg_left (necessary mp r w hw load) hs.le,
    mul_le_mul_of_nonneg_left s2.le box.1]

/-- Optimal first-order radius, with no restriction on either deficit. -/
public theorem universal_half :
    Tendsto (fun s : ℝ => radius s / s) (𝓝[>] 0) (𝓝 (1/2)) := by
  have near : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have small (a : ℝ) (ha : 0 < a) : ∀ᶠ s : ℝ in 𝓝[>] 0, s < a :=
    (eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds
  have sample (c : ℝ) (hc : 0 ≤ c) (hu : c < 1/2) :
      ∀ᶠ s : ℝ in 𝓝[>] 0, BoxRadius s (c*s) := by
    obtain ⟨ε,ep,h⟩ := universal_half_lower.{0} hc hu
    filter_upwards [near,small ε ep] with s hs he
    refine ⟨mul_nonneg hc hs.le,?_⟩
    intro U _ _ H x y hd hx hy hr
    exact h H hd hx hy hs.le he.le hr
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    let c := (max a 0+1/2)/2
    have hc : 0 ≤ c := by unfold c; positivity
    have hu : c < 1/2 := by
      unfold c
      linarith only [max_lt ha (by norm_num : (0:ℝ) < 1/2)]
    filter_upwards [near,small (1/2) (by norm_num),sample c hc hu] with s hs he hb
    have bound : BddAbove {r | BoxRadius s r} :=
      ⟨_,fun _ hr => matching_upper hs he.le hr⟩
    have lb : c*s ≤ radius s := le_csSup bound hb
    apply (lt_div_iff₀ hs).mpr
    exact (mul_lt_mul_of_pos_right (show a < c by unfold c; linarith only [ha,le_max_left a 0]) hs).trans_le lb
  intro b hb
  have bp : 0 < b := by linarith only [hb]
  filter_upwards [near,small (1/2) (by norm_num),sample 0 le_rfl (by norm_num),
    small ((2*b-1)/(3*b)) (by exact div_pos (by linarith only [hb]) (by positivity))] with s hs he h0 ht
  have ub : radius s ≤ s/(2-3*s) :=
    csSup_le ⟨_,h0⟩ (fun _ hr => matching_upper hs he.le hr)
  apply (div_lt_iff₀ hs).mpr
  refine ub.trans_lt ((div_lt_iff₀ (by linarith only [he])).mpr ?_)
  linarith only [mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity : 0 < 3*b)).mp ht) hs]

end DLP.LiuBridge

#print axioms DLP.LiuBridge.sc_mono
#print axioms DLP.LiuBridge.sc_join
#print axioms DLP.LiuBridge.sc_diff
#print axioms DLP.LiuBridge.sc_dis
#print axioms DLP.LiuBridge.sc_remove
#print axioms DLP.LiuBridge.sc_all
#print axioms DLP.LiuBridge.sc_max
#print axioms DLP.LiuBridge.sc_pos
#print axioms DLP.LiuBridge.sep_sym
#print axioms DLP.LiuBridge.sep_tri
#print axioms DLP.LiuBridge.ball_in
#print axioms DLP.LiuBridge.ball_dis
#print axioms DLP.LiuBridge.zeros_sub
#print axioms DLP.LiuBridge.three_centers
#print axioms DLP.LiuBridge.leak_bound
#print axioms DLP.LiuBridge.common_small
#print axioms DLP.LiuBridge.meet_lower
#print axioms DLP.LiuBridge.bmono
#print axioms DLP.LiuBridge.small_supply
#print axioms DLP.LiuBridge.typical_centers
#print axioms DLP.LiuBridge.small_side_lower
#print axioms DLP.LiuBridge.triangle_rows
#print axioms DLP.LiuBridge.tax_alternative
#print axioms DLP.LiuBridge.distant_tax
#print axioms DLP.LiuBridge.sum_rectangle
#print axioms DLP.LiuBridge.row_scales
#print axioms DLP.LiuBridge.small_ball_impossible
#print axioms DLP.LiuBridge.row_diameter
#print axioms DLP.LiuBridge.typical_sum
#print axioms DLP.LiuBridge.rows_binary
#print axioms DLP.LiuBridge.capacity
#print axioms DLP.LiuBridge.partner_layers
#print axioms DLP.LiuBridge.red_sum_flip
#print axioms DLP.LiuBridge.book_variance
#print axioms DLP.LiuBridge.book_l1
#print axioms DLP.LiuBridge.anchors
#print axioms DLP.LiuBridge.cut_sum
#print axioms DLP.LiuBridge.split_size
#print axioms DLP.LiuBridge.split_point
#print axioms DLP.LiuBridge.red_partition
#print axioms DLP.LiuBridge.red_mem
#print axioms DLP.LiuBridge.red_sym
#print axioms DLP.LiuBridge.red_book
#print axioms DLP.LiuBridge.reconstruct
#print axioms DLP.LiuBridge.fit_row
#print axioms DLP.LiuBridge.density_from_fit
#print axioms DLP.LiuBridge.binary_point
#print axioms DLP.LiuBridge.binary_fit
#print axioms DLP.LiuBridge.tax_budget
#print axioms DLP.LiuBridge.slope_from_rows
#print axioms DLP.LiuBridge.rescale
#print axioms DLP.LiuBridge.rescale_min
#print axioms DLP.LiuBridge.rescale_row
#print axioms DLP.LiuBridge.rescale_sep
#print axioms DLP.LiuBridge.rescale_link
#print axioms DLP.LiuBridge.rescale_leak
#print axioms DLP.LiuBridge.cost_props
#print axioms DLP.LiuBridge.tight_of_cost
#print axioms DLP.LiuBridge.traffic_err
#print axioms DLP.LiuBridge.traffic_spill
#print axioms DLP.LiuBridge.clean_bulk
#print axioms DLP.LiuBridge.assemble_rows
#print axioms DLP.LiuBridge.scale_price
#print axioms DLP.LiuBridge.scale_loss
#print axioms DLP.LiuBridge.price_bounds
#print axioms DLP.LiuBridge.transfer_loss
#print axioms DLP.LiuBridge.extract_rows
#print axioms DLP.LiuBridge.robust_rows
#print axioms DLP.LiuBridge.universal_half_lower
#print axioms DLP.LiuBridge.dual_necessary
#print axioms DLP.LiuBridge.MatchingCut.counts
#print axioms DLP.LiuBridge.MatchingCut.dense
#print axioms DLP.LiuBridge.MatchingCut.necessary
#print axioms DLP.LiuBridge.matching_upper
#print axioms DLP.LiuBridge.universal_half
-- FINAL-ROWS
