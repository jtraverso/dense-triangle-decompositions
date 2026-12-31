module
public import Mathlib.Tactic
public import TripCost

open Finset Classical
noncomputable section
namespace DLP.LiuBridge.TripartiteCost
variable {V : Type*}

/- Independent uniform samples from nonempty finite classes. -/
@[expose] public def av (A : Finset V) (f : V → ℝ) := (∑ u ∈ A, f u) / sizeR A

private lemma srpos {A : Finset V} (ha : A.Nonempty) : 0 < sizeR A :=
  Nat.cast_pos.mpr (card_pos.mpr ha)

private lemma av_const {A : Finset V} (ha : A.Nonempty) (c : ℝ) :
    av A (fun _ => c) = c := by
  unfold av
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ c (srpos ha).ne'

private lemma av_add (A : Finset V) (f g : V → ℝ) :
    av A (fun v => f v + g v) = av A f + av A g := by
  unfold av
  rw [sum_add_distrib,add_div]

private lemma av_sub (A : Finset V) (f g : V → ℝ) :
    av A (fun v => f v - g v) = av A f - av A g := by
  unfold av
  rw [sum_sub_distrib,sub_div]

private lemma av_mul (A : Finset V) (c : ℝ) (f : V → ℝ) :
    av A (fun v => c*f v) = c*av A f := by
  unfold av
  rw [← mul_sum,mul_div_assoc]

private lemma av_le {A : Finset V} {f g : V → ℝ} (h : ∀ v ∈ A, f v ≤ g v) :
    av A f ≤ av A g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

private lemma av_abs (A : Finset V) (f : V → ℝ) :
    |av A f| ≤ av A (fun v => |f v|) := by
  unfold av
  rw [abs_div,abs_of_nonneg (show 0 ≤ sizeR A from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private lemma av_swap (A B : Finset V) (f : V → V → ℝ) :
    av A (fun u => av B (f u)) = av B (fun v => av A (fun u => f u v)) := by
  unfold av
  rw [← sum_div,← sum_div,sum_comm,div_right_comm]

@[expose] public def meanPair (A B : Finset V) (f : V → V → ℝ) :=
  av A fun u => av B (f u)

@[expose] public def triSum (f : V → V → ℝ) (u v z : V) := f u v + f u z + f v z

@[expose] public def defect (A B : Finset V) (f : V → V → ℝ) :=
  av A fun u => av B fun z => av A fun v => |triSum f u v z|

@[expose] public def dev (A B : Finset V) (f : V → V → ℝ) (b : ℝ) :=
  meanPair A B fun u v => |f u v - b|

private lemma pair_flip (A B : Finset V) {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    meanPair A B f = meanPair B A f := by
  unfold meanPair
  rw [av_swap]
  exact congrArg (av B) (funext fun v => congrArg (av A) (funext fun u => hf u v))

private lemma pair_total {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (f : V → V → ℝ) :
    block A B f = sizeR A * sizeR B * meanPair A B f := by
  unfold meanPair av block
  rw [← sum_div]
  rw [mul_assoc (sizeR A),mul_left_comm, mul_div_cancel₀ _ (srpos ha).ne',
    mul_div_cancel₀ _ (srpos hb).ne']

private lemma av_tri {A : Finset V} (ha : A.Nonempty) (f : V → V → ℝ) (u z : V) :
    av A (fun v => triSum f u v z) = av A (f u) + f u z + av A (fun v => f v z) := by
  simp only [triSum,av_add,av_const ha]

private lemma by_column {A : Finset V} (ha : A.Nonempty) (f : V → V → ℝ) (z : V) :
    av A (fun u => av A (fun v => triSum f u v z)) =
      meanPair A A f + 2*av A (fun v => f v z) := by
  simp only [av_tri ha,av_add,av_const ha,meanPair]
  ring

private lemma column_cost {A : Finset V} (ha : A.Nonempty) (B : Finset V) (f : V → V → ℝ) :
    av B (fun z => |meanPair A A f + 2*av A (fun v => f v z)|) ≤ defect A B f := by
  unfold defect
  rw [av_swap A B]
  apply av_le
  intro z _
  rw [← by_column ha f z]
  exact (av_abs _ _).trans (av_le fun u _ => av_abs _ _)

private lemma defect_nn (A B : Finset V) (f : V → V → ℝ) : 0 ≤ defect A B f := by
  unfold defect av sizeR
  positivity

private lemma defect_mean {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (f : V → V → ℝ) :
    |meanPair A A f + 2*meanPair A B f| ≤ defect A B f := by
  have h := (av_abs _ _).trans (column_cost ha B f)
  rw [av_add,av_const hb,av_mul,← av_swap] at h
  exact h

private lemma fluctuation {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (f : V → V → ℝ) :
    av B (fun z => |av A (fun v => f v z)-meanPair A B f|) ≤ defect A B f := by
  let b := meanPair A B f
  let a := meanPair A A f
  have h (z : V) : 2*|av A (fun v => f v z)-b| ≤
      |a+2*av A (fun v => f v z)|+|a+2*b| := by
    have e := abs_sub_le (a+2*av A (fun v => f v z)) 0 (a+2*b)
    rw [sub_zero,zero_sub,abs_neg] at e
    rw [show a+2*av A (fun v => f v z)-(a+2*b) = 2*(av A (fun v => f v z)-b) by ring,
        abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
    exact e
  have hh := av_le (A := B) fun z _ => h z
  rw [av_mul,av_add,av_const hb] at hh
  unfold a b at hh
  linarith only [hh,column_cost ha B f,defect_mean ha hb f]

private lemma row_fluct {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    av A (fun u => |av B (f u)-meanPair A B f|) ≤ defect B A f := by
  rw [pair_flip A B hf]
  refine le_trans (av_le fun u _ => le_of_eq ?_) (fluctuation hb ha f)
  rw [show f u = fun v => f v u from funext fun v => hf u v]

private lemma row_bound {a b c d r : ℝ} (e : a-b= -c-d+r) :
    |a| ≤ |b|+|c|+|d|+|r| := by
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c,
    le_abs_self d,neg_le_abs d,le_abs_self r,neg_le_abs r]

private lemma cross_one {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    dev A B f (meanPair A B f) ≤ 3*defect A B f+defect B A f := by
  let q (u z : V) := av A fun v => triSum f u v z
  let c (z : V) := av A fun v => f v z
  let b := meanPair A B f
  have hq (u : V) : av B (q u) = av A (f u) + av B (f u) + b := by
    change av B (fun z => av A fun v => triSum f u v z) = _
    simp only [av_tri ha,av_add,av_const hb]
    rw [← av_swap A B f]
    rfl
  have h (u z : V) : |f u z-b| ≤ |q u z|+|av B (q u)|+|c z-b|+|av B (f u)-b| := by
    apply row_bound
    rw [hq]
    unfold q c
    rw [av_tri ha]
    ring
  have h1 (u : V) : av B (fun z => |f u z-b|) ≤
      2*av B (fun z => av A fun v => |triSum f u v z|) + defect A B f + |av B (f u)-b| := by
    have h2 := av_le (A := B) fun z _ => h u z
    rw [av_add,av_add,av_add,av_const hb,av_const hb] at h2
    have h3 : av B (fun z => |q u z|) ≤ av B (fun z => av A fun v => |triSum f u v z|) :=
      av_le fun z _ => av_abs _ _
    have h4 : av B (fun z => |c z-b|) ≤ defect A B f := fluctuation ha hb f
    linarith only [h2,h3,h4,av_abs B (q u)]
  have h2 := av_le (A := A) fun u _ => h1 u
  rw [av_add,av_add,av_mul,av_const ha] at h2
  unfold dev meanPair defect
  unfold b at h2
  have h3 := row_fluct ha hb hf
  unfold meanPair defect at h2 h3
  linarith only [h2,h3]

/-- Distances in a mixed block and the corresponding diagonal block. -/
public theorem block_rigidity {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    dev A B f (meanPair A B f) ≤ 2*(defect A B f+defect B A f) ∧
    dev A A f (-2*meanPair A B f) ≤ defect A B f+2*defect B A f := by
  constructor
  · have h := cross_one hb ha hf
    rw [pair_flip B A hf] at h
    have flip : dev B A f (meanPair A B f) = dev A B f (meanPair A B f) :=
      pair_flip B A (f := fun u v => |f u v-meanPair A B f|) fun u v => by rw [hf u v]
    rw [flip] at h
    linarith only [h,cross_one ha hb hf]
  let b := meanPair A B f
  let r (u : V) := av B (f u)-b
  have pt (u v : V) : |f u v- -2*b| ≤
      av B (fun z => |triSum f u v z|)+|r u|+|r v| := by
    have h := av_abs B (fun z => triSum f u v z)
    simp only [triSum,av_add,av_const hb] at h
    have e : f u v- -2*b = f u v+av B (f u)+av B (f v)-r u-r v := by unfold r; ring
    rw [e]
    apply abs_le.mpr
    unfold triSum
    obtain ⟨l,t⟩ := abs_le.mp h
    constructor <;> linarith [neg_le_abs (r u),neg_le_abs (r v),le_abs_self (r u),le_abs_self (r v)]
  have h := av_le (A := A) fun u _ => av_le (A := A) fun v _ => pt u v
  simp only [av_add,av_const ha] at h
  have hh (u : V) := av_swap A B (fun v z => |triSum f u v z|)
  simp only [hh] at h
  have h1 : av A (fun u => |r u|) ≤ defect B A f := row_fluct ha hb hf
  change av A (fun u => av A fun v => |f u v- -2*b|) ≤ _
  unfold defect at h1 ⊢
  linarith only [h,h1]

@[expose] public def six (A B D : Finset V) (f : V → V → ℝ) :=
  defect A B f + defect B A f + defect B D f + defect D B f + defect D A f + defect A D f

@[expose] public def center (A B D : Finset V) (f : V → V → ℝ) :=
  (meanPair A B f+meanPair B D f+meanPair D A f)/3

private lemma triangle_three (a b c : ℝ) : |a-c| ≤ |a-b|+|b-c| :=
  abs_sub_le _ _ _

private lemma dev_shift {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (f : V → V → ℝ) (b c : ℝ) : dev A B f c ≤ dev A B f b + |b-c| := by
  have h := av_le (A := A) fun u _ => av_le (A := B) fun v _ => triangle_three (f u v) b c
  simp only [av_add,av_const ha,av_const hb] at h
  exact h

private lemma shared_class {A B D : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : D.Nonempty) {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    2*|meanPair A B f-meanPair D A f| ≤ defect A B f+defect A D f := by
  rw [pair_flip D A hf]
  obtain ⟨l,r⟩ := abs_le.mp (defect_mean ha hb f)
  obtain ⟨l',r'⟩ := abs_le.mp (defect_mean ha hd f)
  have e : 2*|meanPair A B f-meanPair A D f| = |2*(meanPair A B f-meanPair A D f)| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [e]
  apply abs_le.mpr
  constructor <;> linarith

private lemma middle_three (a b c : ℝ) :
    3*|a-(a+b+c)/3| ≤ |a-b|+|c-a| := by
  have h := abs_add_le (a-b) (a-c)
  rw [show a-b+(a-c) = 3*(a-(a+b+c)/3) by ring, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<3), abs_sub_comm a c] at h
  exact h

private lemma centered {A B D : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : D.Nonempty) {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    let b := center A B D f
    |meanPair A B f-b|+|meanPair B D f-b|+|meanPair D A f-b| ≤ six A B D f/3 := by
  let u := meanPair A B f
  let v := meanPair B D f
  let w := meanPair D A f
  have h1 := middle_three u v w
  have h2 := middle_three v w u
  have h3 := middle_three w u v
  rw [show v+w+u=u+v+w by ring] at h2
  rw [show w+u+v=u+v+w by ring] at h3
  have g1 := shared_class ha hb hd hf
  have g2 := shared_class hb hd ha hf
  have g3 := shared_class hd ha hb hf
  rw [abs_sub_comm] at g1 g2 g3
  unfold u v w at h1 h2 h3
  dsimp only [center,six]
  linarith only [h1,h2,h3,g1,g2,g3]

private lemma shifted_blocks {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) (b : ℝ) :
    dev A B f b + (dev A A f (-2*b)+dev B B f (-2*b))/4 ≤
      11/4*(defect A B f+defect B A f)+2*|meanPair A B f-b| := by
  obtain ⟨x,y⟩ := block_rigidity ha hb hf
  have z := (block_rigidity hb ha hf).2
  rw [pair_flip B A hf] at z
  have a := dev_shift ha ha f (-2*meanPair A B f) (-2*b)
  have c := dev_shift hb hb f (-2*meanPair A B f) (-2*b)
  have e : |-2*meanPair A B f- -2*b| = 2*|meanPair A B f-b| := by
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [e] at a c
  linarith only [x,y,z,a,c,dev_shift ha hb f (meanPair A B f) b]

public theorem six_rigidity {A B D : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : D.Nonempty) {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u) :
    let b := center A B D f
    dev A B f b + dev B D f b + dev D A f b +
      (dev A A f (-2*b)+dev B B f (-2*b)+dev D D f (-2*b))/2 ≤ 41/12*six A B D f := by
  let b := center A B D f
  have h := centered ha hb hd hf
  dsimp only [six] at h ⊢
  have h1 := shifted_blocks ha hb hf b
  have h2 := shifted_blocks hb hd hf b
  have h3 := shifted_blocks hd ha hf b
  unfold b at h1 h2 h3
  linarith only [h,h1,h2,h3]

/- Conversion to unordered counts. The same displacement b is used on
   all blocks. A diagonal pair is counted with weight one half. -/
@[expose] public def mass (A B D : Finset V) (f : V → V → ℝ) :=
  across A B D f + diagonalBlocks A B D f / 2

@[expose] public def coreLoss (A B D : Finset V) (d : V → V → ℝ) (b : ℝ) :=
  across A B D (fun u v => |d u v-b|) +
    diagonalBlocks A B D (fun u v => |d u v- -2*b|)/2

private lemma dev_total {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (f : V → V → ℝ) (b : ℝ) {m : ℝ} (h : sizeR A ≤ m) (k : sizeR B ≤ m) :
    block A B (fun u v => |f u v-b|) ≤ m^2*dev A B f b := by
  rw [pair_total ha hb]
  have nn : 0 ≤ dev A B f b := by unfold dev meanPair av sizeR; positivity
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h k (Nat.cast_nonneg _)
    (le_trans (Nat.cast_nonneg _) h)) nn

public theorem weighted_rigidity {A B D : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : D.Nonempty) {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u)
    {m : ℝ} (a : sizeR A ≤ m) (b : sizeR B ≤ m) (d : sizeR D ≤ m) :
    coreLoss A B D f (center A B D f) ≤ 41/12*m^2*six A B D f := by
  let r := center A B D f
  have h := six_rigidity ha hb hd hf
  dsimp only at h
  have x := add_le_add (add_le_add (dev_total ha hb f r a b) (dev_total hb hd f r b d))
    (dev_total hd ha f r d a)
  have y := add_le_add (add_le_add (dev_total ha ha f (-2*r) a a)
    (dev_total hb hb f (-2*r) b b)) (dev_total hd hd f (-2*r) d d)
  unfold r at x y
  unfold coreLoss across diagonalBlocks
  linarith only [x,y,mul_le_mul_of_nonneg_left h (sq_nonneg m)]

private lemma block_sub (A B : Finset V) (f g : V → V → ℝ) :
    block A B (fun u v => f u v-g u v) = block A B f-block A B g := by
  simp only [block,sum_sub_distrib]

private lemma block_mono (A B : Finset V) {f g : V → V → ℝ} (h : ∀ u v, f u v ≤ g u v) :
    block A B f ≤ block A B g := sum_le_sum fun u _ => sum_le_sum fun v _ => h u v

private lemma tail_block (A B : Finset V) {d f : V → V → ℝ} (hf : ∀ u v, f u v ≤ d u v)
    (b : ℝ) : block A B (fun u v => |d u v-b|) ≤
      block A B (fun u v => |f u v-b|) + (block A B d-block A B f) := by
  rw [← sub_le_iff_le_add',← block_sub,← block_sub]
  apply block_mono
  intro u v
  have h := triangle_three (d u v) (f u v) b
  rw [abs_of_nonneg (sub_nonneg.mpr (hf u v))] at h
  linarith only [h]

public theorem scaled_core {A B D : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : D.Nonempty) {f d : V → V → ℝ} (hf : ∀ u v, f u v = f v u)
    (hle : ∀ u v, f u v ≤ d u v) {n : ℝ} (a : sizeR A ≤ n/2)
    (b : sizeR B ≤ n/2) (c : sizeR D ≤ n/2) :
    coreLoss A B D d (center A B D f) ≤
      n^2*six A B D f + (mass A B D d-mass A B D f) := by
  let r := center A B D f
  have h := weighted_rigidity ha hb hd hf a b c
  have nn : 0 ≤ six A B D f := by
    unfold six
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (defect_nn _ _ _)
      (defect_nn _ _ _)) (defect_nn _ _ _)) (defect_nn _ _ _)) (defect_nn _ _ _)) (defect_nn _ _ _)
  have x := add_le_add (add_le_add (tail_block A B hle r) (tail_block B D hle r))
    (tail_block D A hle r)
  have y := add_le_add (add_le_add (tail_block A A hle (-2*r)) (tail_block B B hle (-2*r)))
    (tail_block D D hle (-2*r))
  unfold r at x y
  unfold coreLoss across diagonalBlocks at h
  unfold coreLoss mass across diagonalBlocks
  linarith only [x,y,h,mul_nonneg (sq_nonneg n) nn]

/- The six signed means. The only negative contribution is charged to
   absent mixed triples. Here g denotes the incidence indicator. -/
@[expose] public def misses (g : V → V → V → ℝ) (A B : Finset V) :=
  av A fun u => av B fun z => av A fun v => 1-g u v z

@[expose] public def sixMiss (g : V → V → V → ℝ) (A B D : Finset V) :=
  misses g A B + misses g B A + misses g B D + misses g D B + misses g D A + misses g A D

@[expose] public def mixedLower (f : V → V → ℝ) (g : V → V → V → ℝ) (t : ℝ)
    (A B : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ∀ z ∈ B, -(3*t/2)*(1-g u v z) ≤ triSum f u v z

private lemma signed_mean {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    {f : V → V → ℝ} {g : V → V → V → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ u v z, g u v z ≤ 1) (h : mixedLower f g t A B) :
    defect A B f ≤ meanPair A A f+2*meanPair A B f+3*t*misses g A B := by
  have pt (u : V) (hu : u ∈ A) (z : V) (hz : z ∈ B) (v : V) (hv : v ∈ A) :
      |triSum f u v z| ≤ triSum f u v z+3*t*(1-g u v z) := by
    apply abs_le.mpr
    constructor <;> linarith only [h u hu v hv z hz,mul_nonneg ht (sub_nonneg.mpr (hg u v z))]
  have h1 := av_le fun u hu => av_le fun z hz => av_le (pt u hu z hz)
  simp only [av_add,av_mul] at h1
  have he : av A (fun u => av B (fun z => av A fun v => triSum f u v z)) =
      meanPair A A f+2*meanPair A B f := by
    rw [av_swap A B]
    simp only [by_column ha,av_add,av_const hb,av_mul]
    rw [← av_swap A B f]
    rfl
  rw [he] at h1
  exact h1

@[expose] public def discrepancy (n : ℝ) (f : V → V → ℝ) (A B : Finset V) :=
  |n^2/9-sizeR A*sizeR B| *|meanPair A B f|

@[expose] public def imbalance (n : ℝ) (f : V → V → ℝ) (A B D : Finset V) :=
  (discrepancy n f A A+discrepancy n f B B+discrepancy n f D D)/2 +
    discrepancy n f A B+discrepancy n f B D+discrepancy n f D A

private lemma adjust {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (f : V → V → ℝ) (n : ℝ) :
    n^2/9*meanPair A B f ≤ block A B f+discrepancy n f A B := by
  rw [pair_total ha hb]
  unfold discrepancy
  rw [← abs_mul]
  linarith only [le_abs_self ((n^2/9-sizeR A*sizeR B)*meanPair A B f)]

public theorem signed_core {A B D : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : D.Nonempty) {f : V → V → ℝ} (hf : ∀ u v, f u v = f v u)
    (n : ℝ) {g : V → V → V → ℝ} {t : ℝ} (ht : 0 ≤ t) (hg : ∀ u v z, g u v z ≤ 1)
    (ab : mixedLower f g t A B) (ba : mixedLower f g t B A)
    (bd : mixedLower f g t B D) (db : mixedLower f g t D B)
    (da : mixedLower f g t D A) (ad : mixedLower f g t A D) :
    n^2*six A B D f/36 ≤ mass A B D f+imbalance n f A B D+
      n^2*t*sixMiss g A B D/12 := by
  have pair {U W : Finset V} (hu : U.Nonempty) (hw : W.Nonempty)
      (uw : mixedLower f g t U W) (wu : mixedLower f g t W U) :
      n^2*(defect U W f+defect W U f) ≤
        n^2*(meanPair U U f+2*meanPair U W f+3*t*misses g U W+
          (meanPair W W f+2*meanPair U W f+3*t*misses g W U)) := by
    have h := add_le_add (signed_mean hu hw ht hg uw) (signed_mean hw hu ht hg wu)
    rw [pair_flip W U hf] at h
    exact mul_le_mul_of_nonneg_left h (sq_nonneg n)
  unfold mass diagonalBlocks across imbalance six sixMiss
  linarith only [pair ha hb ab ba,pair hb hd bd db,pair hd ha da ad,
    adjust ha hb f n,adjust hb hd f n,adjust hd ha f n,
    adjust ha ha f n,adjust hb hb f n,adjust hd hd f n]

variable (C : Complex V)

/- The comparison uses one new scale for the entire core and a freely
   chosen class at each exceptional vertex. Nonedges carry no price. -/
@[expose] public def fitPair (φ : Sym2 V → ℝ) (u v : V) (w : ℝ) :=
  if C.graph.Adj u v then |φ s(u,v)-w| else 0

@[expose] public def fitRow (φ : Sym2 V → ℝ) (col : V → Fin 3)
    (R : Finset V) (z : V) (i : Fin 3) (b : ℝ) :=
  ∑ v ∈ R, fitPair C φ z v ((1-b)*profile col i v)

@[expose] public def interior (φ : Sym2 V → ℝ) (S : Finset V) :=
  block S S (fun u v => |price C φ u v|)/2

@[expose] public def trial (φ : Sym2 V → ℝ) (col : V → Fin 3)
    (A B D R S : Finset V) (d : V → V → ℝ) (i : V → Fin 3) (b : ℝ) :=
  coreLoss A B D d b + (∑ z ∈ S, fitRow C φ col R z (i z) b) +
    block S S (fun u v => fitPair C φ u v ((1-b)*model i u v))/2

private lemma fit_shift (φ : Sym2 V → ℝ) (col : V → Fin 3)
    (R : Finset V) (z : V) (i : Fin 3) (b : ℝ) :
    fitRow C φ col R z i b ≤ fitRow C φ col R z i 0 + sizeR R*(2*|b|) := by
  have pt (v : V) : fitPair C φ z v ((1-b)*profile col i v) ≤
      fitPair C φ z v ((1-0)*profile col i v) + 2*|b| := by
    unfold fitPair
    split
    · rw [sub_zero,one_mul]
      have h := triangle_three (φ s(z,v)) (profile col i v) ((1-b)*profile col i v)
      rw [show profile col i v-(1-b)*profile col i v=b*profile col i v by ring,abs_mul] at h
      have ht : |profile col i v| ≤ 2 := by unfold profile cell; split <;> norm_num
      linarith only [h,mul_le_mul_of_nonneg_left ht (abs_nonneg b)]
    simp [abs_nonneg]
  have h := sum_le_sum (s := R) fun v _ => pt v
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  exact h

private lemma fit_inside (φ : Sym2 V → ℝ) (S : Finset V) (i : V → Fin 3) (b : ℝ) :
    block S S (fun u v => fitPair C φ u v ((1-b)*model i u v))/2 ≤
      interior C φ S+(1+|b|)*(sizeR S)^2 := by
  have pt (u v : V) : fitPair C φ u v ((1-b)*model i u v) ≤
      |price C φ u v| + (1+|b|)*2 := by
    unfold fitPair price
    split
    · have h := triangle_three (φ s(u,v)) 0 ((1-b)*model i u v)
      rw [sub_zero,zero_sub,abs_neg,abs_mul] at h
      have ht : |model i u v| ≤ 2 := by unfold model; split <;> norm_num
      have h1 := triangle_three 1 0 b
      rw [sub_zero,abs_one,zero_sub,abs_neg] at h1
      exact h.trans (add_le_add le_rfl (mul_le_mul h1 ht (abs_nonneg _) (by positivity)))
    positivity
  have h := block_mono S S pt
  unfold block at h
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  unfold interior block sizeR
  linarith only [h]

@[expose] public def switchError (R S : Finset V) (b : ℝ) :=
  2*|b| *sizeR S*sizeR R+(1+|b|)*(sizeR S)^2

/-- One comparison for all reassignments. L is the minimum in units
    of n times the unordered loss. Charging the comparison on missing
    core pairs as well only increases the trial value. -/
public theorem joint_fit {A B D : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : D.Nonempty) {f d : V → V → ℝ} (hf : ∀ u v, f u v = f v u)
    (hle : ∀ u v, f u v ≤ d u v) {n : ℝ} (hn : 0 ≤ n)
    (a : sizeR A ≤ n/2) (b : sizeR B ≤ n/2) (c : sizeR D ≤ n/2)
    (φ : Sym2 V → ℝ) (col : V → Fin 3) (R S : Finset V) (i : V → Fin 3)
    (hscale : center A B D f < 1) {L : ℝ}
    (hmin : ∀ (j : V → Fin 3) (q : ℝ), q < 1 →
      L ≤ n*trial C φ col A B D R S d j q) :
    L ≤ n^3*six A B D f+n*(mass A B D d-mass A B D f)+n*interior C φ S+
      n*(∑ z ∈ S, fitRow C φ col R z (i z) 0)+n*switchError R S (center A B D f) := by
  let q := center A B D f
  have h := sum_le_sum (s := S) fun z _ => fit_shift C φ col R z (i z) q
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have h1 := add_le_add (add_le_add (scaled_core ha hb hd hf hle a b c) h)
    (fit_inside C φ S i q)
  have h2 := hmin i q hscale
  unfold trial at h2
  unfold q at h1 h2
  unfold switchError sizeR
  unfold sizeR at h1
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hn]

variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma rotate_box (A B S : Finset V) (g : V → V → V → ℝ) :
    box A B S g = ∑ z ∈ S, block A B (fun u v => g u v z) := by
  unfold box block
  conv =>
    lhs
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]

omit [Fintype V] in
private lemma sum_faces (A B D S : Finset V) :
    (∑ z ∈ S, across A B D (fun u v => incident C u v z)) = exceptionalFaces C A B D S := by
  unfold across exceptionalFaces
  rw [sum_add_distrib,sum_add_distrib,rotate_box,rotate_box,rotate_box]

@[expose] public def starBudget (φ : Sym2 V → ℝ) (R S : Finset V) (n μ : ℝ) :=
  μ*(sizeR S*n^2+n*∑ z ∈ S, armNorm C φ R z)

@[expose] public def localStars (φ : Sym2 V → ℝ) (col : V → Fin 3)
    (A B D R S : Finset V) (μ : ℝ) : Prop :=
  ∀ z ∈ S, ∃ i : Fin 3,
    let W := 3*C.order*∑ v ∈ R, price C φ z v
    let e := μ*(C.order^2+C.order*armNorm C φ R z)
    3/2*(9*across A B D (fun u v => incident C u v z)-2*C.order^2) ≤ W+e ∧
      3*C.order*fitRow C φ col R z i 0 ≤ 112*(W+e)

/-- The class is chosen separately for each center but the same assignment
    is used in the integrated estimate and in the model comparison. -/
public theorem integrate_stars (φ : Sym2 V → ℝ) (col : V → Fin 3)
    (A B D R S : Finset V) {μ : ℝ} (hl : localStars C φ col A B D R S μ) :
    ∃ i : V → Fin 3,
      3/2*(9*exceptionalFaces C A B D S-2*sizeR S*C.order^2) ≤
        3*C.order*block S R (price C φ)+starBudget C φ R S C.order μ ∧
      1/112*(3*C.order*∑ z ∈ S, fitRow C φ col R z (i z) 0) ≤
        3*C.order*block S R (price C φ)+starBudget C φ R S C.order μ := by
  unfold localStars at hl
  choose! i hi using hl
  have h := sum_le_sum (s := S) fun z hz => (hi z hz).1
  have k := sum_le_sum (s := S) fun z hz => (hi z hz).2
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_faces] at h k
  refine ⟨i,?_,?_⟩
  · unfold starBudget sizeR block
    linarith only [h]
  · unfold starBudget sizeR block
    linarith only [k]

/- Transfer from the actual core, including absent pairs. -/
@[expose] public def labelled (col : V → Fin 3) (U : Finset V) (i : Fin 3) :=
  ∀ u ∈ U, col u = i

omit [Fintype V] [DecidableEq V] in
private lemma block_eq_on (U W : Finset V) {f g : V → V → ℝ}
    (h : ∀ u ∈ U, ∀ v ∈ W, f u v = g u v) : block U W f = block U W g :=
  sum_congr rfl fun u hu => sum_congr rfl (h u hu)

omit [Fintype V] [DecidableEq V] in
private lemma actual_mass (φ : Sym2 V → ℝ) (col : V → Fin 3) {A B D : Finset V}
    (a : labelled col A 0) (b : labelled col B 1) (d : labelled col D 2) :
    mass A B D (changeOn C φ col) = coreChange C φ A B D := by
  have diag {U : Finset V} {i : Fin 3} (h : labelled col U i) :
      block U U (changeOn C φ col) = block U U (fun u v => price C φ u v-2*(1-gap C u v)) := by
    apply block_eq_on
    intro u hu v hv
    simp only [changeOn,price,gap,model,h u hu,h v hv,↓reduceIte]
    split <;> ring
  have cross {U W : Finset V} {i j : Fin 3} (h : labelled col U i) (k : labelled col W j)
      (ne : i ≠ j) :
      block U W (changeOn C φ col) = block U W (fun u v => price C φ u v+(1-gap C u v)) := by
    apply block_eq_on
    intro u hu v hv
    simp only [changeOn,price,gap,model,h u hu,k v hv,ne,↓reduceIte]
    split <;> ring
  unfold mass coreChange across diagonalBlocks
  rw [diag a,diag b,diag d,cross a b (by decide),cross b d (by decide),cross d a (by decide),add_comm]

omit [Fintype V] [DecidableEq V] in
private lemma actual_tail (φ : Sym2 V → ℝ) (col : V → Fin 3) {A B D : Finset V}
    (a : labelled col A 0) (b : labelled col B 1) (d : labelled col D 2)
    {t : ℝ} (ht : 0 ≤ t) :
    across A B D (overrun C φ t) ≤
      mass A B D (changeOn C φ col) - mass A B D (capped C φ col t) := by
  have cross {U W : Finset V} {i j : Fin 3} (h : labelled col U i) (k : labelled col W j)
      (ne : i ≠ j) :
      block U W (overrun C φ t) =
        block U W (changeOn C φ col)-block U W (capped C φ col t) := by
    rw [← block_sub]
    apply block_eq_on
    intro u hu v hv
    exact (cross_overrun C φ col ht (by rw [h u hu,k v hv]; exact ne)).symm
  have diag (U : Finset V) : block U U (capped C φ col t) ≤ block U U (changeOn C φ col) :=
    block_mono U U fun _ _ => min_le_right _ _
  unfold mass across diagonalBlocks
  rw [cross a b (by decide),cross b d (by decide),cross d a (by decide)]
  linarith only [diag A,diag B,diag D]

omit [Fintype V] [DecidableEq V] in
private lemma capped_flip (φ : Sym2 V → ℝ) (col : V → Fin 3) (t : ℝ) (u v : V) :
    capped C φ col t u v = capped C φ col t v u := by
  unfold capped changeOn model
  rw [C.graph.adj_comm,show s(u,v)=s(v,u) from Sym2.eq_swap]
  by_cases h : col u = col v
  · simp [h]
  simp [h,Ne.symm h]

private lemma from_rows {φ : Sym2 V → ℝ} (hp : C.Covered φ)
    {col : V → Fin 3} {t : ℝ} (ht : 0 ≤ t) {R : Finset V}
    (hlo : ∀ u ∈ R, ∀ v ∈ R, -(t/2) ≤ changeOn C φ col u v)
    {U W : Finset V} (hu : U ⊆ R) (hw : W ⊆ R) {i j : Fin 3}
    (a : labelled col U i) (b : labelled col W j) (h : i ≠ j) :
    mixedLower (capped C φ col t) (incident C) t U W := by
  intro u m v l z k
  have he : model col u v + model col u z + model col v z = 0 := by
    norm_num [model,a u m,a v l,b z k,h]
  exact mixed_cap C hp col he ht (hlo u (hu m) v (hu l)) (hlo u (hu m) z (hw k))
    (hlo v (hu l) z (hw k))

/-- Finite tripartite comparison. All budgets refer to the actual partition.
    No averaged rigidity, signed cost, assignment or integrated star bound
    occurs among the hypotheses. -/
public theorem tripartite_ratio {x y σ t : ℝ} (hd : C.Dense x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ σ) (hr : 4*x+3*y+σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (ht0 : 0 ≤ t) (ht : t < 1) (hn : 0 < C.order)
    (col : V → Fin 3) (A B D S : Finset V)
    (ca : labelled col A 0) (cb : labelled col B 1) (cd : labelled col D 2)
    (hab : Disjoint A B) (hd' : Disjoint (A ∪ B) D)
    (hsep : Disjoint (A ∪ B ∪ D) S) (hcov : (A ∪ B ∪ D) ∪ S = univ)
    (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B) (hc : C.order/4 ≤ sizeR D)
    (hsz : 6*sizeR S ≤ C.order)
    (hlo : ∀ u ∈ A ∪ B ∪ D, ∀ v ∈ A ∪ B ∪ D, -(t/2) ≤ changeOn C φ col u v)
    {L μ η ε : ℝ} (he : 0 ≤ ε) (hη : 0 < η) (hu : η ≤ 1/8)
    (hscale : center A B D (capped C φ col t) < 1)
    (hmin : ∀ (j : V → Fin 3) (q : ℝ), q < 1 →
      L ≤ C.order*trial C φ col A B D (A ∪ B ∪ D) S (changeOn C φ col) j q)
    (hl : localStars C φ col A B D (A ∪ B ∪ D) S μ)
    (hcost : C.order*(imbalance C.order (capped C φ col t) A B D+
      C.order^2*t*sixMiss (incident C) A B D/12) ≤ ε/2)
    (hss : 12*sizeR S*(∑ u ∈ S, armNorm C φ (A ∪ B ∪ D) u) ≤ ε)
    (hw : starBudget C φ (A ∪ B ∪ D) S C.order μ ≤ ε)
    (hfit : C.order*switchError (A ∪ B ∪ D) S (center A B D (capped C φ col t)) ≤ ε)
    (hg : geomError C x S (across A B D (share C φ t)) ≤ ε)
    (htail : 3*t*C.order*across A B D (share C φ t) ≤ ε)
    (herr : 5*ε ≤ η/56*(x*C.order^3+L+σ*C.order^3))
    (hden : 2*redMass C φ+edgeTotal C φ ≤ (2/3+η)*C.order^2) :
    (3/4-5*η)*σ*(2*redMass C φ+edgeTotal C φ) ≤ edgeTotal C φ := by
  let R := A ∪ B ∪ D
  let f := capped C φ col t
  let d := changeOn C φ col
  have hle (u v : V) : f u v ≤ d u v := min_le_right _ _
  have hf := capped_flip C φ col t
  have ne {U : Finset V} (h : C.order/4 ≤ sizeR U) : U.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : (0:ℝ)<C.order/4) h))
  have a := ne ha
  have b := ne hb
  have c := ne hc
  have ra : A ⊆ R := fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inl h)))
  have rb : B ⊆ R := fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inr h)))
  have rd : D ⊆ R := fun _ h => mem_union.mpr (.inr h)
  have tot : sizeR A+sizeR B+sizeR D+sizeR S=C.order := by
    have h := congrArg Finset.card hcov
    rw [card_union_of_disjoint hsep,card_union_of_disjoint hd',card_union_of_disjoint hab,
      card_univ] at h
    unfold sizeR Complex.order
    exact_mod_cast h
  have s0 : 0 ≤ sizeR S := Nat.cast_nonneg _
  have h1 := signed_core a b c hf C.order ht0 (g := incident C)
    (fun u v z => by unfold incident; split <;> norm_num)
    (from_rows C hφ ht0 hlo ra rb ca cb (by decide))
    (from_rows C hφ ht0 hlo rb ra cb ca (by decide))
    (from_rows C hφ ht0 hlo rb rd cb cd (by decide))
    (from_rows C hφ ht0 hlo rd rb cd cb (by decide))
    (from_rows C hφ ht0 hlo rd ra cd ca (by decide))
    (from_rows C hφ ht0 hlo ra rd ca cd (by decide))
  obtain ⟨i,hi,hj⟩ := integrate_stars C φ col A B D R S hl
  have hjoint := joint_fit C a b c hf hle hn.le (by linarith only [tot,hb,hc,s0])
    (by linarith only [tot,ha,hc,s0]) (by linarith only [tot,ha,hb,s0]) φ col R S i hscale hmin
  have htotal := actual_mass C φ col ca cb cd
  have hpay := actual_tail C φ col ca cb cd ht0
  have hnn : 0 ≤ across A B D (overrun C φ t) := by
    have h (U W : Finset V) : 0 ≤ block U W (overrun C φ t) := by
      unfold block
      refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
      unfold overrun
      split
      · exact le_max_left _ _
      exact le_rfl
    exact add_nonneg (add_nonneg (h A B) (h B D)) (h D A)
  have hn6 : 0 ≤ six A B D f := by unfold six defect av sizeR; positivity
  have hdist : 0 ≤ 3*C.order*∑ z ∈ S, fitRow C φ col R z (i z) 0 := by
    refine mul_nonneg (by positivity) (sum_nonneg fun z _ => ?_)
    unfold fitRow
    refine sum_nonneg fun v _ => ?_
    unfold fitPair
    split <;> positivity
  refine local_ratio C hd hx hy hs hr hφ ht0 ht hn A B D S hab hd' hsep hcov ha hb hc hsz
    (mul_nonneg (pow_nonneg hn.le 3) hn6) (mul_nonneg hn.le (hnn.trans hpay)) hdist he hη hu
    (κ := η/56) (K := 1) (c := 1/112) (by positivity) (by linarith only [hη])
    (by linarith only [hu]) (by linarith) ?_ hss ?_ ?_ ?_ (mul_le_mul_of_nonneg_left hpay hn.le)
    hg htail herr hden
  · rw [← htotal]
    unfold f
    linarith only [hcost,mul_le_mul_of_nonneg_left h1 hn.le]
  · exact hi.trans (add_le_add le_rfl hw)
  · exact hj.trans (add_le_add le_rfl hw)
  · unfold interior at hjoint
    unfold R d at hjoint
    unfold f R
    linarith only [hjoint,hfit]

/- Existence and use of a joint optimum. All vertices may change class,
   and each competing model has its own nonnegative scale. -/
@[expose] public def lossAt (φ : Sym2 V → ℝ) (col : V → Fin 3) (q : ℝ) :=
  block univ univ (fun u v => fitPair C φ u v (q*model col u v))/2

omit [DecidableEq V] in
private lemma loss_cont (φ : Sym2 V → ℝ) (col : V → Fin 3) :
    Continuous (lossAt C φ col) := by
  unfold lossAt block
  apply Continuous.div_const
  apply continuous_finsetSum
  intro u _
  apply continuous_finsetSum
  intro v _
  by_cases h : C.graph.Adj u v <;> simp only [fitPair,h,↓reduceIte] <;> fun_prop

omit [DecidableEq V] in
private lemma loss_clip (φ : Sym2 V → ℝ) (col : V → Fin 3) {M q : ℝ}
    (h : ∀ u v, |φ s(u,v)| ≤ M) (hq : M ≤ q) :
    lossAt C φ col M ≤ lossAt C φ col q := by
  unfold lossAt
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply block_mono
  intro u v
  unfold fitPair
  split
  · obtain ⟨hl,hr⟩ := abs_le.mp (h u v)
    unfold model
    split
    · rw [abs_of_nonpos (by linarith : φ s(u,v)-M*2 ≤ 0),
        abs_of_nonpos (by linarith : φ s(u,v)-q*2 ≤ 0)]
      linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ φ s(u,v)-M*(-1)),
        abs_of_nonneg (by linarith : 0 ≤ φ s(u,v)-q*(-1))]
    linarith
  exact le_rfl

/-- A strictly better fit than scale zero ensures a positive optimum,
    even though the admissible positive scales form a noncompact set. -/
public theorem optimal_model (φ : Sym2 V → ℝ) (start : V → Fin 3)
    (hstart : lossAt C φ start 1 < lossAt C φ start 0) :
    ∃ (col : V → Fin 3) (q : ℝ), 0 < q ∧
      ∀ (j : V → Fin 3) (b : ℝ), 0 ≤ b → lossAt C φ col q ≤ lossAt C φ j b := by
  let M := ∑ u : V, ∑ v : V, |φ s(u,v)|
  have hm : 0 ≤ M := by unfold M; positivity
  have bound (u v : V) : |φ s(u,v)| ≤ M := by
    have h : |φ s(u,v)| ≤ ∑ w : V, |φ s(u,w)| :=
      single_le_sum (f := fun w => |φ s(u,w)|) (fun _ _ => abs_nonneg _) (mem_univ v)
    exact h.trans (single_le_sum (f := fun a => ∑ w : V, |φ s(a,w)|)
      (fun _ _ => by positivity) (mem_univ u))
  have opt (j : V → Fin 3) : ∃ q : ℝ, 0 ≤ q ∧
      ∀ b, 0 ≤ b → lossAt C φ j q ≤ lossAt C φ j b := by
    obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hm)
      (loss_cont C φ j).continuousOn
    refine ⟨q,hq.1,fun b hb => ?_⟩
    rcases le_total b M with h|h
    · exact hmin ⟨hb,h⟩
    exact (hmin (show M ∈ Set.Icc (0:ℝ) M from ⟨hm,le_rfl⟩)).trans (loss_clip C φ j bound h)
  choose q hq hopt using opt
  obtain ⟨col,_,hcol⟩ := exists_min_image (univ : Finset (V → Fin 3))
    (fun j => lossAt C φ j (q j)) univ_nonempty
  have hbest (j : V → Fin 3) (b : ℝ) (hb : 0 ≤ b) :
      lossAt C φ col (q col) ≤ lossAt C φ j b :=
    (hcol j (mem_univ _)).trans (hopt j b hb)
  refine ⟨col,q col,lt_of_le_of_ne (hq col) ?_,hbest⟩
  intro he
  have h := (hbest start 1 zero_le_one).trans_lt hstart
  rw [← he] at h
  simp only [lossAt,zero_mul] at h
  exact (lt_irrefl _ h)

omit [DecidableEq V] in
private lemma normal_pair (φ : Sym2 V → ℝ) (col : V → Fin 3) {q : ℝ} (hq : 0 < q)
    (b : ℝ) :
    lossAt C (fun e => φ e/q) col b = lossAt C φ col (q*b)/q := by
  have pt (u v : V) : fitPair C (fun e => φ e/q) u v (b*model col u v) =
      fitPair C φ u v (q*b*model col u v)/q := by
    unfold fitPair
    split
    · rw [show φ s(u,v)/q-b*model col u v = (φ s(u,v)-q*b*model col u v)/q by
        field_simp,abs_div,abs_of_pos hq]
    rw [zero_div]
  unfold lossAt block
  simp only [pt,← sum_div]
  rw [div_right_comm]

public theorem normalized_model (φ : Sym2 V → ℝ) (start : V → Fin 3)
    (hstart : lossAt C φ start 1 < lossAt C φ start 0) :
    ∃ (col : V → Fin 3) (q : ℝ), 0 < q ∧ ∀ (j : V → Fin 3) (b : ℝ), 0 ≤ b →
      lossAt C (fun e => φ e/q) col 1 ≤ lossAt C (fun e => φ e/q) j b := by
  obtain ⟨col,q,hq,hbest⟩ := optimal_model C φ start hstart
  refine ⟨col,q,hq,fun j b hb => ?_⟩
  rw [normal_pair C φ col hq,normal_pair C φ j hq,mul_one]
  exact div_le_div_of_nonneg_right (hbest j _ (mul_nonneg hq.le hb)) hq.le

omit [Fintype V] [DecidableEq V] in
private lemma transposed {g : V → V → ℝ} (hg : ∀ u v, g u v = g v u)
    (U W : Finset V) : block U W g = block W U g := by
  unfold block
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => hg u v

omit [Fintype V] in
private lemma split_rows {U W : Finset V} (h : Disjoint U W)
    (T : Finset V) (g : V → V → ℝ) :
    block (U ∪ W) T g = block U T g + block W T g := sum_union h

omit [Fintype V] in
private lemma split_square {g : V → V → ℝ} (hg : ∀ u v, g u v = g v u)
    {U W : Finset V} (h : Disjoint U W) :
    block (U ∪ W) (U ∪ W) g = block U U g + block W W g + 2*block W U g := by
  rw [split_rows h,transposed hg U (U ∪ W),transposed hg W (U ∪ W),
    split_rows h,split_rows h,transposed hg U W]
  ring

omit [Fintype V] [DecidableEq V] in
private lemma fit_symm (φ : Sym2 V → ℝ) (j : V → Fin 3) (q : ℝ) (u v : V) :
    fitPair C φ u v (q*model j u v) = fitPair C φ v u (q*model j v u) := by
  unfold fitPair model
  rw [C.graph.adj_comm,show s(u,v)=s(v,u) from Sym2.eq_swap]
  by_cases h : j u = j v
  · simp [h]
  simp [h,Ne.symm h]

omit [Fintype V] in
private lemma core_trial (φ : Sym2 V → ℝ) (col j : V → Fin 3)
    {A B D : Finset V} (ca : labelled col A 0) (cb : labelled col B 1) (cd : labelled col D 2)
    (hab : Disjoint A B) (hd : Disjoint (A ∪ B) D)
    (hj : ∀ u ∈ A ∪ B ∪ D, j u = col u) (q : ℝ) :
    block (A ∪ B ∪ D) (A ∪ B ∪ D) (fun u v => fitPair C φ u v ((1-q)*model j u v))/2 ≤
      coreLoss A B D (changeOn C φ col) q := by
  let R := A ∪ B ∪ D
  let g (u v : V) := fitPair C φ u v ((1-q)*model j u v)
  have cmp {U W : Finset V} (a : U ⊆ R) (b : W ⊆ R) {k : ℝ}
      (hk : ∀ u ∈ U, ∀ v ∈ W, model col u v = k) :
      block U W g ≤ block U W (fun u v => |changeOn C φ col u v- -k*q|) := by
    unfold block
    refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
    have e : model j u v = model col u v := by unfold model; rw [hj u (a hu),hj v (b hv)]
    change g u v ≤ |changeOn C φ col u v- -k*q|
    unfold g fitPair changeOn
    rw [e,hk u hu v hv]
    split
    · rw [show φ s(u,v)-(1-q)*k = φ s(u,v)-k- -k*q by ring]
    exact abs_nonneg _
  have a : A ⊆ R := fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inl h)))
  have b : B ⊆ R := fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inr h)))
  have c : D ⊆ R := fun _ h => mem_union.mpr (.inr h)
  have aa := cmp a a (k := 2) (fun u hu v hv => by simp [model,ca u hu,ca v hv])
  have bb := cmp b b (k := 2) (fun u hu v hv => by simp [model,cb u hu,cb v hv])
  have dd := cmp c c (k := 2) (fun u hu v hv => by simp [model,cd u hu,cd v hv])
  have ab := cmp a b (k := -1) (fun u hu v hv => by simp [model,ca u hu,cb v hv])
  have bd := cmp b c (k := -1) (fun u hu v hv => by simp [model,cb u hu,cd v hv])
  have da := cmp c a (k := -1) (fun u hu v hv => by simp [model,cd u hu,ca v hv])
  simp only [neg_neg,one_mul] at ab bd da
  have hs : ∀ u v, g u v = g v u := fit_symm C φ j (1-q)
  change block (A ∪ B ∪ D) (A ∪ B ∪ D) g / 2 ≤ _
  rw [split_square hs hd,split_square hs hab,transposed hs B A,transposed hs D (A ∪ B),
    split_rows hab,transposed hs A D]
  unfold coreLoss across diagonalBlocks
  linarith only [aa,bb,dd,ab,bd,da]

/-- An ordinary minimum over all colorings and positive scales implies
    the trial inequality, with no assumption on missing core pairs. -/
public theorem trial_of_minimum (φ : Sym2 V → ℝ) (col : V → Fin 3)
    {A B D S : Finset V} (ca : labelled col A 0) (cb : labelled col B 1) (cd : labelled col D 2)
    (hab : Disjoint A B) (hd : Disjoint (A ∪ B) D) (hs : Disjoint (A ∪ B ∪ D) S)
    (hc : A ∪ B ∪ D ∪ S = univ)
    (hmin : ∀ (j : V → Fin 3) (b : ℝ), 0 ≤ b → lossAt C φ col 1 ≤ lossAt C φ j b)
    (i : V → Fin 3) (q : ℝ) (hq : q < 1) :
    C.order*lossAt C φ col 1 ≤ C.order*trial C φ col A B D (A ∪ B ∪ D) S
      (changeOn C φ col) i q := by
  let R := A ∪ B ∪ D
  let j (u : V) := if u ∈ S then i u else col u
  let g (u v : V) := fitPair C φ u v ((1-q)*model j u v)
  have jr (u : V) (hu : u ∈ R) : j u = col u :=
    ite_eq_right (fun h => disjoint_left.mp hs hu h)
  have js (u : V) (hu : u ∈ S) : j u = i u := ite_eq_left hu
  have h1 : block R R g/2 ≤ coreLoss A B D (changeOn C φ col) q :=
    core_trial C φ col j ca cb cd hab hd jr q
  have h2 : block S R g = ∑ z ∈ S, fitRow C φ col R z (i z) q := by
    refine sum_congr rfl fun z hz => sum_congr rfl fun v hv => ?_
    unfold g model profile cell
    rw [js z hz,jr v hv]
    by_cases h : i z = col v
    · norm_num [h]
    norm_num [h,Ne.symm h]
  have h3 : block S S g = block S S (fun u v => fitPair C φ u v ((1-q)*model i u v)) := by
    apply block_eq_on
    intro u hu v hv
    unfold g model
    rw [js u hu,js v hv]
  apply mul_le_mul_of_nonneg_left _ C.order_nonneg
  refine (hmin j (1-q) (sub_nonneg.mpr hq.le)).trans ?_
  have h4 := split_square (g := g) (fit_symm C φ j (1-q)) hs
  rw [hc] at h4
  change block univ univ g / 2 ≤ _
  unfold trial
  unfold R at h1 h2
  linarith only [h1,h2,h3,h4]

/- Uniform estimates for all centers. The hypotheses below are tests on
   retained sets, row errors and cardinalities only. -/
@[expose] public def crossSize (A B D : Finset V) :=
  sizeR A*sizeR B+sizeR B*sizeR D+sizeR D*sizeR A

@[expose] public def retainedRows (x y : ℝ) (φ : Sym2 V → ℝ) (col : V → Fin 3)
    (A B D R S : Finset V) (p δ r : ℝ) : Prop :=
  ∀ z ∈ S, ∃ (U W T I J : Finset V),
    U ⊆ A ∧ W ⊆ B ∧ T ⊆ D ∧ I = U ∪ W ∪ T ∧ Disjoint I J ∧
    I ∪ J = R.filter (C.graph.Adj z) ∧
    1 ≤ p*(sizeR (I ∪ J)-(2*x+y)*C.order) ∧
    (∀ u ∈ I ∪ J, p*(∑ v ∈ I ∪ J, priceError C φ col u v) ≤ 1) ∧
    |p*sizeR I-3| ≤ r ∧ p*sizeR J ≤ r ∧
    p*sizeR U ≤ 1+r ∧ p*sizeR W ≤ 1+r ∧ p*sizeR T ≤ 1+r ∧
    (∀ i, 1-3*r ≤ p*∑ v ∈ I, cell col i v) ∧
    (∀ u ∈ I, p*sizeR (I.filter fun v => col u = col v) ≤ 1+r) ∧
    (∀ u ∈ I, 2-r ≤ p*((1-2*x-y)*C.order - (C.order-sizeR I) -
      (∑ v ∈ I, priceError C φ col u v)/δ)) ∧
    4*((1+r)^2-1)+p^2*across U W T (priceError C φ col)/δ ≤ 50*r ∧
    p^2*(crossSize A B D-crossSize U W T) ≤ 10*r

omit [Fintype V] [DecidableEq V] in
private lemma row_errors {a r δ m j l : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hu : r ≤ 1/32) (hd : 0 ≤ δ) (hδ : δ ≤ r)
    (hm : |m-3| ≤ r) (hj : j ≤ r) (hl : l ≤ 10*r) :
    m*δ+5/2*(50*r*(1+a))+j*(3+3*a)+3/2*l ≤ 150*r*(1+a) ∧
    112*(50*r*(1+a))+113*m*δ+j*(2+113*(3+3*a)) ≤ 112*(150*r*(1+a)) := by
  have h : m*δ ≤ 4*r := by
    linarith only [hδ,mul_le_mul_of_nonneg_right (show m ≤ 4 by linarith [(abs_le.mp hm).2]) hd]
  constructor <;> linarith only [h,hr,hj,hl,mul_nonneg hr ha,mul_le_mul_of_nonneg_right hj ha]

omit [Fintype V] [DecidableEq V] in
private lemma denormalize {n p r w a d F : ℝ} (h : n*p = 3)
    (h1 : 3/2*(p^2*F-2) ≤ p*w+150*r*(1+p*a/3))
    (h2 : p*d ≤ 112*(p*w+150*r*(1+p*a/3))) :
    3/2*(9*F-2*n^2) ≤ 3*n*w+150*r*(n^2+n*a) ∧
      3*n*d ≤ 112*(3*n*w+150*r*(n^2+n*a)) := by
  have e : n^2*(p*w+150*r*(1+p*a/3)) = 3*n*w+150*r*(n^2+n*a) := by
    linear_combination (n*w+50*r*n*a)*h
  have e1 : n^2*(3/2*(p^2*F-2)) = 3/2*(9*F-2*n^2) := by
    linear_combination (3/2*F*(n*p+3))*h
  have e2 : n^2*(p*d) = 3*n*d := by linear_combination (n*d)*h
  rw [← e,← e1,← e2]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg n),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg n)]

public theorem uniform_stars {x y : ℝ} (hd : C.Dense x y)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {col : V → Fin 3}
    {A B D R S : Finset V}
    (ca : labelled col A 0) (cb : labelled col B 1) (cd : labelled col D 2)
    {p δ r : ℝ} (hp : 0 ≤ p) (hn : C.order*p = 3)
    (hδ : 0 < δ) (hδr : δ ≤ r) (hu : r ≤ 1/32)
    (h : retainedRows C x y φ col A B D R S p δ r) :
    localStars C φ col A B D R S (150*r) := by
  intro z hz
  obtain ⟨U,W,T,I,J,u,w,t,he,hj,hf,hs,hw,hm,hj',ha,hb,hc,hl,hcl,hrow,hcost,hlost⟩ := h z hz
  have hr := hδ.le.trans hδr
  let a := p*armNorm C φ R z/3
  have h0 : 0 ≤ a := by unfold a armNorm; positivity
  let M := 3+3*a
  let e := 50*r*(1+a)
  have he0 : 50*r ≤ e := by unfold e; linarith [mul_nonneg hr h0]
  have hadj (v : V) (hv : v ∈ I ∪ J) : C.graph.Adj z v := by
    rw [hf] at hv
    exact (mem_filter.mp hv).2
  have hi (v : V) (hv : v ∈ I) := hadj v (mem_union.mpr (.inl hv))
  have heq : (∑ v ∈ I ∪ J, |φ s(z,v)|) = armNorm C φ R z := by
    rw [hf,sum_filter]
    unfold armNorm price
    exact sum_congr rfl fun v _ => by split <;> simp
  have neg (v : V) (hv : v ∈ I ∪ J) : -φ s(z,v) ≤ M := by
    have b := negative_arm C hd hφ col (hadj v hv) (I ∪ J) hp hs
    rw [sum_add_distrib,heq] at b
    unfold M a
    linarith only [b,hw v hv]
  have negJ (v : V) (hv : v ∈ J) := neg v (mem_union.mpr (.inr hv))
  have hm0 : 0 ≤ M := by unfold M; positivity
  have negI (v : V) (hv : v ∈ I) : -arm φ δ z v ≤ M := by
    unfold arm
    linarith only [neg v (mem_union.mpr (.inl hv)),hδ]
  have hne : I.Nonempty := by
    by_contra! hI
    rw [hI] at hm
    simp [sizeR] at hm
    linarith
  have hmax : r*(7+10*M) ≤ e := by unfold M e; linarith [mul_nonneg hr h0]
  have h1 := star_cost C hd hφ hδ col z U W T
    (fun v hv j hj => by rw [ca v (u hv),cb j (w hj)]; decide)
    (fun v hv j hj => by rw [cb v (w hv),cd j (t hj)]; decide)
    (fun v hv j hj => by rw [cd v (t hv),ca j (u hj)]; decide)
    hp hr (show r ≤ e by linarith) ha hb hc (hcost.trans he0)
    I he hne hi hm hcl hrow (by
      intro v hv
      have hM : max 0 (-1-arm φ δ z v) ≤ M := max_le hm0 (by linarith [negI v hv])
      linarith only [hr,hmax,mul_le_mul_of_nonneg_left (negI v hv) hr,
        mul_le_mul_of_nonneg_left hM hr])
  have h2 := star_stability C hd hφ hδ col z I hne hi hp hr hu hm hl hcl hrow
    (ε := e) (by
      intro v hv
      have hM := max_le hm0 (negI v hv)
      linarith only [hmax,mul_le_mul_of_nonneg_left hM hr])
  have h3 := restore_cost φ z (fun v j => incident C v j z)
    (fun v j => by unfold incident; split <;> norm_num) u w t I J hj hp negJ
    (ε := p*sizeR I*δ+5/2*e) (by linarith only [h1])
  obtain ⟨i,h4⟩ := restore_profile φ col z I J hj hp hδ.le hm0 negJ h2
  have ps : (∑ v ∈ I ∪ J, φ s(z,v)) = ∑ v ∈ R, price C φ z v := by
    rw [hf,sum_filter]
    rfl
  have ds : (∑ v ∈ I ∪ J, |φ s(z,v)-profile col i v|) = fitRow C φ col R z i 0 := by
    rw [hf,sum_filter]
    simp only [fitRow,fitPair,sub_zero,one_mul]
  rw [ps] at h3
  rw [ds,ps] at h4
  obtain ⟨e1,e2⟩ := row_errors h0 hr hu hδ.le hδr hm hj' hlost
  unfold crossSize at e1
  unfold M e at h3 h4
  refine ⟨i,?_⟩
  dsimp only
  apply denormalize hn
  · change _ ≤ _ + 150*r*(1+a)
    linarith only [h3,e1]
  · change _ ≤ 112*(_ + 150*r*(1+a))
    linarith only [h4,e2]

omit [DecidableEq V] in
private lemma loss_nonneg (φ : Sym2 V → ℝ) (col : V → Fin 3) :
    0 ≤ lossAt C φ col 1 := by
  unfold lossAt block
  apply div_nonneg _ (by norm_num)
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
  change 0 ≤ fitPair C φ u v (1*model col u v)
  unfold fitPair
  split <;> positivity

omit [DecidableEq V] in
private lemma error_sum (φ : Sym2 V → ℝ) (col : V → Fin 3) (A B : Finset V) :
    block A B (priceError C φ col) ≤ 2*lossAt C φ col 1 := by
  have nn (u v : V) : 0 ≤ priceError C φ col u v := by unfold priceError; split <;> positivity
  have h : block A B (priceError C φ col) ≤ block univ univ (priceError C φ col) := by
    have hw (u : V) : (∑ v ∈ B, priceError C φ col u v) ≤ ∑ v : V, priceError C φ col u v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => nn u v
    exact (sum_le_sum (s := A) fun u _ => hw u).trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun u _ _ => sum_nonneg fun v _ => nn u v))
  unfold lossAt fitPair
  simp only [one_mul]
  unfold priceError at h ⊢
  linarith only [h]

omit [DecidableEq V] in
public theorem arm_budget (φ : Sym2 V → ℝ) (col : V → Fin 3) (R S : Finset V) :
    (∑ z ∈ S, armNorm C φ R z) ≤ 2*sizeR S*C.order+2*lossAt C φ col 1 := by
  have pt (u v : V) : |price C φ u v| ≤ 2+priceError C φ col u v := by
    unfold price priceError
    split
    · have h := triangle_three (φ s(u,v)) (model col u v) 0
      rw [sub_zero,sub_zero] at h
      have hm : |model col u v| ≤ 2 := by unfold model; split <;> norm_num
      linarith only [h,hm]
    norm_num
  have h := block_mono S R pt
  have hh := error_sum C φ col S R
  unfold block at h hh
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have hr : sizeR R ≤ C.order := Nat.cast_le.mpr (card_le_univ R)
  have hs : 0 ≤ sizeR S := Nat.cast_nonneg _
  unfold sizeR at hr hs ⊢
  unfold armNorm
  linarith only [h,hh,mul_le_mul_of_nonneg_left hr hs]

omit [DecidableEq V] in
private lemma clipped_mean (φ : Sym2 V → ℝ) (col : V → Fin 3)
    {A B : Finset V} (hn : 0 < C.order) (ha : C.order/4 ≤ sizeR A)
    (hb : C.order/4 ≤ sizeR B) {t : ℝ} (ht : 0 ≤ t) :
    C.order^2*|meanPair A B (capped C φ col t)| ≤ 32*lossAt C φ col 1 ∧
    meanPair A B (capped C φ col t) ≤ t := by
  have na := lt_of_lt_of_le (by positivity : (0:ℝ)<C.order/4) ha
  have nb := lt_of_lt_of_le (by positivity : (0:ℝ)<C.order/4) hb
  have a : A.Nonempty := card_pos.mp (Nat.cast_pos.mp na)
  have b : B.Nonempty := card_pos.mp (Nat.cast_pos.mp nb)
  let f := capped C φ col t
  have h1 (u v : V) : |f u v| ≤ priceError C φ col u v := by
    unfold f capped changeOn priceError
    split
    · exact abs_le.mpr ⟨le_min (by linarith [abs_nonneg (φ s(u,v)-model col u v)])
        (neg_abs_le _),(min_le_right _ _).trans (le_abs_self _)⟩
    rw [min_eq_right ht,abs_zero]
  have h2 : |meanPair A B f| ≤ meanPair A B (priceError C φ col) :=
    (av_abs _ _).trans (av_le fun u _ => (av_abs _ _).trans (av_le fun v _ => h1 u v))
  have h := error_sum C φ col A B
  rw [pair_total a b] at h
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg na.le nb.le)
  have h4 := mul_le_mul ha hb (by positivity) na.le
  constructor
  · change C.order^2 * |meanPair A B f| ≤ _
    linarith only [h,h3,mul_le_mul_of_nonneg_right h4 (abs_nonneg (meanPair A B f))]
  · have h5 := av_le (A := A) fun u _ => av_le (A := B) fun v _ =>
      (show f u v ≤ t from min_le_left _ _)
    simp only [av_const a,av_const b] at h5
    exact h5

/- A finite common error envelope. The parameter q is in units of
   unordered pair counts. No limit or choice of a subsequence is used. -/
omit [Fintype V] [DecidableEq V] in
private lemma geometry_budget {n x s T q ρ : ℝ} (hn : 0 < n) (hx : 0 ≤ x)
    (ht : 0 ≤ T) (hρ : 0 ≤ ρ) (hq : 0 ≤ q)
    (h1 : x*n^2 ≤ q) (h2 : s ≤ ρ*n) (h3 : s^2 ≤ ρ*q)
    (h4 : T ≤ 6*q) (h5 : q ≤ ρ*n^2) :
    let R := s+32*T/n
    36*n*R^2+27*R*T+18*s*x*n^2 ≤ 3000000*ρ*n*q := by
  let k := 32*T/n
  have hk : 0 ≤ k := by unfold k; positivity
  have e : k*n = 32*T := div_mul_cancel₀ _ hn.ne'
  have ha : k ≤ 192*ρ*n := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [e,h4,h5]
  have hb : n*k^2 ≤ 36864*ρ*n*q := by
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hk hn.le),
      congrArg (fun b => ρ*n*b) e,mul_le_mul_of_nonneg_left h4 (mul_nonneg hρ hn.le)]
  have hc := mul_le_mul (add_le_add h2 ha) h4 ht (by positivity)
  have hd := mul_le_mul h2 h1 (mul_nonneg hx (sq_nonneg n)) (mul_nonneg hρ hn.le)
  change 36*n*(s+k)^2+27*(s+k)*T+18*s*x*n^2 ≤ _
  linarith only [hb,hc,hd,mul_le_mul_of_nonneg_left h3 hn.le,
    mul_nonneg hn.le (sq_nonneg (s-k)),mul_nonneg (mul_nonneg hρ hn.le) hq]

omit [Fintype V] [DecidableEq V] in
private lemma comparison_budget {n s m b q ρ : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s)
    (hρ : 0 ≤ ρ) (hq : 0 ≤ q) (hm : m ≤ n) (hb : n^2*|b| ≤ 32*q)
    (h2 : s ≤ ρ*n) (h3 : s^2 ≤ ρ*q) (h4 : s ≤ n) :
    n*(2*|b| *s*m+(1+|b|)*s^2) ≤ 3000000*ρ*n*q := by
  have h := mul_le_mul h2 hb (mul_nonneg (sq_nonneg n) (abs_nonneg b)) (mul_nonneg hρ hn)
  linarith only [h,mul_le_mul_of_nonneg_left h3 hn,
    mul_le_mul_of_nonneg_left hm (show 0 ≤ n*|b| *s by positivity),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ n*|b| *s by positivity),
    mul_nonneg (mul_nonneg hρ hn) hq]

omit [Fintype V] [DecidableEq V] in
private lemma integrated_budget {n s a r q ρ : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hq : 0 ≤ q)
    (h2 : s ≤ ρ*n) (h3 : s^2 ≤ ρ*q) (h4 : r ≤ ρ)
    (h5 : r*s*n ≤ ρ*q) (ha : a ≤ 2*s*n+2*q) :
    12*s*a ≤ 3000000*ρ*n*q ∧
    150*r*(s*n^2+n*a) ≤ 3000000*ρ*n*q := by
  constructor <;> linarith only [mul_le_mul_of_nonneg_left ha hs,
    mul_le_mul_of_nonneg_left ha (mul_nonneg hr hn),
    mul_le_mul_of_nonneg_right h2 hq,mul_le_mul_of_nonneg_left h3 hn,
    mul_le_mul_of_nonneg_right h4 (mul_nonneg hn hq),
    mul_le_mul_of_nonneg_left h5 hn,mul_nonneg (mul_nonneg hρ hn) hq]

private lemma gap_bound {x y : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x) (A B : Finset V) :
    block A B (gap C) ≤ x*C.order^2 := by
  have row (z : V) : (∑ u ∈ A, gap C u z) ≤ x*C.order := by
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
  have h := sum_le_sum (s := B) fun z _ => row z
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  have hb : (B.card : ℝ) ≤ C.order := Nat.cast_le.mpr (card_le_univ _)
  unfold block
  linarith only [h,mul_le_mul_of_nonneg_right hb (mul_nonneg hx C.order_nonneg)]

private lemma pair_share {x y : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x)
    (φ : Sym2 V → ℝ) {col : V → Fin 3} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
  {U W : Finset V} {i j : Fin 3} (a : labelled col U i) (b : labelled col W j)
      (ne : i ≠ j) :
      0 ≤ block U W (share C φ t) ∧
      block U W (share C φ t) ≤ x*C.order^2+2*lossAt C φ col 1 := by
    have den : 1 ≤ 3-3*t := by linarith
    have pt (u : V) (hu : u ∈ U) (v : V) (hv : v ∈ W) :
        0 ≤ share C φ t u v ∧ share C φ t u v ≤ gap C u v+priceError C φ col u v := by
      have d0 : 0 < 3-3*t := by linarith
      by_cases hv' : C.graph.Adj u v
      · simp only [share,overrun,priceError,model,gap,hv',a u hu,b v hv,ne,↓reduceIte,zero_add]
        refine ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) d0.le), (min_le_right _ _).trans ?_⟩
        apply (div_le_iff₀ d0).mpr
        refine le_trans (b := |φ s(u,v)- -1|) (max_le (abs_nonneg _) ?_) ?_
        · linarith only [ht,le_abs_self (φ s(u,v)- -1)]
        exact le_mul_of_one_le_right (abs_nonneg _) den
      simp [share,gap,priceError,overrun,hv']
    constructor
    · exact sum_nonneg fun u hu => sum_nonneg fun v hv => (pt u hu v hv).1
    have k := sum_le_sum (s := U) fun u hu => sum_le_sum (s := W) fun v hv => (pt u hu v hv).2
    simp only [sum_add_distrib] at k
    exact k.trans (add_le_add (gap_bound C hd hx U W) (error_sum C φ col U W))

private lemma total_share {x y : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x)
    (φ : Sym2 V → ℝ) {col : V → Fin 3} {A B D : Finset V}
    (ca : labelled col A 0) (cb : labelled col B 1) (cd : labelled col D 2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    0 ≤ across A B D (share C φ t) ∧
    across A B D (share C φ t) ≤ 3*x*C.order^2+6*lossAt C φ col 1 := by
  obtain ⟨u,u'⟩ := pair_share C hd hx φ ht ht' ca cb (by decide)
  obtain ⟨v,v'⟩ := pair_share C hd hx φ ht ht' cb cd (by decide)
  obtain ⟨w,w'⟩ := pair_share C hd hx φ ht ht' cd ca (by decide)
  unfold across
  exact ⟨add_nonneg (add_nonneg u v) w,by linarith only [u',v',w']⟩

omit [DecidableEq V] in
private lemma center_cost (φ : Sym2 V → ℝ) (col : V → Fin 3) (A B D : Finset V)
    (hn : 0 < C.order) (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B)
    (hc : C.order/4 ≤ sizeR D) {t ρ : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hρ : 0 ≤ ρ) (hsize : ∀ U ∈ [A,B,D], ∀ W ∈ [A,B,D],
      |C.order^2/9-sizeR U*sizeR W| ≤ ρ*C.order^2) :
    let f := capped C φ col t
    center A B D f < 1 ∧ C.order^2 * |center A B D f| ≤ 32*lossAt C φ col 1 ∧
      imbalance C.order f A B D ≤ 144*ρ*lossAt C φ col 1 := by
  let f := capped C φ col t
  have l {U : Finset V} (hu : U ∈ [A,B,D]) : C.order/4 ≤ sizeR U := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl <;> assumption
  have pt (U : Finset V) (hu : U ∈ [A,B,D]) (W : Finset V) (hw : W ∈ [A,B,D]) :
      discrepancy C.order f U W ≤ 32*ρ*lossAt C φ col 1 := by
    have h := (clipped_mean C φ col hn (l hu) (l hw) ht).1
    unfold discrepancy f
    linarith only [mul_le_mul_of_nonneg_left h hρ,
      mul_le_mul_of_nonneg_right (hsize U hu W hw) (abs_nonneg (meanPair U W (capped C φ col t)))]
  have a : A ∈ [A,B,D] := by simp
  have b : B ∈ [A,B,D] := by simp
  have d : D ∈ [A,B,D] := by simp
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold center
    linarith only [ht',(clipped_mean C φ col hn ha hb ht).2,
      (clipped_mean C φ col hn hb hc ht).2,(clipped_mean C φ col hn hc ha ht).2]
  · unfold center
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
    have he (u v w : ℝ) : |u+v+w| ≤ |u|+|v|+|w| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith only [(clipped_mean C φ col hn ha hb ht).1,(clipped_mean C φ col hn hb hc ht).1,
      (clipped_mean C φ col hn hc ha ht).1,mul_le_mul_of_nonneg_left (he
        (meanPair A B (capped C φ col t)) (meanPair B D (capped C φ col t))
        (meanPair D A (capped C φ col t))) (sq_nonneg C.order)]
  · change imbalance C.order f A B D ≤ _
    unfold imbalance
    linarith only [pt A a A a,pt B b B b,pt D d D d,pt A a B b,pt B b D d,pt D d A a]

/-- O6-L5, finite version. q counts the total perturbation in pair units.
    The tests are on rows, mixed nonfaces, sizes and normalization. -/
public theorem finite_local {x y σ t δ r ρ η q : ℝ} (hd : C.Dense x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ σ) (hr : 4*x+3*y+σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (hn : 0 < C.order)
    (col : V → Fin 3) (A B D S : Finset V)
    (ca : labelled col A 0) (cb : labelled col B 1) (cd : labelled col D 2)
    (hab : Disjoint A B) (hd' : Disjoint (A ∪ B) D)
    (hsep : Disjoint (A ∪ B ∪ D) S) (hcov : (A ∪ B ∪ D) ∪ S = univ)
    (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B) (hc : C.order/4 ≤ sizeR D)
    (hmin : ∀ (j : V → Fin 3) (b : ℝ), 0 ≤ b → lossAt C φ col 1 ≤ lossAt C φ j b)
    (hq : q = x*C.order^2+lossAt C φ col 1+σ*C.order^2)
    (hη : 0 < η) (hu : η ≤ 1/8) (hsmall : 840000000*ρ ≤ η)
    (ht0 : 0 ≤ t) (ht : t ≤ ρ) (hδ : 0 < δ) (hδr : δ ≤ r) (hrρ : r ≤ ρ)
    (hsize : ∀ U ∈ [A,B,D], ∀ W ∈ [A,B,D], |C.order^2/9-sizeR U*sizeR W| ≤ ρ*C.order^2)
    (hq' : q ≤ ρ*C.order^2) (hS : sizeR S ≤ ρ*C.order)
    (hS2 : sizeR S^2 ≤ ρ*q) (hSr : r*sizeR S*C.order ≤ ρ*q)
    (hmiss : t*C.order^2*sixMiss (incident C) A B D ≤ ρ*q)
    (hlo : ∀ u ∈ A ∪ B ∪ D, ∀ v ∈ A ∪ B ∪ D, -(t/2) ≤ changeOn C φ col u v)
    (hrows : retainedRows C x y φ col A B D (A ∪ B ∪ D) S (3/C.order) δ r)
    (hden : 2*redMass C φ+edgeTotal C φ ≤ (2/3+η)*C.order^2) :
    (3/4-5*η)*σ*(2*redMass C φ+edgeTotal C φ) ≤ edgeTotal C φ := by
  let R := A ∪ B ∪ D
  have hr0 := hδ.le.trans hδr
  have hρ := hr0.trans hrρ
  have hu' : ρ ≤ 1/32 := by linarith only [hsmall,hu]
  have ht' : t < 1 := by linarith only [ht,hu']
  have hs0 : 0 ≤ sizeR S := Nat.cast_nonneg _
  have hsz : 6*sizeR S ≤ C.order := by
    linarith only [hS,hn,mul_le_mul_of_nonneg_right hu' hn.le]
  have hL := loss_nonneg C φ col
  have hxn := mul_nonneg hx (sq_nonneg C.order)
  have hsn := mul_nonneg hs (sq_nonneg C.order)
  have hq0 : 0 ≤ q := by linarith only [hq,hL,hxn,hsn]
  have hqL : lossAt C φ col 1 ≤ q := by linarith only [hq,hxn,hsn]
  have hqx : x*C.order^2 ≤ q := by linarith only [hq,hL,hsn]
  have hstar := uniform_stars C hd hφ ca cb cd (by positivity : 0 ≤ 3/C.order)
    (mul_div_cancel₀ _ hn.ne') hδ hδr (hrρ.trans hu') hrows
  have hsum := arm_budget C φ col R S
  obtain ⟨ss,sw⟩ := integrated_budget hn.le hs0 hr0 hρ hq0 hS hS2 hrρ hSr
    (hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hqL (by norm_num : (0:ℝ) ≤ 2))))
  obtain ⟨hscl,hb0,himb⟩ := center_cost C φ col A B D hn ha hb hc ht0 ht' hρ hsize
  obtain ⟨htnn,hT⟩ := total_share C hd hx φ ca cb cd ht0 (by linarith only [ht,hu'])
  have hT6 : across A B D (share C φ t) ≤ 6*q := by linarith only [hT,hq,hxn,hsn]
  have hε : 0 ≤ 3000000*ρ*C.order*q := by positivity
  refine tripartite_ratio C hd hx hy hs hr hφ ht0 ht' hn col A B D S ca cb cd hab hd'
    hsep hcov ha hb hc hsz hlo hε hη hu hscl (trial_of_minimum C φ col ca cb cd hab hd'
      hsep hcov hmin) hstar ?_ ss sw ?_ ?_ ?_ ?_ hden
  · have ha1 := himb.trans (mul_le_mul_of_nonneg_left hqL (show 0 ≤ 144*ρ by positivity))
    linarith only [mul_le_mul_of_nonneg_left ha1 hn.le,mul_le_mul_of_nonneg_left hmiss hn.le,hε]
  · apply comparison_budget hn.le hs0 hρ hq0 (Nat.cast_le.mpr (card_le_univ _))
      (hb0.trans (mul_le_mul_of_nonneg_left hqL (by norm_num))) hS hS2
    exact Nat.cast_le.mpr (card_le_univ _)
  · exact geometry_budget hn hx htnn hρ hq0 hqx hS hS2 hT6 hq'
  · linarith only [mul_le_mul_of_nonneg_left (mul_le_mul ht hT6 htnn hρ) hn.le,hε]
  · have he : x*C.order^3+C.order*lossAt C φ col 1+σ*C.order^3 = C.order*q := by rw [hq]; ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hsmall (mul_nonneg hn.le hq0)]

/- Deterministic row selection. A single cut on the core rows works
   simultaneously for every center. -/
omit [DecidableEq V] in
private lemma sr_le (U : Finset V) : sizeR U ≤ C.order := Nat.cast_le.mpr (card_le_univ _)

omit [Fintype V] [DecidableEq V] in
private lemma sr_mono {U W : Finset V} (h : U ⊆ W) : sizeR U ≤ sizeR W :=
  Nat.cast_le.mpr (card_le_card h)

omit [Fintype V] [DecidableEq V] in
private lemma smaller_row (φ : Sym2 V → ℝ) (col : V → Fin 3)
    {U W : Finset V} (h : U ⊆ W) (u : V) :
    (∑ v ∈ U, priceError C φ col u v) ≤ ∑ v ∈ W, priceError C φ col u v :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by unfold priceError; split <;> positivity)

private lemma filtered_size {x y : ℝ} (hd : C.Dense x y)
    (φ : Sym2 V → ℝ) (col : V → Fin 3) (R : Finset V)
    {p δ r : ℝ} (hp : 0 < p) (hn : C.order*p = 3)
    (hδ : 0 < δ) (hr : 0 < r) (hx : 3*x ≤ r/12)
    (hl : 2*p^2*lossAt C φ col 1 ≤ δ*r^2/48) (z : V) (U : Finset V) :
    p*sizeR U-r/6 ≤ p*sizeR (U.filter fun u =>
      C.graph.Adj z u ∧ p*(∑ v ∈ R, priceError C φ col u v) ≤ δ*r/4) := by
  let row (u : V) := ∑ v ∈ R, priceError C φ col u v
  let B := U.filter fun u => ¬p*row u ≤ δ*r/4
  let I := U.filter fun u => C.graph.Adj z u ∧ p*row u ≤ δ*r/4
  have hb (u : V) (hu : u ∈ B) : δ*r/4 ≤ p*row u := le_of_not_ge (mem_filter.mp hu).2
  have h1 := sum_le_sum (s := B) hb
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h1
  change sizeR B*(δ*r/4) ≤ p*block B R (priceError C φ col) at h1
  have hb' : p*sizeR B ≤ r/12 := by
    apply le_of_mul_le_mul_left _ (show 0 < δ*r by positivity)
    linarith only [mul_le_mul_of_nonneg_left h1 hp.le,
      mul_le_mul_of_nonneg_left (error_sum C φ col B R) (sq_nonneg p),hl]
  have cut : U ∩ C.nbrs z ⊆ I ∪ B := by
    intro u hu
    obtain ⟨a,b⟩ := mem_inter.mp hu
    by_cases h : p*row u ≤ δ*r/4
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨a,C.mem_nbrs.mp b,h⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨a,h⟩))
  have hu : sizeR (I ∪ B) ≤ sizeR I+sizeR B := by
    unfold sizeR
    exact_mod_cast card_union_le I B
  have h2 : sizeR U+C.degree z-C.order ≤ sizeR (U ∩ C.nbrs z) :=
    card_inter_lower U (C.nbrs z)
  have h3 : sizeR U-x*C.order ≤ sizeR I+sizeR B := by
    linarith only [h2,hd.degree z,(sr_mono cut).trans hu]
  change _ ≤ p*sizeR I
  linarith only [hb',hx,mul_le_mul_of_nonneg_left h3 hp.le,congrArg (fun b => x*b) hn]

omit [Fintype V] [DecidableEq V] in
private lemma cross_loss {a b d u v w p r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/32)
    (ha : p*a ≤ 1+r/4) (hb : p*b ≤ 1+r/4) (hd : p*d ≤ 1+r/4)
    (na : 0 ≤ p*a) (nb : 0 ≤ p*b) (nd : 0 ≤ p*d)
    (i : 1-r/2 ≤ p*u) (j : 1-r/2 ≤ p*v) (k : 1-r/2 ≤ p*w) :
    p^2*(a*b+b*d+d*a-(u*v+v*w+w*u)) ≤ 10*r := by
  have h : 0 ≤ 1-r/2 := by linarith
  have h' : 0 ≤ 1+r/4 := by linarith
  linarith only [hr,sq_nonneg r,mul_le_mul ha hb nb h',mul_le_mul hb hd nd h',
    mul_le_mul hd ha na h',mul_le_mul i j h (h.trans i),
    mul_le_mul j k h (h.trans j),mul_le_mul k i h (h.trans k)]

/-- The same threshold δr/4 is applied to each row, before looking at
    the center. No bound on a positive exceptional price is needed. -/
public theorem select_rows {x y : ℝ} (hd : C.Dense x y)
    (φ : Sym2 V → ℝ) {col : V → Fin 3} {A B D S : Finset V}
    (ca : labelled col A 0) (cb : labelled col B 1) (cd : labelled col D 2)
    (hsep : Disjoint (A ∪ B ∪ D) S) (hcov : (A ∪ B ∪ D) ∪ S = univ)
    {p δ r : ℝ} (hp : 0 < p) (hn : C.order*p = 3)
    (hδ : 0 < δ) (hr : 0 < r) (hu : r ≤ 1/32)
    (hx : 3*x ≤ r/12) (hxy : 3*(2*x+y) ≤ 1+r/4)
    (hl : 2*p^2*lossAt C φ col 1 ≤ δ*r^2/48)
    (hs : p*sizeR S ≤ r/12)
    (ha : |p*sizeR A-1| ≤ r/4) (hb : |p*sizeR B-1| ≤ r/4) (hc : |p*sizeR D-1| ≤ r/4)
    (hrow : ∀ u ∈ A ∪ B ∪ D, p*(∑ v ∈ A ∪ B ∪ D, priceError C φ col u v) ≤ 1) :
    retainedRows C x y φ col A B D (A ∪ B ∪ D) S p δ r := by
  intro z _
  let R := A ∪ B ∪ D
  let P (u : V) := C.graph.Adj z u ∧ p*(∑ v ∈ R, priceError C φ col u v) ≤ δ*r/4
  let I := R.filter P
  let N := R.filter (C.graph.Adj z)
  let J := N \ I
  have sub : I ⊆ N := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1⟩
  have hj : Disjoint I J := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have eq : I ∪ J = N := union_sdiff_of_subset sub
  have hi : I ⊆ R := filter_subset _ _
  have hjr : I ∪ J ⊆ R := by rw [eq]; exact filter_subset _ _
  have size (K : Finset V) : p*sizeR K-r/6 ≤ p*sizeR (K.filter P) :=
    filtered_size C hd φ col R hp hn hδ hr hx hl z K
  have sz (K : Finset V) : p*sizeR K ≤ 3 := by
    linarith only [hn,mul_le_mul_of_nonneg_left (sr_le C K) hp.le]
  have tot : sizeR R+sizeR S=C.order := by
    have e := congrArg Finset.card hcov
    rw [card_union_of_disjoint hsep,card_univ] at e
    unfold R sizeR Complex.order
    exact_mod_cast e
  have lo : 3-r/4 ≤ p*sizeR I := by
    have h : p*sizeR R-r/6 ≤ p*sizeR I := size R
    linarith only [h,hs,hn,congrArg (fun b => p*b) tot]
  have hi' : 1 ≤ p*(sizeR (I ∪ J)-(2*x+y)*C.order) := by
    have h : sizeR I ≤ sizeR (I ∪ J) := sr_mono subset_union_left
    linarith only [mul_le_mul_of_nonneg_left h hp.le,lo,hu,hxy,
      congrArg (fun b => (2*x+y)*b) hn]
  have low {K : Finset V} (h : |p*sizeR K-1| ≤ r/4) : 1-r/2 ≤ p*sizeR (K.filter P) := by
    linarith only [(abs_le.mp h).1,size K,hr]
  have up {K : Finset V} (h : |p*sizeR K-1| ≤ r/4) : p*sizeR (K.filter P) ≤ 1+r := by
    linarith only [(abs_le.mp h).2,hr,
      mul_le_mul_of_nonneg_left (sr_mono (filter_subset P K)) hp.le]
  have upper (v : V) : p*sizeR (R.filter fun w => col v = col w) ≤ 1+r := by
    have h (i : Fin 3) : p*sizeR (R.filter fun w => i = col w) ≤ 1+r := by
      have g (i : Fin 3) (w : V) (hw : w ∈ R) (e : i = col w) :
          (i=0 ∧ w ∈ A) ∨ (i=1 ∧ w ∈ B) ∨ (i=2 ∧ w ∈ D) := by
        rcases mem_union.mp hw with k|k
        · rcases mem_union.mp k with m|m
          · exact .inl ⟨e.trans (ca w m),m⟩
          exact .inr (.inl ⟨e.trans (cb w m),m⟩)
        exact .inr (.inr ⟨e.trans (cd w k),k⟩)
      fin_cases i
      · have u : (R.filter fun w => (0 : Fin 3) = col w) ⊆ A := by
          intro w hw
          simpa using g 0 w (mem_filter.mp hw).1 (mem_filter.mp hw).2
        exact (mul_le_mul_of_nonneg_left (sr_mono u) hp.le).trans (by linarith only [hr,(abs_le.mp ha).2])
      · have u : (R.filter fun w => (1 : Fin 3) = col w) ⊆ B := by
          intro w hw
          simpa using g 1 w (mem_filter.mp hw).1 (mem_filter.mp hw).2
        exact (mul_le_mul_of_nonneg_left (sr_mono u) hp.le).trans (by linarith only [hr,(abs_le.mp hb).2])
      · have u : (R.filter fun w => (2 : Fin 3) = col w) ⊆ D := by
          intro w hw
          simpa using g 2 w (mem_filter.mp hw).1 (mem_filter.mp hw).2
        exact (mul_le_mul_of_nonneg_left (sr_mono u) hp.le).trans (by linarith only [hr,(abs_le.mp hc).2])
    exact h _
  refine ⟨A.filter P,B.filter P,D.filter P,I,J,filter_subset _ _,filter_subset _ _,
    filter_subset _ _,by unfold I R; rw [filter_union,filter_union],hj,eq,hi',?_,?_,?_,
    up ha,up hb,up hc,?_,?_,?_,?_,?_⟩
  · exact fun u m => (mul_le_mul_of_nonneg_left (smaller_row C φ col hjr u) hp.le).trans
      (hrow u (hjr m))
  · exact abs_le.mpr ⟨by linarith only [lo,hr],by linarith only [sz I,hr]⟩
  · have e : sizeR (I ∪ J) = sizeR I+sizeR J := by
      unfold sizeR
      exact_mod_cast card_union_of_disjoint hj
    linarith only [lo,sz (I ∪ J),hr,congrArg (fun b => p*b) e]
  · have h {K : Finset V} {i : Fin 3} (k : K ⊆ R) (l : labelled col K i)
        (a : |p*sizeR K-1| ≤ r/4) : 1-3*r ≤ p*∑ v ∈ I, cell col i v := by
      have m : K.filter P ⊆ I.filter (fun v => col v = i) := by
        intro v hv
        exact mem_filter.mpr ⟨filter_subset_filter P k hv,l v (mem_filter.mp hv).1⟩
      unfold cell
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      change _ ≤ p*sizeR _
      linarith only [mul_le_mul_of_nonneg_left (sr_mono m) hp.le,low a,hr]
    intro i
    fin_cases i
    · exact h (fun _ m => mem_union.mpr (.inl (mem_union.mpr (.inl m)))) ca ha
    · exact h (fun _ m => mem_union.mpr (.inl (mem_union.mpr (.inr m)))) cb hb
    exact h (fun _ m => mem_union.mpr (.inr m)) cd hc
  · exact fun u _ => (mul_le_mul_of_nonneg_left (sr_mono (filter_subset_filter _ hi))
      hp.le).trans (upper u)
  · intro u m
    have a : p*(∑ v ∈ I, priceError C φ col u v) ≤ δ*r/4 :=
      (mul_le_mul_of_nonneg_left (smaller_row C φ col hi u) hp.le).trans (mem_filter.mp m).2.2
    have b : p*((∑ v ∈ I, priceError C φ col u v)/δ) ≤ r/4 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hδ).mpr (by linarith only [a])
    linarith only [b,lo,hxy,hr,congrArg (fun b => (2*x+y)*b) hn]
  · have h : across (A.filter P) (B.filter P) (D.filter P) (priceError C φ col) ≤
        6*lossAt C φ col 1 := by
      unfold across
      linarith only [error_sum C φ col (A.filter P) (B.filter P),
        error_sum C φ col (B.filter P) (D.filter P),error_sum C φ col (D.filter P) (A.filter P)]
    have e : p^2*across (A.filter P) (B.filter P) (D.filter P) (priceError C φ col)/δ ≤ r^2/16 :=
      (div_le_iff₀ hδ).mpr (by linarith only [hl,mul_le_mul_of_nonneg_left h (sq_nonneg p)])
    linarith only [e,hr,mul_le_mul_of_nonneg_left hu hr.le]
  · exact cross_loss hr.le hu (by linarith only [hr,(abs_le.mp ha).2] : p*sizeR A ≤ 1+r/4)
      (by linarith only [(abs_le.mp hb).2] : p*sizeR B ≤ 1+r/4) (by linarith only [(abs_le.mp hc).2] : p*sizeR D ≤ 1+r/4)
      (mul_nonneg hp.le (Nat.cast_nonneg _)) (mul_nonneg hp.le (Nat.cast_nonneg _))
      (mul_nonneg hp.le (Nat.cast_nonneg _)) (low ha) (low hb) (low hc)

omit [Fintype V] [DecidableEq V] in
private lemma two_labels (i j : Fin 3) :
    ∃ a b : Fin 3, a ≠ b ∧ ∀ k, k = a ∨ k = b →
      (if i=j then (2:ℝ) else -1)+(if i=k then 2 else -1)+(if j=k then 2 else -1)=0 := by
  have key : ∃ a b : Fin 3, a ≠ b ∧ ∀ k, k = a ∨ k = b →
      (if i=j then (2:ℤ) else -1)+(if i=k then 2 else -1)+(if j=k then 2 else -1)=0 := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨a,b,h,e⟩ := key
  refine ⟨a,b,h,fun k hk => ?_⟩
  have t := e k hk
  split_ifs at t ⊢ <;> norm_num at *

public theorem core_rows {x y t : ℝ} (hd : C.Dense x y) (hxy : 2*x+y ≤ 5/12)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {col : V → Fin 3}
    {A B D : Finset V}
    (ca : labelled col A 0) (cb : labelled col B 1) (cd : labelled col D 2)
    (hn : 0 < C.order) (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B)
    (hc : C.order/4 ≤ sizeR D) (ht : 0 ≤ t)
    (hrow : ∀ u ∈ A ∪ B ∪ D, (∑ v ∈ A ∪ B ∪ D, priceError C φ col u v) ≤ t*C.order/48) :
    ∀ u ∈ A ∪ B ∪ D, ∀ v ∈ A ∪ B ∪ D, -(t/2) ≤ changeOn C φ col u v := by
  let R := A ∪ B ∪ D
  have parts (i : Fin 3) : ∃ U : Finset V, U ⊆ R ∧ labelled col U i ∧ C.order/4 ≤ sizeR U := by
    fin_cases i
    · exact ⟨A,fun _ m => mem_union.mpr (.inl (mem_union.mpr (.inl m))),ca,ha⟩
    · exact ⟨B,fun _ m => mem_union.mpr (.inl (mem_union.mpr (.inr m))),cb,hb⟩
    exact ⟨D,fun _ m => mem_union.mpr (.inr m),cd,hc⟩
  intro u hu v hv
  by_cases h : C.graph.Adj u v
  · obtain ⟨i,j,ne,e⟩ := two_labels (col u) (col v)
    obtain ⟨U,subU,cu,lu⟩ := parts i
    obtain ⟨W,subW,cw,lw⟩ := parts j
    have dis : Disjoint U W := disjoint_left.mpr fun z m k => ne ((cu z m).symm.trans (cw z k))
    have s : sizeR (U ∪ W) = sizeR U+sizeR W := by
      unfold sizeR
      exact_mod_cast card_union_of_disjoint dis
    have low : C.order/12 ≤ sizeR (U ∪ W)-(2*x+y)*C.order := by
      linarith only [s,lu,lw,mul_le_mul_of_nonneg_right hxy hn.le]
    refine core_lower C hd hφ col h (U ∪ W) ?_ ht (lt_of_lt_of_le (by positivity) low) ?_
    · intro z hz
      exact e (col z) ((mem_union.mp hz).imp (cu z) (cw z))
    rw [sum_add_distrib]
    have row (w : V) (hw : w ∈ R) := (smaller_row C φ col (union_subset subU subW) w).trans
      (hrow w hw)
    linarith only [row u hu,row v hv,mul_le_mul_of_nonneg_left low ht]
  rw [changeOn,ite_eq_right h]
  linarith only [ht]

omit [Fintype V] [DecidableEq V] in
private lemma product_close {n p r ρ a b : ℝ} (hn : 0 < n) (hp : n*p = 3)
    (hr : 0 < r) (hρ : r ≤ ρ) (hb : b ≤ n) (hb0 : 0 ≤ b)
    (h1 : |p*a-1| ≤ r/4) (h2 : |p*b-1| ≤ r/4) :
    |n^2/9-a*b| ≤ ρ*n^2 := by
  have close (u : ℝ) (hu : |p*u-1| ≤ r/4) : |u-n/3| ≤ r*n/12 := by
    obtain ⟨l,v⟩ := abs_le.mp hu
    apply abs_le.mpr
    constructor <;> linarith only [mul_le_mul_of_nonneg_left l hn.le,
      mul_le_mul_of_nonneg_left v hn.le,congrArg (fun b => b*u) hp]
  have h3 := abs_le.mp (close a h1)
  have h4 := abs_le.mp (close b h2)
  apply abs_le.mpr
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h3.1 hb0,
    mul_le_mul_of_nonneg_right h3.2 hb0,mul_le_mul_of_nonneg_left h4.1 hn.le,
    mul_le_mul_of_nonneg_left h4.2 hn.le,mul_le_mul_of_nonneg_left hb (mul_pos hr hn).le,
    mul_le_mul_of_nonneg_right hρ (sq_nonneg n),mul_nonneg hr.le (sq_nonneg n)]

/-- The finite local comparison in terms of the initial core rows.
    All choices of retained rows, profiles and competing scale are internal. -/
public theorem local_window {x y σ t δ r ρ η q : ℝ} (hd : C.Dense x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ σ) (hr : 4*x+3*y+σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (hn : 0 < C.order)
    (col : V → Fin 3) (A B D S : Finset V)
    (ca : labelled col A 0) (cb : labelled col B 1) (cd : labelled col D 2)
    (hab : Disjoint A B) (hd' : Disjoint (A ∪ B) D)
    (hsep : Disjoint (A ∪ B ∪ D) S) (hcov : (A ∪ B ∪ D) ∪ S = univ)
    (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B) (hc : C.order/4 ≤ sizeR D)
    (hmin : ∀ (j : V → Fin 3) (b : ℝ), 0 ≤ b → lossAt C φ col 1 ≤ lossAt C φ j b)
    (hq : q = x*C.order^2+lossAt C φ col 1+σ*C.order^2)
    (hη : 0 < η) (hu : η ≤ 1/8) (hsmall : 840000000*ρ ≤ η)
    (ht0 : 0 ≤ t) (ht : t ≤ ρ) (hδ : 0 < δ) (hδr : δ ≤ r) (hrρ : r ≤ ρ)
    (hq' : q ≤ ρ*C.order^2)
    (hS2 : sizeR S^2 ≤ ρ*q) (hSr : r*sizeR S*C.order ≤ ρ*q)
    (hmiss : t*C.order^2*sixMiss (incident C) A B D ≤ ρ*q)
    (hx' : 3*x ≤ r/12)
    (hl : 2*(3/C.order)^2*lossAt C φ col 1 ≤ δ*r^2/48)
    (hS : (3/C.order)*sizeR S ≤ r/12)
    (hA : |(3/C.order)*sizeR A-1| ≤ r/4)
    (hB : |(3/C.order)*sizeR B-1| ≤ r/4)
    (hD : |(3/C.order)*sizeR D-1| ≤ r/4)
    (hrow : ∀ u ∈ A ∪ B ∪ D, (∑ v ∈ A ∪ B ∪ D, priceError C φ col u v) ≤ t*C.order/48)
    (hden : 2*redMass C φ+edgeTotal C φ ≤ (2/3+η)*C.order^2) :
    (3/4-5*η)*σ*(2*redMass C φ+edgeTotal C φ) ≤ edgeTotal C φ := by
  have hp : 0 < 3/C.order := by positivity
  have eq : C.order*(3/C.order) = 3 := mul_div_cancel₀ _ hn.ne'
  have hr0 := hδ.trans_le hδr
  have hu' : r ≤ 1/32 := by linarith only [hu,hsmall,hrρ]
  have hxy : 3*(2*x+y) ≤ 1+r/4 := by linarith only [hr,hx',hs,hr0]
  have hsize {U : Finset V} (m : U ∈ [A,B,D]) : |(3/C.order)*sizeR U-1| ≤ r/4 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> assumption
  have hsz : sizeR S ≤ ρ*C.order := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hrρ,hr0,hS,congrArg (fun b => ρ*b) eq]
  have hrow' (u : V) (h : u ∈ A ∪ B ∪ D) :
      3/C.order*(∑ v ∈ A ∪ B ∪ D, priceError C φ col u v) ≤ 1 := by
    linarith only [ht,hu,hsmall,congrArg (fun b => t*b) eq,
      mul_le_mul_of_nonneg_left (hrow u h) hp.le]
  exact finite_local C hd hx hy hs hr hφ hn col A B D S ca cb cd hab hd' hsep hcov
    ha hb hc hmin hq hη hu hsmall ht0 ht hδ hδr hrρ
    (fun U a W b => product_close hn eq hr0 hrρ (sr_le C W) (Nat.cast_nonneg _) (hsize a) (hsize b))
    hq' hsz hS2 hSr hmiss
    (core_rows C hd (by linarith only [hxy,hu']) hφ ca cb cd hn ha hb hc ht0 hrow)
    (select_rows C hd φ ca cb cd hsep hcov hp eq hδ hr0 hu' hx' hxy hl hS hA hB hD hrow') hden

/- Denominator and mixed nonfaces are estimated on the original color
   classes, before any high-error row has been discarded. -/
@[expose] public def fiber (col : V → Fin 3) (i : Fin 3) :=
  (univ : Finset V).filter fun v => col v = i

omit [DecidableEq V] in
private lemma price_den (φ : Sym2 V → ℝ) (col : V → Fin 3) {η : ℝ}
    (h : ∀ i, sizeR (fiber col i) ≤ (1/3+η)*C.order)
    (hl : lossAt C φ col 1 ≤ η*C.order^2/2) :
    2*redMass C φ+edgeTotal C φ ≤ (2/3+η)*C.order^2 := by
  have pt (u v : V) : 2*price C (fun e => max (-φ e) 0) u v+price C φ u v ≤
      1+cell col (col u) v+fitPair C φ u v (1*model col u v) := by
    unfold price fitPair
    split
    · rw [one_mul]
      have h1 := le_abs_self (φ s(u,v)-model col u v)
      have h2 := neg_le_abs (φ s(u,v)-model col u v)
      unfold model at h1 h2 ⊢
      unfold cell
      by_cases e : col u = col v
      · simp only [e,↓reduceIte] at h1 h2 ⊢
        rcases max_choice (-φ s(u,v)) 0 with k|k <;> rw [k] <;> linarith only [h1,h2]
      simp only [e,Ne.symm e,↓reduceIte] at h1 h2 ⊢
      rcases max_choice (-φ s(u,v)) 0 with k|k <;> rw [k] <;> linarith only [h1,h2]
    unfold cell
    split <;> norm_num
  have row (u : V) : (∑ v, cell col (col u) v) ≤ (1/3+η)*C.order := by
    unfold cell
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact h _
  have h1 := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => pt u v
  have h2 := sum_le_sum (s := univ) fun u _ => row u
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_one] at h1 h2
  have id (f : Sym2 V → ℝ) : (∑ u, ∑ v, price C f u v) = 2*edgeTotal C f := by
    unfold edgeTotal
    simp only [Complex.nbrs,sum_filter,price]
    ring
  rw [id,id] at h1
  unfold lossAt block at hl
  unfold redMass
  unfold Complex.order at h2 hl ⊢
  linarith only [h1,h2,hl]

omit [DecidableEq V] in
private lemma fiber_label (col : V → Fin 3) (i : Fin 3) : labelled col (fiber col i) i :=
  fun _ h => (mem_filter.mp h).2

omit [DecidableEq V] in
private lemma fiber_contains {col : V → Fin 3} {U : Finset V} {i : Fin 3}
    (h : labelled col U i) : U ⊆ fiber col i :=
  fun v hv => mem_filter.mpr ⟨mem_univ _,h v hv⟩

omit [DecidableEq V] in
private lemma all_colors (col : V → Fin 3) :
    sizeR (fiber col 0)+sizeR (fiber col 1)+sizeR (fiber col 2) = C.order := by
  have h (v : V) : cell col 0 v+cell col 1 v+cell col 2 v = 1 := by
    unfold cell
    generalize col v = i
    fin_cases i <;> norm_num
  have e : (∑ v, (cell col 0 v+cell col 1 v+cell col 2 v)) = ∑ _v : V, (1:ℝ) :=
    sum_congr rfl fun v _ => h v
  simp only [cell,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_univ] at e
  exact e

private lemma fiber_sizes {x y q : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hy' : y ≤ 1/3)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (col : V → Fin 3)
    (hn : 0 < C.order) (hq : x*C.order^2+2*lossAt C φ col 1 ≤ 2*q)
    (ha : ∀ i, C.order/4 ≤ sizeR (fiber col i)) (i : Fin 3) :
    C.order/3-192*q/C.order ≤ sizeR (fiber col i) ∧
    sizeR (fiber col i) ≤ C.order/3+96*q/C.order := by
  have pair {j k : Fin 3} (h : j ≠ k) :
      block (fiber col j) (fiber col k) (share C φ 0) ≤ 2*q :=
    (pair_share C hd hx φ le_rfl (by norm_num) (fiber_label col j) (fiber_label col k) h).2.trans hq
  have up (j k l : Fin 3) (a : j ≠ k) (b : k ≠ l) (c : l ≠ j) :
      sizeR (fiber col l) ≤ C.order/3+96*q/C.order := by
    have h := class_upper C hd hy hφ zero_lt_one hn _ _ (fiber col l) (ha j) (ha k)
    have h1 : 16*across (fiber col j) (fiber col k) (fiber col l) (share C φ 0) ≤ 96*q := by
      unfold across
      linarith only [pair a,pair b,pair c]
    linarith only [h,mul_le_mul_of_nonneg_right hy' hn.le,div_le_div_of_nonneg_right h1 hn.le]
  have u := up 0 1 2 (by decide) (by decide) (by decide)
  have v := up 1 2 0 (by decide) (by decide) (by decide)
  have w := up 2 0 1 (by decide) (by decide) (by decide)
  have h := all_colors C col
  have e : 192*q/C.order = 2*(96*q/C.order) := by ring
  have h0 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases h0 with rfl|rfl|rfl <;> constructor <;> linarith only [u,v,w,h,e]

private lemma miss_count {A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty) :
    sizeR A*sizeR B*sizeR A*misses (incident C) A B =
      sizeR A*sizeR B*sizeR A-box A B A (incident C) := by
  have pt (u v z : V) : incident C u v z = incident C u z v := by
    simp only [incident,C.tri_swap_right u v z]
  have e : misses (incident C) A B =
      av A (fun u => av B fun z => av A fun v => 1-incident C u z v) := by
    unfold misses
    exact congrArg (av A) (funext fun u => congrArg (av B) (funext fun z =>
      congrArg (av A) (funext fun v => by rw [pt u v z])))
  rw [e]
  simp only [av_sub,av_const ha,av_const hb]
  unfold av box
  simp only [← sum_div]
  have a := srpos ha
  have b := srpos hb
  field_simp

private lemma mixed_rate {x y q : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hy' : y ≤ 1/3)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) {col : V → Fin 3}
    (hn : 0 < C.order) (hq : x*C.order^2+2*lossAt C φ col 1 ≤ 2*q)
    (hh : ∀ i, C.order/4 ≤ sizeR (fiber col i))
    {A B : Finset V} {i j k : Fin 3} (a : labelled col A i) (b : labelled col B j)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (ha : C.order/4 ≤ sizeR A) (hb : C.order/4 ≤ sizeR B) :
    C.order^2*misses (incident C) A B ≤ 13056*q := by
  let D := fiber col k
  have d := fiber_label col k
  have dis : Disjoint D A := disjoint_left.mpr fun v h g => ki ((d v h).symm.trans (a v g))
  have h := mixed_nonfaces C hd hφ zero_lt_one A B D A dis
  obtain ⟨e1,v1⟩ := pair_share C hd hx φ (le_refl 0) (by norm_num) a b ij
  obtain ⟨e2,v2⟩ := pair_share C hd hx φ (le_refl 0) (by norm_num) b d jk
  obtain ⟨e3,v3⟩ := pair_share C hd hx φ (le_refl 0) (by norm_num) d a ki
  have hq0 : 0 ≤ q := by linarith only [e1,v1,hq]
  have l : y*C.order-sizeR D ≤ 192*q/C.order := by
    unfold D
    linarith only [(fiber_sizes C hd hx hy hy' hφ col hn hq hh k).1,
      mul_le_mul_of_nonneg_right hy' hn.le]
  have a0 : 0 < sizeR A := by linarith only [ha,hn]
  have b0 : 0 < sizeR B := by linarith only [hb,hn]
  have a1 := sr_le C A
  have b1 := sr_le C B
  have d1 := sr_le C D
  have l1 : sizeR A*sizeR B*(y*C.order-sizeR D) ≤ 192*C.order*q := by
    have l2 := mul_le_mul_of_nonneg_left l (mul_nonneg a0.le b0.le)
    have l3 := mul_le_mul_of_nonneg_right (mul_le_mul a1 b1 b0.le hn.le)
      (show (0:ℝ) ≤ 192*q/C.order by positivity)
    have l4 : C.order*C.order*(192*q/C.order)=192*C.order*q := by field_simp
    exact l2.trans (l3.trans_eq l4)
  have l2 : sizeR D+sizeR A-y*C.order ≤ 2*C.order := by
    linarith only [a1,d1,mul_nonneg hy hn.le]
  have l3 : (sizeR A+sizeR B)*sizeR A*(x*C.order) ≤ 4*C.order*q := by
    have t := mul_le_mul (add_le_add a1 b1) a1 a0.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right t (mul_nonneg hx hn.le),
      mul_le_mul_of_nonneg_left hq hn.le,mul_nonneg hn.le (loss_nonneg C φ col)]
  have l4 : sizeR A*sizeR B*sizeR A*misses (incident C) A B ≤ 204*C.order*q := by
    rw [miss_count C (card_pos.mp (Nat.cast_pos.mp a0)) (card_pos.mp (Nat.cast_pos.mp b0))]
    unfold D at h l1 l2
    linarith only [h,l1,l3,mul_le_mul l2 (v1.trans hq) e1 (by positivity),
      mul_le_mul a1 (v2.trans hq) e2 hn.le,mul_le_mul b1 (v3.trans hq) e3 hn.le]
  have m : 0 ≤ misses (incident C) A B := by
    have pt (u v z : V) : 0 ≤ 1-incident C u v z := by unfold incident; split <;> norm_num
    unfold misses av sizeR
    exact div_nonneg (sum_nonneg fun u _ => div_nonneg (sum_nonneg fun z _ =>
      div_nonneg (sum_nonneg fun v _ => pt u v z) (by positivity)) (by positivity)) (by positivity)
  apply le_of_mul_le_mul_left _ hn
  have e := mul_le_mul (mul_le_mul ha hb (by positivity) a0.le) ha (by positivity)
    (mul_nonneg a0.le b0.le)
  linarith only [l4,mul_le_mul_of_nonneg_right e m]

@[expose] public def goodRow (φ : Sym2 V → ℝ) (col : V → Fin 3) (w : ℝ) (u : V) : Prop :=
  (∑ v, priceError C φ col u v) ≤ w*C.order

@[expose] public def corePart (φ : Sym2 V → ℝ) (col : V → Fin 3) (w : ℝ) (i : Fin 3) :=
  (fiber col i).filter (goodRow C φ col w)

omit [DecidableEq V] in
private lemma core_label (φ : Sym2 V → ℝ) (col : V → Fin 3) (w : ℝ) (i : Fin 3) :
    labelled col (corePart C φ col w i) i :=
  fun v hv => fiber_label col i v (mem_filter.mp hv).1

private lemma core_partition (φ : Sym2 V → ℝ) (col : V → Fin 3) (w : ℝ) :
    corePart C φ col w 0 ∪ corePart C φ col w 1 ∪ corePart C φ col w 2 =
      univ.filter (goodRow C φ col w) := by
  ext v
  simp only [corePart,fiber,mem_union,mem_filter,mem_univ,true_and]
  generalize col v = i
  fin_cases i <;> simp

private lemma exceptional_size {φ : Sym2 V → ℝ} {col : V → Fin 3} {w : ℝ}
    (hw : 0 < w) (hn : 0 < C.order)
    (hl : lossAt C φ col 1 ≤ w^10*C.order^2) :
    sizeR (univ \ univ.filter (goodRow C φ col w)) ≤ 2*w^9*C.order := by
  let S := univ \ univ.filter (goodRow C φ col w)
  have h (u : V) (hu : u ∈ S) : w*C.order ≤ ∑ v, priceError C φ col u v := by
    apply le_of_not_ge
    intro h
    exact (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h1 := sum_le_sum (s := S) h
  rw [sum_const,nsmul_eq_mul] at h1
  change sizeR S*(w*C.order) ≤ block S univ (priceError C φ col) at h1
  change sizeR S ≤ _
  apply le_of_mul_le_mul_right _ (mul_pos hw hn)
  linarith only [h1,error_sum C φ col S univ,hl]

omit [Fintype V] [DecidableEq V] in
private lemma powers_small {w : ℝ} (hw : 0 < w) (hu : w ≤ 1/1000) :
    w^10 ≤ w^9 ∧ w^9 ≤ w^2/1000 ∧ w^8 ≤ w ∧ w^2 ≤ w/1000 ∧ w^4 ≤ 1 := by
  have h : w ≤ 1 := by linarith
  have le (i j : ℕ) (hij : i ≤ j) : w^j ≤ w^i :=
    pow_le_pow_of_le_one hw.le h hij
  have h1 := mul_le_mul_of_nonneg_left hu (sq_nonneg w)
  have h2 := mul_le_mul_of_nonneg_left hu hw.le
  exact ⟨le 9 10 (by decide),by linarith only [h1,le 3 9 (by decide)],
    by simpa using le 1 8 (by decide),by linarith only [h2],pow_le_one₀ hw.le h⟩

private lemma core_sizes {φ : Sym2 V → ℝ} {col : V → Fin 3} {w : ℝ}
    (hw : 0 < w) (hu : w ≤ 1/1000) (hn : 0 < C.order)
    (hl : lossAt C φ col 1 ≤ w^10*C.order^2)
    (i : Fin 3) (h : C.order/3-192*(w^10*C.order^2)/C.order ≤ sizeR (fiber col i) ∧
      sizeR (fiber col i) ≤ C.order/3+96*(w^10*C.order^2)/C.order) :
    C.order/4 ≤ sizeR (corePart C φ col w i) ∧
    |3/C.order*sizeR (corePart C φ col w i)-1| ≤ 64*w^2/4 := by
  let S := univ \ univ.filter (goodRow C φ col w)
  let U := corePart C φ col w i
  have hsub : fiber col i ⊆ U ∪ S := by
    intro v hv
    by_cases a : goodRow C φ col w v
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hv,a⟩))
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_univ _,fun e => a (mem_filter.mp e).2⟩))
  have hsum : sizeR (U ∪ S) ≤ sizeR U+sizeR S := by
    unfold sizeR
    exact_mod_cast card_union_le U S
  have upper : sizeR U ≤ sizeR (fiber col i) := sr_mono (filter_subset _ _)
  have lower := (sr_mono hsub).trans hsum
  obtain ⟨a,b,_,c,_⟩ := powers_small hw hu
  have e : 192*(w^10*C.order^2)/C.order = 192*w^10*C.order := by field_simp
  have e' : 96*(w^10*C.order^2)/C.order = 96*w^10*C.order := by field_simp
  have hS : sizeR S ≤ 2*w^9*C.order := exceptional_size C hw hn hl
  have h1 := mul_le_mul_of_nonneg_right a hn.le
  have h2 := mul_le_mul_of_nonneg_right b hn.le
  have h3 := mul_le_mul_of_nonneg_right (show w^2 ≤ 1/1000 by linarith) hn.le
  change C.order/4 ≤ sizeR U ∧ |3/C.order*sizeR U-1| ≤ _
  constructor
  · linarith only [hn,lower,hS,h.1,e,h1,h2,h3]
  rw [div_mul_eq_mul_div]
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hn]
    linarith only [lower,hS,h.1,e,h1,h2,sq_nonneg w,mul_nonneg (sq_nonneg w) hn.le]
  · rw [sub_le_iff_le_add,div_le_iff₀ hn]
    linarith only [upper,h.2,e',h1,h2,mul_nonneg (sq_nonneg w) hn.le]

/-- The local slope near a balanced optimum. The only size hypothesis on
    the original color classes is the lower bound n/4. The tenth root w
    measures the normalized perturbation, not a bound on the largest price. -/
public theorem local_slope {x y σ η w : ℝ} (hd : C.Dense x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ σ) (hr : 4*x+3*y+σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (hn : 0 < C.order)
    (col : V → Fin 3)
    (ha : ∀ i, C.order/4 ≤ sizeR (fiber col i))
    (hmin : ∀ (j : V → Fin 3) (b : ℝ), 0 ≤ b → lossAt C φ col 1 ≤ lossAt C φ j b)
    (hw : 0 < w) (hq : w^10*C.order^2 = x*C.order^2+lossAt C φ col 1+σ*C.order^2)
    (hη : 0 < η) (hu : η ≤ 1/8) (hsmall : 3360000000000000*w ≤ η) :
    (3/4-5*η)*σ*(2*redMass C φ+edgeTotal C φ) ≤ edgeTotal C φ := by
  let A := corePart C φ col w 0
  let B := corePart C φ col w 1
  let D := corePart C φ col w 2
  let S := univ \ univ.filter (goodRow C φ col w)
  have h0 : w ≤ 1/1000 := by linarith only [hu,hsmall]
  have hL := loss_nonneg C φ col
  have hxn := mul_nonneg hx (sq_nonneg C.order)
  have hsn := mul_nonneg hs (sq_nonneg C.order)
  have hl : lossAt C φ col 1 ≤ w^10*C.order^2 := by linarith only [hxn,hsn,hq]
  have hq' : x*C.order^2+2*lossAt C φ col 1 ≤ 2*(w^10*C.order^2) :=
    by linarith only [hxn,hsn,hq]
  have hy' : y ≤ 1/3 := by linarith only [hx,hs,hr]
  have sizes := fiber_sizes C hd hx hy hy' hφ col hn hq' ha
  have part (i : Fin 3) := core_sizes C hw h0 hn hl i (sizes i)
  obtain ⟨a,a'⟩ := part 0
  obtain ⟨b,b'⟩ := part 1
  obtain ⟨d,d'⟩ := part 2
  have ca : labelled col A 0 := core_label C φ col w 0
  have cb : labelled col B 1 := core_label C φ col w 1
  have cd : labelled col D 2 := core_label C φ col w 2
  have dis {U W : Finset V} {i j : Fin 3} (l : labelled col U i)
      (r : labelled col W j) (ne : i ≠ j) : Disjoint U W :=
    disjoint_left.mpr fun v m n => ne ((l v m).symm.trans (r v n))
  have e : A ∪ B ∪ D = univ.filter (goodRow C φ col w) := core_partition C φ col w
  have sep : Disjoint (A ∪ B ∪ D) S := by
    rw [e]
    exact disjoint_left.mpr fun _ m n => (mem_sdiff.mp n).2 m
  have cov : A ∪ B ∪ D ∪ S = univ := by rw [e]; exact union_sdiff_of_subset (subset_univ _)
  have hS : sizeR S ≤ 2*w^9*C.order := exceptional_size C hw hn hl
  have sn : 0 ≤ sizeR S := Nat.cast_nonneg _
  obtain ⟨h10,h9,h8,h2,h4⟩ := powers_small hw h0
  have ws : w^10 ≤ w := by linarith only [h10,h9,h2,hw]
  have miss : C.order^2*sixMiss (incident C) A B D ≤ 78336*(w^10*C.order^2) := by
    unfold sixMiss
    linarith only [mixed_rate C hd hx hy hy' hφ hn hq' ha ca cb (k := 2)
        (by decide) (by decide) (by decide) a b,
      mixed_rate C hd hx hy hy' hφ hn hq' ha cb ca (k := 2)
        (by decide) (by decide) (by decide) b a,
      mixed_rate C hd hx hy hy' hφ hn hq' ha cb cd (k := 0)
        (by decide) (by decide) (by decide) b d,
      mixed_rate C hd hx hy hy' hφ hn hq' ha cd cb (k := 0)
        (by decide) (by decide) (by decide) d b,
      mixed_rate C hd hx hy hy' hφ hn hq' ha cd ca (k := 1)
        (by decide) (by decide) (by decide) d a,
      mixed_rate C hd hx hy hy' hφ hn hq' ha ca cd (k := 1)
        (by decide) (by decide) (by decide) a d]
  refine local_window C hd hx hy hs hr hφ hn col A B D S ca cb cd
    (dis ca cb (by decide)) (disjoint_union_left.mpr ⟨dis ca cd (by decide),dis cb cd (by decide)⟩)
    sep cov a b d hmin hq hη hu (ρ := 4000000*w) (r := 64*w^2) (t := 48*w) (δ := w^2)
    (by linarith only [hsmall]) (by positivity) (by linarith only [hw]) (by positivity)
    (by linarith only [sq_nonneg w]) (by linarith only [h2,hw]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a' b' d' ?_ ?_
  · exact mul_le_mul_of_nonneg_right (by linarith only [ws,hw]) (sq_nonneg C.order)
  · have k := mul_le_mul hS hS sn (by positivity)
    linarith only [k,mul_le_mul_of_nonneg_right h8 (show 0 ≤ w^10*C.order^2 by positivity),
      show 0 ≤ w^11*C.order^2 by positivity]
  · linarith only [mul_le_mul_of_nonneg_left hS (show 0 ≤ w^2*C.order by positivity),
      show 0 ≤ w^11*C.order^2 by positivity]
  · linarith only [mul_le_mul_of_nonneg_left miss hw.le,show 0 ≤ w^11*C.order^2 by positivity]
  · have h : x ≤ w^10 := le_of_mul_le_mul_right (by linarith only [hq,hL,hsn]) (show 0 < C.order^2 by positivity)
    linarith only [h,h10,h9,sq_nonneg w]
  · have id : 2*(3/C.order)^2*(w^10*C.order^2) = 18*w^10 := by field_simp; norm_num
    linarith only [id,mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(3/C.order)^2 by positivity),
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ w^6 by positivity),show 0 ≤ w^6 by positivity]
  · rw [div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith only [hS,mul_le_mul_of_nonneg_right h9 hn.le,mul_nonneg (sq_nonneg w) hn.le]
  · intro u m
    rw [e] at m
    have g : (∑ v, priceError C φ col u v) ≤ w*C.order := (mem_filter.mp m).2
    exact (smaller_row C φ col (subset_univ _) u).trans (by linarith only [g])
  · apply price_den C φ col
    · intro i
      have k : 96*(w^10*C.order^2)/C.order = 96*w^10*C.order := by field_simp
      linarith only [(sizes i).2,k,mul_le_mul_of_nonneg_right
        (show 96*w^10 ≤ η by linarith only [hsmall,hw,ws]) hn.le]
    linarith only [hl,mul_le_mul_of_nonneg_right
      (show 2*w^10 ≤ η by linarith only [hsmall,hw,ws]) (sq_nonneg C.order)]

/- Recover the size condition and a positive optimal scale from a
   potentially different initial coloring. -/
omit [DecidableEq V] in
private lemma same_count (col : V → Fin 3) :
    block univ univ (fun u v => cell col (col u) v) =
      sizeR (fiber col 0)^2+sizeR (fiber col 1)^2+sizeR (fiber col 2)^2 := by
  have row (u : V) : (∑ v, cell col (col u) v) = sizeR (fiber col (col u)) := by
    unfold cell
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  have pt (u : V) : sizeR (fiber col (col u)) =
      cell col 0 u*sizeR (fiber col 0)+cell col 1 u*sizeR (fiber col 1)+
        cell col 2 u*sizeR (fiber col 2) := by
    unfold cell
    generalize col u = i
    fin_cases i <;> simp
  have sq (i : Fin 3) : (∑ u, cell col i u*sizeR (fiber col i)) = sizeR (fiber col i)^2 := by
    rw [← sum_mul]
    unfold cell
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,pow_two]
    rfl
  unfold block
  simp only [row,pt,sum_add_distrib,sq]

private lemma scale_control {x y : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x) (φ : Sym2 V → ℝ)
    (col j : V → Fin 3) {q : ℝ} (hq : 0 ≤ q) :
    C.order^2 ≤ x*C.order^2+2*lossAt C φ col 1+2*lossAt C φ j q+2*q*C.order^2 := by
  have pt (u v : V) : (1:ℝ) ≤ gap C u v+fitPair C φ u v (1*model col u v)+
      fitPair C φ u v (q*model j u v)+2*q := by
    unfold gap fitPair
    split
    · rw [one_mul]
      have h := triangle_three (model col u v) (φ s(u,v)) (q*model j u v)
      rw [abs_sub_comm (model col u v) (φ s(u,v))] at h
      have e := triangle_three (model col u v) (q*model j u v) 0
      rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg hq] at e
      have a : 1 ≤ |model col u v| := by unfold model; split <;> norm_num
      have b : |model j u v| ≤ 2 := by unfold model; split <;> norm_num
      linarith only [h,e,a,mul_le_mul_of_nonneg_left b hq]
    linarith only [hq]
  have h := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => pt u v
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,card_univ] at h
  have g := gap_bound C hd hx univ univ
  unfold lossAt
  unfold block Complex.order at g ⊢
  linarith only [g,h]

private lemma agreement {x y : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x) (φ : Sym2 V → ℝ)
    (col j : V → Fin 3) {q : ℝ} (hq : 0 ≤ q) :
    block univ univ (fun u v => cell j (j u) v) ≤
      block univ univ (fun u v => cell col (col u) v)+x*C.order^2+
        2*lossAt C φ col 1+2*lossAt C φ j q := by
  have pt (u v : V) : cell j (j u) v ≤ cell col (col u) v + gap C u v+
      fitPair C φ u v (1*model col u v)+fitPair C φ u v (q*model j u v) := by
    by_cases hv : j u = j v
    · by_cases hu : col u = col v
      · simp only [cell,hv,hu,↓reduceIte]
        unfold gap fitPair
        split <;> linarith [abs_nonneg (φ s(u,v)-1*model col u v),
          abs_nonneg (φ s(u,v)-q*model j u v)]
      simp only [cell,model,hv,hu,Ne.symm hu,↓reduceIte,fitPair,gap]
      split
      · linarith only [le_abs_self (φ s(u,v)-1*(-1)),neg_le_abs (φ s(u,v)-q*2),hq]
      norm_num
    simp only [cell,Ne.symm hv,↓reduceIte,fitPair,gap]
    split_ifs <;> positivity
  have h := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ => pt u v
  simp only [sum_add_distrib] at h
  have g := gap_bound C hd hx univ univ
  unfold lossAt
  unfold block at g ⊢
  linarith only [g,h]

omit [Fintype V] [DecidableEq V] in
private lemma quarter {a b c n : ℝ} (hn : 0 < n) (e : a+b+c=n)
    (h : a^2+b^2+c^2 ≤ 341/1000*n^2) : n/4 ≤ a := by
  by_contra! ha
  have k : n/4 ≤ b+c-2*a := by linarith
  have h1 := mul_le_mul k k (by positivity) (by linarith)
  linarith only [h1,h,sq_nonneg (b-c),congrArg (fun x => x^2) e,show 0 < n^2 by positivity]

private lemma positive_optimum {x y : ℝ} (hd : C.Dense x y) (hx : 0 ≤ x)
    (hn : 0 < C.order) (φ : Sym2 V → ℝ) (col : V → Fin 3)
    (ha : ∀ i, sizeR (fiber col i) ≤ 34/100*C.order)
    (hl : x*C.order^2+4*lossAt C φ col 1 ≤ C.order^2/1000) :
    ∃ (j : V → Fin 3) (q : ℝ), 1/4 ≤ q ∧ (∀ i, C.order/4 ≤ sizeR (fiber j i)) ∧
      ∀ (k : V → Fin 3) (b : ℝ), 0 ≤ b → lossAt C φ j q ≤ lossAt C φ k b := by
  have ns : 0 < C.order^2 := by positivity
  have h : lossAt C φ col 1 < lossAt C φ col 0 := by
    linarith only [scale_control C hd hx φ col col (le_refl 0),hl,ns]
  obtain ⟨j,q,hq,opt⟩ := optimal_model C φ col h
  have e := opt col 1 zero_le_one
  have low : 1/4 ≤ q := by
    apply le_of_mul_le_mul_right _ ns
    linarith only [scale_control C hd hx φ col j hq.le,hl,e,ns]
  have v (i : Fin 3) : sizeR (fiber col i)^2 ≤ 34/100*C.order*sizeR (fiber col i) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
  have hh := agreement C hd hx φ col j hq.le
  rw [same_count,same_count] at hh
  have H : sizeR (fiber j 0)^2+sizeR (fiber j 1)^2+sizeR (fiber j 2)^2 ≤
      341/1000*C.order^2 := by
    linarith only [hh,e,hl,v 0,v 1,v 2,congrArg (fun b => C.order*b) (all_colors C col)]
  refine ⟨j,q,low,?_,opt⟩
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  have hsum := all_colors C j
  rcases hi with rfl|rfl|rfl
  · exact quarter hn hsum H
  · exact quarter hn (b := sizeR (fiber j 2)) (c := sizeR (fiber j 0))
      (by linarith only [hsum]) (by linarith only [H])
  exact quarter hn (b := sizeR (fiber j 0)) (c := sizeR (fiber j 1))
    (by linarith only [hsum]) (by linarith only [H])

omit [DecidableEq V] in
private lemma scale_price (φ : Sym2 V → ℝ) {q : ℝ} (hq : 0 < q) :
    edgeTotal C (fun e => φ e/q) = edgeTotal C φ/q ∧
    redMass C (fun e => φ e/q) = redMass C φ/q := by
  have e (u : Sym2 V) : max (-(φ u/q)) 0 = max (-φ u) 0 / q := by
    rw [← neg_div]
    rcases le_total (-φ u) 0 with h|h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hq.le),max_eq_right h,zero_div]
    rw [max_eq_left (div_nonneg h hq.le),max_eq_left h]
  unfold redMass edgeTotal
  simp only [e,← sum_div]
  constructor <;> rw [div_right_comm]

/-- A neighborhood form of the tripartite slope, starting at any scale-one
    coloring with class sizes at most 0.34 n. No hypotheses on a minimizer,
    core, exceptional set, stars, or asymptotic errors. -/
public theorem near_model {x y σ η ε : ℝ} (hd : C.Dense x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < σ) (hr : 4*x+3*y+σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (hn : 0 < C.order)
    (col : V → Fin 3) (ha : ∀ i, sizeR (fiber col i) ≤ 34/100*C.order)
    (hη : 0 < η) (hu : η ≤ 1/8) (hε : 0 < ε) (hsmall : 3360000000000000*ε ≤ η)
    (hl : (x+σ)*C.order^2+4*lossAt C φ col 1 ≤ ε^10*C.order^2) :
    (3/4-5*η)*σ*(2*redMass C φ+edgeTotal C φ) ≤ edgeTotal C φ := by
  have e0 : ε ≤ 1/1000 := by linarith only [hu,hsmall]
  have ep : ε^10 ≤ 1/1000 := by
    have h := pow_le_pow_of_le_one hε.le (show ε ≤ 1 by linarith only [e0])
      (show 1 ≤ (10:ℕ) by decide)
    rw [pow_one] at h
    exact h.trans e0
  have ns : 0 < C.order^2 := by positivity
  have h0 : x*C.order^2+4*lossAt C φ col 1 ≤ C.order^2/1000 := by
    linarith only [hl,mul_le_mul_of_nonneg_right ep ns.le,mul_pos hs ns]
  obtain ⟨j,q,hq,hj,opt⟩ := positive_optimum C hd hx hn φ col ha h0
  have hq0 : 0 < q := by linarith
  let ψ (e : Sym2 V) := φ e/q
  have norm : C.Covered ψ := by
    intro u v z f
    unfold ψ
    rw [← add_div,← add_div]
    exact div_nonneg (hφ u v z f) hq0.le
  have best (k : V → Fin 3) (b : ℝ) (hb : 0 ≤ b) : lossAt C ψ j 1 ≤ lossAt C ψ k b := by
    unfold ψ
    rw [normal_pair C φ j hq0,normal_pair C φ k hq0,mul_one]
    exact div_le_div_of_nonneg_right (opt k _ (mul_nonneg hq0.le hb)) hq0.le
  have loss : lossAt C ψ j 1 ≤ 4*lossAt C φ col 1 := by
    unfold ψ
    rw [normal_pair C φ j hq0,mul_one,div_le_iff₀ hq0]
    linarith only [opt col 1 zero_le_one,mul_le_mul_of_nonneg_left hq (loss_nonneg C φ col)]
  let Q := x*C.order^2+lossAt C ψ j 1+σ*C.order^2
  have qpos : 0 < Q := by
    unfold Q
    linarith only [mul_nonneg hx ns.le,loss_nonneg C ψ j,mul_pos hs ns]
  have hroot : Q ∈ Set.Icc ((0:ℝ)^10*C.order^2) (ε^10*C.order^2) := by
    refine ⟨by simpa using qpos.le,?_⟩
    unfold Q
    linarith only [loss,hl]
  obtain ⟨w,hw,eq⟩ := intermediate_value_Icc hε.le
    (show ContinuousOn (fun u : ℝ => u^10*C.order^2) (Set.Icc 0 ε) by fun_prop) hroot
  change w^10*C.order^2 = Q at eq
  have w0 : 0 < w := by
    apply lt_of_le_of_ne hw.1
    intro h
    rw [← h] at eq
    norm_num at eq
    linarith
  have s := local_slope C hd hx hy hs.le hr norm hn j hj best w0 eq hη hu
    (by linarith only [hw.2,hsmall])
  obtain ⟨a,b⟩ := scale_price C φ hq0
  unfold ψ at s
  rw [a,b,← mul_div_assoc,← add_div,← mul_div_assoc] at s
  exact (div_le_div_iff_of_pos_right hq0).mp s

open Filter Topology

/-- The lower-limit statement in eventual form. The vertex types, prices,
    partition proportions and density parameters may all vary with i. -/
public theorem eventual_local_slope {ι : Type*} {l : Filter ι}
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (F : ∀ i, Complex (X i)) (φ : ∀ i, Sym2 (X i) → ℝ) (col : ∀ i, X i → Fin 3)
    (x y σ : ι → ℝ)
    (h : ∀ᶠ i in l, (F i).Dense (x i) (y i) ∧ 0 ≤ x i ∧ 0 ≤ y i ∧ 0 < σ i ∧
      4*x i+3*y i+σ i ≤ 1 ∧ (F i).Covered (φ i) ∧ 0 < (F i).order ∧
      (∀ k, sizeR (fiber (col i) k) ≤ 34/100*(F i).order) ∧
      0 < 2*redMass (F i) (φ i)+edgeTotal (F i) (φ i))
    (hlim : Tendsto (fun i => x i+σ i+4*lossAt (F i) (φ i) (col i) 1/(F i).order^2) l (𝓝 0))
    {c : ℝ} (hc : c < 3/4) :
    ∀ᶠ i in l, c ≤ edgeTotal (F i) (φ i) /
      (σ i*(2*redMass (F i) (φ i)+edgeTotal (F i) (φ i))) := by
  let η := min (1/8) ((3/4-c)/5)
  have hp : 0 < η := lt_min (by norm_num) (by linarith)
  let ε := η/3360000000000000
  have he : 0 < ε := by unfold ε; positivity
  have hs : 3360000000000000*ε ≤ η := by unfold ε; linarith
  filter_upwards [h,hlim.eventually (Iio_mem_nhds (show 0 < ε^10 by positivity))] with i hi hv
  obtain ⟨d,a,b,s,g,u,n,k,m⟩ := hi
  change x i+σ i+4*lossAt (F i) (φ i) (col i) 1/(F i).order^2 < ε^10 at hv
  have t := (div_lt_iff₀ (show 0 < (F i).order^2 by positivity)).mp (show
      4*lossAt (F i) (φ i) (col i) 1/(F i).order^2 < ε^10-(x i+σ i) by linarith only [hv])
  have hnear := near_model (F i) d a b s g u n (col i) k hp (min_le_left _ _) he hs
    (by linarith only [t])
  have hcoef : c ≤ 3/4-5*η := by
    have hη : η ≤ (3/4-c)/5 := min_le_right _ _
    linarith
  apply (le_div_iff₀ (mul_pos s m)).mpr
  linarith only [hnear,mul_le_mul_of_nonneg_right hcoef (mul_pos s m).le]


end DLP.LiuBridge.TripartiteCost

#print axioms DLP.LiuBridge.TripartiteCost.srpos
#print axioms DLP.LiuBridge.TripartiteCost.av_const
#print axioms DLP.LiuBridge.TripartiteCost.av_add
#print axioms DLP.LiuBridge.TripartiteCost.av_sub
#print axioms DLP.LiuBridge.TripartiteCost.av_mul
#print axioms DLP.LiuBridge.TripartiteCost.av_le
#print axioms DLP.LiuBridge.TripartiteCost.av_abs
#print axioms DLP.LiuBridge.TripartiteCost.av_swap
#print axioms DLP.LiuBridge.TripartiteCost.pair_flip
#print axioms DLP.LiuBridge.TripartiteCost.pair_total
#print axioms DLP.LiuBridge.TripartiteCost.av_tri
#print axioms DLP.LiuBridge.TripartiteCost.by_column
#print axioms DLP.LiuBridge.TripartiteCost.column_cost
#print axioms DLP.LiuBridge.TripartiteCost.defect_nn
#print axioms DLP.LiuBridge.TripartiteCost.defect_mean
#print axioms DLP.LiuBridge.TripartiteCost.fluctuation
#print axioms DLP.LiuBridge.TripartiteCost.row_fluct
#print axioms DLP.LiuBridge.TripartiteCost.row_bound
#print axioms DLP.LiuBridge.TripartiteCost.cross_one
#print axioms DLP.LiuBridge.TripartiteCost.block_rigidity
#print axioms DLP.LiuBridge.TripartiteCost.triangle_three
#print axioms DLP.LiuBridge.TripartiteCost.dev_shift
#print axioms DLP.LiuBridge.TripartiteCost.shared_class
#print axioms DLP.LiuBridge.TripartiteCost.middle_three
#print axioms DLP.LiuBridge.TripartiteCost.centered
#print axioms DLP.LiuBridge.TripartiteCost.shifted_blocks
#print axioms DLP.LiuBridge.TripartiteCost.six_rigidity
#print axioms DLP.LiuBridge.TripartiteCost.dev_total
#print axioms DLP.LiuBridge.TripartiteCost.weighted_rigidity
#print axioms DLP.LiuBridge.TripartiteCost.block_sub
#print axioms DLP.LiuBridge.TripartiteCost.block_mono
#print axioms DLP.LiuBridge.TripartiteCost.tail_block
#print axioms DLP.LiuBridge.TripartiteCost.scaled_core
#print axioms DLP.LiuBridge.TripartiteCost.signed_mean
#print axioms DLP.LiuBridge.TripartiteCost.adjust
#print axioms DLP.LiuBridge.TripartiteCost.signed_core
#print axioms DLP.LiuBridge.TripartiteCost.fit_shift
#print axioms DLP.LiuBridge.TripartiteCost.fit_inside
#print axioms DLP.LiuBridge.TripartiteCost.joint_fit
#print axioms DLP.LiuBridge.TripartiteCost.rotate_box
#print axioms DLP.LiuBridge.TripartiteCost.sum_faces
#print axioms DLP.LiuBridge.TripartiteCost.integrate_stars
#print axioms DLP.LiuBridge.TripartiteCost.block_eq_on
#print axioms DLP.LiuBridge.TripartiteCost.actual_mass
#print axioms DLP.LiuBridge.TripartiteCost.actual_tail
#print axioms DLP.LiuBridge.TripartiteCost.capped_flip
#print axioms DLP.LiuBridge.TripartiteCost.from_rows
#print axioms DLP.LiuBridge.TripartiteCost.tripartite_ratio
#print axioms DLP.LiuBridge.TripartiteCost.loss_cont
#print axioms DLP.LiuBridge.TripartiteCost.loss_clip
#print axioms DLP.LiuBridge.TripartiteCost.optimal_model
#print axioms DLP.LiuBridge.TripartiteCost.normal_pair
#print axioms DLP.LiuBridge.TripartiteCost.normalized_model
#print axioms DLP.LiuBridge.TripartiteCost.transposed
#print axioms DLP.LiuBridge.TripartiteCost.split_rows
#print axioms DLP.LiuBridge.TripartiteCost.split_square
#print axioms DLP.LiuBridge.TripartiteCost.fit_symm
#print axioms DLP.LiuBridge.TripartiteCost.core_trial
#print axioms DLP.LiuBridge.TripartiteCost.trial_of_minimum
#print axioms DLP.LiuBridge.TripartiteCost.row_errors
#print axioms DLP.LiuBridge.TripartiteCost.denormalize
#print axioms DLP.LiuBridge.TripartiteCost.uniform_stars
#print axioms DLP.LiuBridge.TripartiteCost.loss_nonneg
#print axioms DLP.LiuBridge.TripartiteCost.error_sum
#print axioms DLP.LiuBridge.TripartiteCost.arm_budget
#print axioms DLP.LiuBridge.TripartiteCost.clipped_mean
#print axioms DLP.LiuBridge.TripartiteCost.geometry_budget
#print axioms DLP.LiuBridge.TripartiteCost.comparison_budget
#print axioms DLP.LiuBridge.TripartiteCost.integrated_budget
#print axioms DLP.LiuBridge.TripartiteCost.gap_bound
#print axioms DLP.LiuBridge.TripartiteCost.pair_share
#print axioms DLP.LiuBridge.TripartiteCost.total_share
#print axioms DLP.LiuBridge.TripartiteCost.center_cost
#print axioms DLP.LiuBridge.TripartiteCost.finite_local
#print axioms DLP.LiuBridge.TripartiteCost.sr_le
#print axioms DLP.LiuBridge.TripartiteCost.sr_mono
#print axioms DLP.LiuBridge.TripartiteCost.smaller_row
#print axioms DLP.LiuBridge.TripartiteCost.filtered_size
#print axioms DLP.LiuBridge.TripartiteCost.cross_loss
#print axioms DLP.LiuBridge.TripartiteCost.select_rows
#print axioms DLP.LiuBridge.TripartiteCost.two_labels
#print axioms DLP.LiuBridge.TripartiteCost.core_rows
#print axioms DLP.LiuBridge.TripartiteCost.product_close
#print axioms DLP.LiuBridge.TripartiteCost.local_window
#print axioms DLP.LiuBridge.TripartiteCost.price_den
#print axioms DLP.LiuBridge.TripartiteCost.fiber_label
#print axioms DLP.LiuBridge.TripartiteCost.fiber_contains
#print axioms DLP.LiuBridge.TripartiteCost.all_colors
#print axioms DLP.LiuBridge.TripartiteCost.fiber_sizes
#print axioms DLP.LiuBridge.TripartiteCost.miss_count
#print axioms DLP.LiuBridge.TripartiteCost.mixed_rate
#print axioms DLP.LiuBridge.TripartiteCost.core_label
#print axioms DLP.LiuBridge.TripartiteCost.core_partition
#print axioms DLP.LiuBridge.TripartiteCost.exceptional_size
#print axioms DLP.LiuBridge.TripartiteCost.powers_small
#print axioms DLP.LiuBridge.TripartiteCost.core_sizes
#print axioms DLP.LiuBridge.TripartiteCost.local_slope
#print axioms DLP.LiuBridge.TripartiteCost.same_count
#print axioms DLP.LiuBridge.TripartiteCost.scale_control
#print axioms DLP.LiuBridge.TripartiteCost.agreement
#print axioms DLP.LiuBridge.TripartiteCost.quarter
#print axioms DLP.LiuBridge.TripartiteCost.positive_optimum
#print axioms DLP.LiuBridge.TripartiteCost.scale_price
#print axioms DLP.LiuBridge.TripartiteCost.near_model
#print axioms DLP.LiuBridge.TripartiteCost.eventual_local_slope
-- FINAL-RIGIDITY
