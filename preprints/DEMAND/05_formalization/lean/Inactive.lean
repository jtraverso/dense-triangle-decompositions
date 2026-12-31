module
public import Mathlib.Tactic
public import DLP.LocalCounts
public import PublishedEdwards
public import Projection
public import Marginal
public import Separation

open Finset Classical
noncomputable section
namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

/- Finite form of the exclusion of a second, inactive level (SATURACION §5).
   All prices, loads and edge totals use the conventions of Projection. -/
open O6

@[expose] public def level (w : Sym2 V → ℝ) (u : V) := starLoad C w u ^ 3

@[expose] public def redMass (φ : Sym2 V → ℝ) :=
  edgeTotal C (fun e => max (-φ e) 0)

@[expose] public def rowSlack (φ w : Sym2 V → ℝ) (z : V) :=
  starLoad C (starSlack C φ w) z

@[expose] public def budget (φ w : Sym2 V → ℝ) (σ : ℝ) :=
  2*edgeTotal C φ - σ*C.order*cubeMass C w

@[expose] public def outsideMass (w : Sym2 V → ℝ) (δ : ℝ) :=
  ∑ u, level C w u * outside C w δ u

@[expose] public def outsideCount (w : Sym2 V → ℝ) (δ : ℝ) :=
  ∑ u, outside C w δ u

@[expose] public def levelError (w : Sym2 V → ℝ) :=
  ∑ u, |C.order * level C w u - cubeMass C w|

omit [DecidableEq V] in
private lemma level_nn {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) (u : V) :
    0 ≤ level C w u := pow_nonneg (sum_nonneg fun _ _ => hw _) 3

omit [DecidableEq V] in
private lemma swap_sum (f : V → V → ℝ) :
    (∑ u, ∑ v ∈ C.nbrs u, f v u) = ∑ u, ∑ v ∈ C.nbrs u, f u v := by
  simp only [Complex.nbrs,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : C.graph.Adj u v
  · simp [h,h.symm]
  simp [h,show ¬ C.graph.Adj v u from fun he => h he.symm]

omit [DecidableEq V] in
private lemma sum_red {φ w : Sym2 V → ℝ}
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v)) :
    redMass C φ ≤ ∑ u, level C w u * C.redDegree φ u := by
  let f (u v : V) := if φ s(u,v) < 0 then level C w u else 0
  have row (u : V) : (∑ v ∈ C.nbrs u, f u v) = level C w u * C.redDegree φ u := by
    unfold f Complex.redDegree Complex.redNbrs
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have h : (∑ u, ∑ v ∈ C.nbrs u, max (-φ s(u,v)) 0) ≤
      ∑ u, ∑ v ∈ C.nbrs u, (f u v + f v u) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v hv => ?_
    have hu : 0 ≤ level C w u + level C w v + φ s(u,v) := hs u v (C.mem_nbrs.mp hv)
    unfold f
    rw [show s(v,u)=s(u,v) from Sym2.eq_swap]
    split <;> apply max_le <;> linarith
  simp only [sum_add_distrib] at h
  rw [swap_sum C f] at h
  simp_rw [row] at h
  unfold redMass edgeTotal
  linarith only [h]

private def deficit (w : Sym2 V → ℝ) (δ Q : ℝ) (u : V) :=
  max 0 (Q - ((levelNeighbors C w δ u).card : ℝ))

omit [DecidableEq V] in
private lemma close_volume {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {δ : ℝ} (hd : 0 < δ) (Q : ℝ) (u : V) :
    Q * level C w u ≤ cubeMass C w + 2*δ*C.order*level C w u +
      deficit C w δ Q u * level C w u := by
  let N := levelNeighbors C w δ u
  let y := level C w
  have yn : ∀ v, 0 ≤ y v := level_nn C hw
  have h (v : V) (hv : v ∈ N) : y u ≤ y v + 2*δ*y u := by
    rcases le_total (y u) (y v) with h|h
    · exact le_add_of_le_of_nonneg h (mul_nonneg (by positivity) (yn u))
    rcases (add_nonneg (yn u) (yn v)).eq_or_lt with hz|hz
    · linarith [yn u,yn v,mul_nonneg hd.le (yn u)]
    have hh : |y u-y v|/(y u+y v) < δ := (mem_filter.mp hv).2
    linarith only [(div_lt_iff₀ hz).mp hh, le_abs_self (y u-y v),
      mul_le_mul_of_nonneg_left h hd.le]
  have hs := sum_le_sum (s := N) h
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have hcard : (N.card : ℝ) ≤ C.order := Nat.cast_le.mpr (card_le_univ _)
  have hsum : ∑ v ∈ N, y v ≤ cubeMass C w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => yn v)
  have hg : Q - N.card ≤ deficit C w δ Q u := le_max_right _ _
  change Q*y u ≤ cubeMass C w + 2*δ*C.order*y u + deficit C w δ Q u*y u
  linarith only [hs,hsum,mul_le_mul_of_nonneg_right hg (yn u),
    mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity : 0 ≤ 2*δ) (yn u))]

private lemma deficit_total {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {δ Q : ℝ} (hQ : Q ≤ C.order)
    (hl : ∀ u v, C.graph.Adj u v → Q ≤ ((C.link u v).card : ℝ)) :
    (∑ u, deficit C w δ Q u * level C w u) ≤
      thirdTail C w δ + 2*C.order*variation C w := by
  let D := deficit C w δ Q
  have point (u v : V) (h : C.graph.Adj u v) :
      D u * sampleMass C w s(u,v) ≤
       ∑ z ∈ C.link u v, if δ ≤ sep (starLoad C w u) (starLoad C w z)
         then sampleMass C w s(u,v) else 0 := by
    have hn : 0 ≤ sampleMass C w s(u,v) :=
      mul_nonneg (hw _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    let A := levelNeighbors C w δ u
    have hd : D u ≤ (((C.link u v) \ A).card : ℝ) := by
      apply max_le (by positivity)
      have h1 := card_sdiff_lower (C.link u v) A
      change Q - A.card ≤ _
      linarith only [h1,hl u v h]
    refine (mul_le_mul_of_nonneg_right hd hn).trans ?_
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
  have hf : (∑ u, D u * fairMass C w u) ≤ thirdTail C w δ := by
    have h := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := C.nbrs u)
      fun v hv => point u v (C.mem_nbrs.mp hv)
    simp only [← mul_sum] at h
    unfold thirdTail fairMass starLoad
    unfold starLoad at h
    simp_rw [← mul_div_assoc,← sum_div]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have h (u : V) : D u * level C w u ≤ D u * fairMass C w u +
      C.order * |fairMass C w u - level C w u| := by
    have hn : 0 ≤ D u := le_max_left _ _
    have hb : D u ≤ C.order := max_le C.order_nonneg
      (sub_le_self _ (Nat.cast_nonneg _ ) |>.trans hQ)
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (fairMass C w u-level C w u)) hn,
      mul_le_mul_of_nonneg_right hb (abs_nonneg (fairMass C w u-level C w u))]
  have ht := sum_le_sum (s := univ) fun u _ => h u
  rw [sum_add_distrib,← mul_sum] at ht
  unfold variation
  unfold level at ht ⊢
  unfold D at ht hf
  linarith only [ht,hf]

private lemma red_link {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {z u : V} (hzu : C.graph.Adj z u) :
    level C w u * C.redDegree φ u ≤ (d₁+d₂)*C.order * level C w u +
      C.order * starSlack C φ w s(z,u) + rowSlack C φ w z := by
  let A := C.redLeft φ u z
  let s₀ := starSlack C φ w
  have point (v : V) (hv : v ∈ A) : level C w u ≤ s₀ s(z,u) + s₀ s(z,v) := by
    obtain ⟨ht,hneg⟩ := C.mem_redLeft φ |>.mp hv
    have h : 0 ≤ φ s(z,u) + φ s(z,v) + φ s(u,v) :=
      hφ z u v ((C.tri_swap_left u z v).mp ht)
    change level C w u ≤ (level C w z + level C w u + φ s(z,u)) +
      (level C w z + level C w v + φ s(z,v))
    linarith [level_nn C hw z,level_nn C hw v]
  have h1 := sum_le_sum (s := A) point
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h1
  have h2 : (∑ v ∈ A, s₀ s(z,v)) ≤ rowSlack C φ w z := by
    have sub : A ⊆ C.nbrs z := fun v hv =>
      C.mem_nbrs.mpr (C.tri_adj ((C.mem_redLeft φ).mp hv).1).2.2
    exact sum_le_sum_of_subset_of_nonneg sub (fun v hv _ => hs _ _ (C.mem_nbrs.mp hv))
  have h3 : (A.card : ℝ) ≤ C.order := Nat.cast_le.mpr (card_le_univ _)
  have h4 : C.redDegree φ u - (d₁+d₂)*C.order ≤ A.card :=
    C.redLeft_card_lower_raw φ hd hzu.symm
  unfold s₀ at h1 h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (hs z u hzu),
    mul_le_mul_of_nonneg_right h4 (level_nn C hw u)]

/-- A pointwise lower bound on the slack of every row, obtained without
    choosing a typical vertex or a subsequence. -/
public theorem row_price {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {δ : ℝ} (hδ : 0 < δ) (z : V) :
    redMass C φ ≤ (2*d₁+d₂+2*δ)*C.order*cubeMass C w +
      degreeLoss C w d₁ + thirdTail C w δ + 2*C.order*variation C w +
      2*C.order*rowSlack C φ w z := by
  let Q := (1-2*d₁-d₂)*C.order
  let D := deficit C w δ Q
  let y := level C w
  let R := rowSlack C φ w z
  let p (u : V) := if u ∈ C.nbrs z then C.order*starSlack C φ w s(z,u) else cubeMass C w
  have hny := level_nn C hw
  have hn : 0 ≤ C.order := C.order_nonneg
  have hY : 0 ≤ cubeMass C w := sum_nonneg fun u _ => hny u
  have hr : 0 ≤ R := sum_nonneg fun v hv => hs z v (C.mem_nbrs.mp hv)
  have pq : Q ≤ C.order := by
    unfold Q
    linarith only [mul_nonneg hd₁ hn,mul_nonneg hd₂ hn]
  have hD := deficit_total C (δ := δ) hw pq (fun u v h => C.link_card_lower hd h)
  have hp : ∑ u, p u ≤ C.order*R + d₁*C.order*cubeMass C w := by
    have h (u : V) : p u = (if u ∈ C.nbrs z then
        C.order*starSlack C φ w s(z,u) - cubeMass C w else 0) + cubeMass C w := by
      unfold p
      split <;> ring
    simp_rw [h]
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
      ← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ]
    change C.order * R - C.degree z * cubeMass C w + C.order * cubeMass C w ≤ _
    linarith only [mul_le_mul_of_nonneg_right (hd.degree z) hY]
  have point (u : V) : y u * C.redDegree φ u ≤
      (d₁+d₂+2*δ)*C.order*y u + y u * excess C d₁ u + D u*y u + p u + R := by
    have hy : 0 ≤ y u := hny u
    unfold p
    split
    · rename_i hu
      have h := red_link C hd hφ hw hs (C.mem_nbrs.mp hu)
      have hx : 0 ≤ excess C d₁ u := sub_nonneg.mpr (hd.degree u)
      have h0 : 0 ≤ D u := le_max_left _ _
      change y u*C.redDegree φ u ≤ (d₁+d₂)*C.order*y u +
        C.order*starSlack C φ w s(z,u) + R at h
      linarith only [h,mul_nonneg hy hx,mul_nonneg h0 hy,mul_nonneg (mul_nonneg hδ.le hn) hy]
    · have hrD : C.redDegree φ u ≤ C.degree u :=
        Nat.cast_le.mpr (card_le_card (C.redNbrs_subset_nbrs φ u))
      have hc := close_volume C hw hδ Q u
      change Q * y u ≤ cubeMass C w + 2*δ*C.order*y u + D u*y u at hc
      unfold excess
      unfold Q at hc
      linarith only [hc,hr,mul_le_mul_of_nonneg_left hrD hy]
  have H := sum_le_sum (s := univ) fun u _ => point u
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at H
  have h0 := sum_red C hs
  change (∑ u, y u * C.redDegree φ u) ≤
    (d₁+d₂+2*δ)*C.order*cubeMass C w + degreeLoss C w d₁ + (∑ u, D u*y u) +
    (∑ u, p u) + C.order*R at H
  unfold D y R at H
  unfold R at hp
  linarith only [H,h0,hp,hD]

/-- Indicator of the vertices of level at most θ times the mean. -/
@[expose] public def light (w : Sym2 V → ℝ) (θ : ℝ) (u : V) : ℝ :=
  if C.order * level C w u ≤ θ * cubeMass C w then 1 else 0

private def inside (l : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => l u * l v,by intro u v; exact mul_comm _ _⟩

omit [DecidableEq V] in
private lemma light_range (w : Sym2 V → ℝ) (θ : ℝ) (u : V) :
    0 ≤ light C w θ u ∧ light C w θ u ≤ 1 := by
  unfold light
  split <;> norm_num

omit [DecidableEq V] in
private lemma light_fair {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    C.order * (∑ u, starLoad C (sampleMass C w) u * light C w θ u) ≤
      2*C.order*(θ*cubeMass C w + variation C w) := by
  have hY : 0 ≤ cubeMass C w := sum_nonneg fun u _ => level_nn C hw u
  have h := (abs_le.mp (fair_test C w _ (light_range C w θ))).2
  have bound (u : V) : C.order*(starLoad C w u^3 * light C w θ u) ≤ θ*cubeMass C w := by
    unfold light
    split
    · rwa [mul_one]
    · rw [mul_zero,mul_zero]
      exact mul_nonneg hθ hY
  have hc := sum_le_sum (s := univ) fun u _ => bound u
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hc
  change _ ≤ C.order * (θ*cubeMass C w) at hc
  unfold fairMass at h
  simp_rw [div_mul_eq_mul_div,← sum_div] at h
  linarith only [hc,mul_le_mul_of_nonneg_left h C.order_nonneg]

omit [DecidableEq V] in
private lemma low_high {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {θ : ℝ} {u v : V} (hu : C.order * level C w u ≤ θ*cubeMass C w)
    (hv : ¬ C.order * level C w v ≤ 3*θ*cubeMass C w) :
    1/2 ≤ sep (starLoad C w u) (starLoad C w v) := by
  have h : 3*level C w u < level C w v :=
    lt_of_mul_lt_mul_left (show C.order * (3*level C w u) < C.order * level C w v by
      linarith only [hu,hv]) C.order_nonneg
  have hp : 0 < level C w u + level C w v := by linarith [level_nn C hw u]
  change 1/2 ≤ |level C w u - level C w v| / (level C w u + level C w v)
  exact (le_div_iff₀ hp).mpr (by linarith [neg_le_abs (level C w u - level C w v)])

omit [DecidableEq V] in
private lemma light_split {φ w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hs : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v))
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (∑ u, light C w θ u * rowSlack C φ w u) ≤
      2 * edgeTotal C (fun e => inside (light C w (3*θ)) e * starSlack C φ w e) +
      2 * distantSlack C φ w (1/2) := by
  have hY : 0 ≤ cubeMass C w := sum_nonneg fun u _ => level_nn C hw u
  unfold edgeTotal distantSlack rowSlack starLoad
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u _ => sum_le_sum fun v hv => ?_
  have hn := hs _ _ (C.mem_nbrs.mp hv)
  change light C w θ u * starSlack C φ w s(u,v) ≤
    light C w (3*θ) u * light C w (3*θ) v * starSlack C φ w s(u,v) +
      (if 1/2 ≤ sep (starLoad C w u) (starLoad C w v) then starSlack C φ w s(u,v) else 0)
  by_cases hu : C.order * level C w u ≤ θ*cubeMass C w
  · have hu' : C.order * level C w u ≤ 3*θ*cubeMass C w := by
      linarith only [hu,mul_nonneg hθ hY]
    by_cases hv' : C.order * level C w v ≤ 3*θ*cubeMass C w
    · simp only [light,hu,hu',hv',↓reduceIte,one_mul]
      split <;> linarith
    · rw [ite_eq_left (low_high C hw hu hv')]
      simp [light,hu,hu',hv']
  · rw [show light C w θ u = 0 by simp [light,hu],zero_mul]
    exact add_nonneg (mul_nonneg (mul_nonneg (light_range C w _ u).1
      (light_range C w _ v).1) hn) (by split <;> first | exact hn | exact le_rfl)

/-- Total slack in the low rows. The comparison uses the larger cutoff 3θ
    internally, so no gap between consecutive vertex levels is required. -/
public theorem light_budget {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (∑ u, light C w θ u * rowSlack C φ w u) ≤
      865*budget C φ w σ + 6*C.order*(3*θ*cubeMass C w + variation C w) := by
  have hl := light_range C w (3*θ)
  have hi := internal_slack C hd hs hr hφ hw hk _ (inside (light C w (3*θ)))
    (fun u => (hl u).1) (by
      intro u v _
      change light C w (3*θ) u * light C w (3*θ) v ≤ 1 ∧ _
      have h := mul_le_of_le_one_right (hl u).1 (hl v).2
      exact ⟨h.trans (hl u).2,h⟩)
  have hp := light_fair C hw (show 0 ≤ 3*θ by positivity)
  have hn : ∀ u v, C.graph.Adj u v → 0 ≤ starSlack C φ w s(u,v) :=
    fun u v h => (hk u v h).1
  have h1 := light_split C hw hn hθ
  have h2 := distant_bound C hn (show (0:ℝ) ≤ 1/2 by norm_num)
  have h3 := separation_budget C hd hs hr hφ hw hk
  unfold budget cubeMass
  unfold cubeMass at hp
  linarith only [hi,hp,h1,h2,h3]

omit [DecidableEq V] in
private lemma out_range (w : Sym2 V → ℝ) (δ : ℝ) (u : V) :
    0 ≤ outside C w δ u ∧ outside C w δ u ≤ 1 := by
  unfold outside
  split <;> norm_num

omit [DecidableEq V] in
private lemma out_count {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {θ : ℝ} (ht : 0 ≤ θ) (δ : ℝ) :
    θ*cubeMass C w * outsideCount C w δ ≤ C.order*outsideMass C w δ +
      θ*cubeMass C w * ∑ u, light C w θ u := by
  unfold outsideMass outsideCount
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  obtain ⟨h0,h1⟩ := out_range C w δ u
  have hy : 0 ≤ cubeMass C w := sum_nonneg fun u _ => level_nn C hw u
  unfold light
  split
  · exact (mul_le_of_le_one_right (mul_nonneg ht hy) h1).trans
      (by
        rw [mul_one]
        exact le_add_of_nonneg_left (mul_nonneg C.order_nonneg (mul_nonneg (level_nn C hw u) h0)))
  · rename_i h
    linarith only [mul_le_mul_of_nonneg_right (lt_of_not_ge h).le h0]

/-- A lower bound on every row forces few low-level vertices, even
    when their share of the cubic mass is arbitrarily small. -/
public theorem inactive_count {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0)
    {θ τ : ℝ} (ht : 0 ≤ θ) (hτ : 0 ≤ τ)
    (hrow : ∀ z, τ*cubeMass C w ≤ rowSlack C φ w z) (δ : ℝ) :
    τ*θ*cubeMass C w * outsideCount C w δ ≤ τ*C.order*outsideMass C w δ +
      θ*(865*budget C φ w σ + 6*C.order*(3*θ*cubeMass C w + variation C w)) := by
  have h := sum_le_sum (s := univ) fun u _ =>
    mul_le_mul_of_nonneg_left (hrow u) (light_range C w θ u).1
  rw [← sum_mul] at h
  have h1 := h.trans (light_budget C hd hs hr hφ hw hk ht)
  linarith only [mul_le_mul_of_nonneg_left (out_count C hw ht δ) hτ,
    mul_le_mul_of_nonneg_left h1 ht]

omit [DecidableEq V] in
private lemma pair_error {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {δ : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1) (u v : V) :
    |level C w u - level C w v| ≤
      2*δ*(level C w u + level C w v) +
      (level C w u + level C w v)*outside C w δ u +
      (level C w u + level C w v)*outside C w δ v := by
  have hu := level_nn C hw u
  have hv := level_nn C hw v
  have hn := add_nonneg hu hv
  have hp := mul_nonneg (show 0 ≤ 2*δ by positivity) hn
  have hab : |level C w u-level C w v| ≤ level C w u+level C w v :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have dich (i : V) : outside C w δ i = 0 ∨ outside C w δ i = 1 := by
    unfold outside
    split <;> simp
  rcases dich u with h|h
  · rcases dich v with h'|h'
    · simp only [h,h',mul_zero,add_zero]
      rcases hn.eq_or_lt with he|he
      · linarith
      have hh : |level C w u - level C w v|/(level C w u+level C w v) < 2*δ :=
        band_pair C hw hd h1 h h'
      exact ((div_lt_iff₀ he).mp hh).le
    · rw [h,h']; linarith
  · rw [h]
    linarith [mul_nonneg hn (out_range C w δ v).1]

omit [DecidableEq V] in
public theorem level_comparison {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {δ : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1) :
    levelError C w ≤ 4*δ*C.order*cubeMass C w + 2*C.order*outsideMass C w δ +
      2*cubeMass C w * outsideCount C w δ := by
  let y := level C w
  let f := outside C w δ
  have sy : ∑ u, y u = cubeMass C w := rfl
  have sf : ∑ u, f u = outsideCount C w δ := rfl
  have sm : ∑ u, y u * f u = outsideMass C w δ := rfl
  have point (u : V) : |C.order*y u - cubeMass C w| ≤
      2*δ*(C.order*y u + cubeMass C w) +
      (C.order*y u + cubeMass C w)*f u + (y u*outsideCount C w δ + outsideMass C w δ) := by
    have h : (∑ v, |y u - y v|) ≤
        ∑ v, (2*δ*(y u+y v)+(y u+y v)*f u+(y u+y v)*f v) :=
      sum_le_sum fun v _ => pair_error C hw hd h1 u v
    have he : (∑ v, (y u-y v)) = C.order*y u - cubeMass C w := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sy,card_univ]; rfl
    rw [← he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply h.trans
    simp only [add_mul,sum_add_distrib,← mul_sum,← sum_mul,sum_const,
      nsmul_eq_mul,card_univ,Complex.order,sy,sf,sm]
    apply le_of_eq
    ring
  have h := sum_le_sum (s := univ) fun u _ => point u
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,← sum_mul,
    sum_const,nsmul_eq_mul,card_univ,sy,sf,sm] at h
  change (∑ u, |C.order*y u - cubeMass C w|) ≤ _
  unfold Complex.order at h ⊢
  linarith only [h]

private lemma small_losses {d₁ d₂ σ R θ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0)
    (ht : 0 < θ) (ht1 : θ ≤ 1/2)
    (hR : 0 < R) (hN : R ≤ C.order)
    (hb : 945 * budget C φ w σ ≤ θ^10 * R * cubeMass C w) :
    865 * budget C φ w σ ≤ θ*C.order*cubeMass C w ∧
    degreeLoss C w d₁ ≤ θ*C.order*cubeMass C w ∧
    variation C w ≤ θ*cubeMass C w ∧
    thirdTail C w (4*θ^2) ≤ θ*C.order*cubeMass C w ∧
    ((∀ u v, C.graph.Adj u v → C.order/2 + R ≤ ((C.link u v).card : ℝ)) →
      outsideMass C w (4*θ^2) ≤ 2*θ^2*cubeMass C w) := by
  let Y := cubeMass C w
  let B := budget C φ w σ
  let n := C.order
  have hn : 0 < n := hR.trans_le hN
  have hy : 0 ≤ Y := sum_nonneg fun u _ => level_nn C hw u
  have hdeg := degree_budget C hd hs hr hφ hw hk
  have hd0 : 0 ≤ degreeLoss C w d₁ := sum_nonneg fun u _ =>
    mul_nonneg (level_nn C hw u) (sub_nonneg.mpr (hd.degree u))
  have ha : 0 ≤ remainder C w := by
    unfold remainder edgeTotal
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_) (by norm_num)
    exact mul_nonneg (hw _) (by simp only [edgeDefect, Sym2.lift_mk]; positivity)
  have hD : degreeLoss C w d₁ + n*remainder C w /432 ≤ B := by
    unfold n B budget
    linarith only [hdeg]
  have hb0 : 0 ≤ B := by linarith only [hd0,hD,mul_nonneg hn.le ha]
  have bound (k : ℕ) (hk : k ≤ 10) : 945*B ≤ θ^k*n*Y := by
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hy)
    exact mul_le_mul (pow_le_pow_of_le_one ht.le (by linarith) hk) hN hR.le (by positivity)
  have hB : 865*B ≤ θ*n*Y := by linarith only [hb0,bound 1 (by decide)]
  have ht2 : θ^2 ≤ 1/4 := by nlinarith
  refine ⟨hB,?_,?_,?_,?_⟩
  · linarith only [hB,hD,mul_nonneg hn.le ha,hb0]
  · have hA : remainder C w ≤ θ^4 * Y := by
      apply le_of_mul_le_mul_left _ hn
      linarith only [hD,hd0,hb0,bound 4 (by decide)]
    have hV := variation_young C hw ht.le
    change _ ≤ 3*θ^4*Y + remainder C w at hV
    apply le_of_mul_le_mul_left _ (pow_pos ht 3)
    change θ^3 * variation C w ≤ θ^3 * (θ*Y)
    linarith only [hV,hA]
  · have hT := third_budget C hd hs hr hφ hw hk (pow_pos ht 2) ht2
    change (θ^2)^4 * thirdTail C w (4*θ^2) ≤ 918*B at hT
    apply le_of_mul_le_mul_left _ (pow_pos ht 8)
    change θ^8 * thirdTail C w (4*θ^2) ≤ θ^8 * (θ*n*Y)
    linarith only [hT,hb0,bound 9 (by decide)]
  · intro hl
    have hM := band_budget C hd hs hr hφ hw hk (pow_pos ht 2) ht2 hR.le hN hl
    change (θ^2)^4*R*(outsideMass C w (4*θ^2)-θ^2*Y) ≤ 945*B at hM
    apply le_of_mul_le_mul_left _ (mul_pos (pow_pos ht 8) hR)
    change θ^8*R*outsideMass C w (4*θ^2) ≤ θ^8*R*(2*θ^2*Y)
    change 945*B ≤ θ^10*R*Y at hb
    linarith only [hM,hb]

/-- Finite exclusion of an inactive level. The surplus in negative price mass
    is measured on the scale nY, without any rescaling of the optimizer. -/
public theorem inactive_exclusion {d₁ d₂ σ R θ τ : ℝ} (hd : C.Dense d₁ d₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ w : Sym2 V → ℝ} (hφ : C.Covered φ) (hw : ∀ e, 0 ≤ w e)
    (hk : ∀ u v, C.graph.Adj u v →
      0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0)
    (ht : 0 < θ) (hτ : 8*θ ≤ τ) (hτ1 : τ ≤ 1)
    (hR : 0 < R) (hN : R ≤ C.order)
    (hl : ∀ u v, C.graph.Adj u v → C.order/2 + R ≤ ((C.link u v).card : ℝ))
    (hY : 0 < cubeMass C w)
    (hb : 945 * budget C φ w σ ≤ θ^10 * R * cubeMass C w)
    (hp : (1/2+3*τ)*C.order*cubeMass C w ≤ redMass C φ) :
    τ*outsideCount C w (4*θ^2) ≤ 27*θ*C.order ∧
    τ*levelError C w ≤ 64*θ*C.order*cubeMass C w := by
  have ht1 : θ ≤ 1/2 := by linarith
  have ht2 : θ^2 ≤ θ/2 := by nlinarith
  have htau : 0 < τ := by linarith
  have hn := hR.trans_le hN
  have hy := mul_pos hn hY
  obtain ⟨hB,hD,hV,hT,hM0⟩ := small_losses C hd hs hr hφ hw hk ht ht1 hR hN hb
  have hM := hM0 hl
  have rows (z : V) : τ*cubeMass C w ≤ rowSlack C φ w z := by
    have hu := row_price C hd hd₁ hd₂ hφ hw (fun u v h => (hk u v h).1)
      (show 0 < 4*θ^2 by positivity) z
    have h0 : 2*d₁+d₂+2*(4*θ^2)+4*θ ≤ 1/2+τ := by linarith
    apply le_of_mul_le_mul_left _ hn
    linarith only [hu,hp,hT,hD,mul_le_mul_of_nonneg_left hV hn.le,
      mul_le_mul_of_nonneg_right h0 hy.le]
  have hi := inactive_count C hd hs hr hφ hw hk ht.le htau.le rows (4*θ^2)
  have hn1 : τ*outsideCount C w (4*θ^2) ≤ 27*θ*C.order := by
    apply le_of_mul_le_mul_left _ (mul_pos ht hY)
    linarith only [hi,mul_le_mul_of_nonneg_left hB ht.le,
      mul_le_mul_of_nonneg_left hM (mul_pos htau hn).le,
      mul_le_mul_of_nonneg_left hV (mul_pos ht hn).le,
      mul_le_mul_of_nonneg_right hτ1 (show 0 ≤ θ^2*C.order*cubeMass C w by positivity)]
  refine ⟨hn1,?_⟩
  have hE := level_comparison C hw (show 0 < 4*θ^2 by positivity) (by linarith)
  have hτθ : τ*θ^2 ≤ θ/2 := (mul_le_of_le_one_left (sq_nonneg _) hτ1).trans ht2
  linarith only [mul_le_mul_of_nonneg_left hE htau.le,
    mul_le_mul_of_nonneg_left hM (mul_pos htau hn).le,
    mul_le_mul_of_nonneg_left hn1 hY.le,mul_le_mul_of_nonneg_right hτθ hy.le]

omit [DecidableEq V] in
private lemma unweight (w : Sym2 V → ℝ) (f : V → ℝ) (hf : ∀ u, 0 ≤ f u ∧ f u ≤ C.order) :
    |C.order * (∑ u, level C w u * f u) - cubeMass C w * (∑ u, f u)| ≤
      C.order * levelError C w := by
  unfold levelError
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [← mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (hf u).1,mul_comm C.order (|_|)]
  exact mul_le_mul_of_nonneg_left (hf u).2 (abs_nonneg _)

/-- A putative price below slope 1/(2+13τ) forces uniform cubic levels,
    nearly minimal degrees and many red edges. All estimates are finite. -/
public theorem near_slope_uniform {d₁ d₂ σ θ τ : ℝ} (hd : C.Dense d₁ d₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hs : 0 < σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (hp0 : 0 < redMass C φ)
    (ht : 0 < θ) (hτ : 8*θ ≤ τ) (hτ1 : τ ≤ 1) (hsmall : 945*σ ≤ θ^10*τ)
    (hprice : (2+13*τ)*edgeTotal C φ ≤ σ*(2*redMass C φ+edgeTotal C φ)) :
    4*τ ≤ d₂ ∧
    τ * (∑ u, excess C d₁ u) ≤ 65*θ*C.order^2 ∧
    ((1/2+3*τ)*τ-64*θ)*C.order^2 ≤ τ * (∑ u, C.redDegree φ u) ∧
    ∃ w : Sym2 V → ℝ, (∀ e, 0 ≤ w e) ∧
      (∀ u v, ¬ C.graph.Adj u v → w s(u,v) = 0) ∧
      (∀ b : Sym2 V → ℝ, (∀ e, 0 ≤ b e) → originalPotential C φ b ≤ originalPotential C φ w) ∧
      (∀ u v, C.graph.Adj u v →
        0 ≤ starSlack C φ w s(u,v) ∧ w s(u,v)*starSlack C φ w s(u,v) = 0) ∧
      0 < cubeMass C w ∧
      variation C w ≤ θ*cubeMass C w ∧
      τ*outsideCount C w (4*θ^2) ≤ 27*θ*C.order ∧
      τ*levelError C w ≤ 64*θ*C.order*cubeMass C w ∧
      τ*C.order*redMass C φ ≤ τ*cubeMass C w*(∑ u, C.redDegree φ u) +
        64*θ*C.order^2*cubeMass C w := by
  obtain ⟨w,hw,off,opt,hk,hQ⟩ := projected_quartic C hd hs.le hr φ hφ
  have ht1 : θ ≤ 1/2 := by linarith
  have htau : 0 < τ := by linarith
  have hστ : σ ≤ τ := by
    linarith only [hs,hsmall,mul_le_of_le_one_left htau.le
      (show θ^10 ≤ 1 from pow_le_one₀ ht.le (by linarith))]
  have hred := sum_red C (φ := φ) (w := w) fun u v h => (hk u v h).1
  have hP : redMass C φ ≤ C.order * cubeMass C w := by
    refine hred.trans ?_
    unfold cubeMass
    rw [mul_comm,sum_mul]
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
      (C.redDegree_lt_order φ u).le (level_nn C hw u)
  have hny := hp0.trans_le hP
  have hY := pos_of_mul_pos_right hny C.order_nonneg
  have hn := pos_of_mul_pos_left hny hY.le
  have ha : 0 ≤ remainder C w := by
    unfold remainder edgeTotal
    refine div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_) (by norm_num)
    exact mul_nonneg (hw _) (by simp only [edgeDefect, Sym2.lift_mk]; positivity)
  change C.order/2 * (σ*cubeMass C w + remainder C w/432) ≤ edgeTotal C φ at hQ
  have hlow : σ*C.order*cubeMass C w ≤ 2*edgeTotal C φ := by
    linarith only [hQ,mul_nonneg hn.le ha]
  have hΔ : 0 ≤ edgeTotal C φ := by linarith only [hlow,mul_pos hs hny]
  have hrat : (2+12*τ)*edgeTotal C φ ≤ 2*σ*redMass C φ := by
    linarith only [hprice,mul_le_mul_of_nonneg_right hστ hΔ]
  have hp : (1/2+3*τ)*C.order*cubeMass C w ≤ redMass C φ := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hrat,mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2+12*τ by positivity)]
  have hb : 945*budget C φ w σ ≤ θ^10*(τ*C.order)*cubeMass C w := by
    unfold budget
    linarith only [hrat,mul_nonneg htau.le hΔ,mul_le_mul_of_nonneg_left hP hs.le,
      mul_le_mul_of_nonneg_right hsmall hny.le]
  have hR := mul_pos htau hn
  have hN := mul_le_of_le_one_left hn.le hτ1
  obtain ⟨_,hD,hV,_,_⟩ := small_losses C hd hs.le hr hφ hw hk ht ht1 hR hN hb
  have hbase : 4*τ ≤ d₂ := by
    have hu := price_mass_bound C hd hφ hw hk
    change 2*redMass C φ ≤ _ at hu
    apply le_of_mul_le_mul_right _ hny
    linarith only [hu,hp,mul_le_mul_of_nonneg_left hV hn.le,
      mul_le_mul_of_nonneg_right hτ hny.le,mul_nonneg ht.le hny.le]
  have hl (u v : V) (h : C.graph.Adj u v) :
      C.order/2 + τ*C.order ≤ ((C.link u v).card : ℝ) := by
    refine le_trans ?_ (C.link_card_lower hd h)
    linarith only [mul_le_mul_of_nonneg_right
      (show 1/2+τ ≤ 1-2*d₁-d₂ by linarith) hn.le]
  obtain ⟨ho,he⟩ := inactive_exclusion C hd hd₁ hd₂ hs.le hr hφ hw hk ht hτ hτ1 hR hN hl hY hb hp
  have heu := mul_le_mul_of_nonneg_left he hn.le
  have hdg := unweight C w (excess C d₁) fun u => by
    refine ⟨sub_nonneg.mpr (hd.degree u),?_⟩
    have hu : C.degree u ≤ C.order := Nat.cast_le.mpr (card_le_univ _)
    unfold excess
    exact (sub_le_self _ (mul_nonneg (by linarith) hn.le)).trans hu
  have hsum : τ * (∑ u, excess C d₁ u) ≤ 65*θ*C.order^2 := by
    have h := (abs_le.mp hdg).1
    change _ ≤ C.order * degreeLoss C w d₁ - _ at h
    apply le_of_mul_le_mul_left _ hY
    linarith only [heu,mul_le_mul_of_nonneg_left h htau.le,
      mul_le_mul_of_nonneg_left hD hR.le,
      mul_le_mul_of_nonneg_right hτ1 (show 0 ≤ θ*C.order^2*cubeMass C w by positivity)]
  have hu := unweight C w (C.redDegree φ) fun u =>
    ⟨C.redDegree_nonneg φ u,(C.redDegree_lt_order φ u).le⟩
  have hpr : τ*C.order*redMass C φ ≤ τ*cubeMass C w*(∑ u, C.redDegree φ u) +
      64*θ*C.order^2*cubeMass C w := by
    linarith only [heu,mul_le_mul_of_nonneg_left (abs_le.mp hu).2 htau.le,
      mul_le_mul_of_nonneg_left hred hR.le]
  refine ⟨hbase,hsum,?_,w,hw,off,opt,hk,hY,hV,ho,he,hpr⟩
  apply le_of_mul_le_mul_left _ hY
  linarith only [hpr,mul_le_mul_of_nonneg_left hp hR.le]

/-- Edwards' bound applies to the entire negative support of a covered
    price, even when its values on the support vary from edge to edge. -/
public theorem edwards_red {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hd₂ : 0 ≤ d₂)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ)
    (hred : C.order^2/2 < ∑ u, C.redDegree φ u) :
    (∑ u, C.redDegree φ u) ≤ (1/3+d₂)*C.order^2 := by
  have hn : 0 < C.order := by
    by_contra! h
    have he := le_antisymm h C.order_nonneg
    have hsum := sum_le_sum (s := univ) fun u _ => (C.redDegree_lt_order φ u).le
    rw [he,sum_const_zero] at hsum
    linarith [sq_nonneg C.order]
  have : Nonempty V := Fintype.card_pos_iff.mp (by unfold Complex.order at hn; exact_mod_cast hn)
  let R : SimpleGraph V :=
    { Adj := fun u v => C.graph.Adj u v ∧ φ s(u,v) < 0
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h => C.graph.irrefl h.1⟩ }
  have hA : Published.Edwards.arcs R = ∑ u, C.redDegree φ u := by
    refine sum_congr rfl fun u _ => ?_
    simp [Published.Edwards.degree,Published.Edwards.bit,R,Complex.redDegree,Complex.redNbrs,Complex.nbrs,filter_filter,card_filter,-sum_boole]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : C.graph.Adj u v ∧ φ s(u,v) < 0 <;> simp only [h,↓reduceIte]
  have hm (u v : V) (huv : R.Adj u v) : Published.Edwards.common R u v ≤ d₂*C.order := by
    have hsub : (univ.filter fun w => R.Adj u w ∧ R.Adj v w) ⊆ C.missing u v := by
      intro w hw
      obtain ⟨huw,hvw⟩ := (mem_filter.mp hw).2
      refine mem_sdiff.mpr ⟨C.mem_common.mpr ⟨huw.1,hvw.1⟩,?_⟩
      intro h
      linarith only [hφ u v w (C.mem_link.mp h),huv.2,huw.2,hvw.2]
    have hcard : Published.Edwards.common R u v = ((univ.filter fun w => R.Adj u w ∧ R.Adj v w).card : ℝ) := by
      unfold Published.Edwards.common
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun w _ => ?_
      by_cases hu : R.Adj u w <;> by_cases hv : R.Adj v w <;> simp [Published.Edwards.bit,hu,hv]
    rw [hcard]
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hd.missing u v huv.1)
  rw [← hA] at hred ⊢
  have hb : Published.Edwards.arcs R / C.order - C.order/3 ≤ d₂*C.order :=
    Published.Edwards.book_bound R _ (mul_nonneg hd₂ hn.le) hred hm
  linarith only [(div_le_iff₀ hn).mp (sub_le_iff_le_add.mp hb)]

/-- The obstruction must stay quantitatively beyond the Edwards threshold. -/
public theorem near_slope_density {d₁ d₂ σ θ τ : ℝ} (hd : C.Dense d₁ d₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hs : 0 < σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    {φ : Sym2 V → ℝ} (hφ : C.Covered φ) (hp0 : 0 < redMass C φ)
    (ht : 0 < θ) (hτ1 : τ ≤ 1) (hτ : 0 < τ) (herr : 64*θ ≤ τ^2)
    (hsmall : 945*σ ≤ θ^10*τ)
    (hprice : (2+13*τ)*edgeTotal C φ ≤ σ*(2*redMass C φ+edgeTotal C φ)) :
    1/6+2*τ ≤ d₂ ∧ d₁ < 1/8-3*τ/2 ∧
    (1/2+2*τ)*C.order^2 ≤ (∑ u, C.redDegree φ u) ∧
    (∑ u, C.redDegree φ u) ≤ (1/3+d₂)*C.order^2 := by
  have htau : 8*θ ≤ τ := by nlinarith
  obtain ⟨_,_,hred,w,_,_,_,_,hy,_⟩ :=
    near_slope_uniform C hd hd₁ hd₂ hs hr hφ hp0 ht htau hτ1 hsmall hprice
  have hn : 0 < C.order := by
    by_contra! h
    have hn0 : Fintype.card V = 0 := by
      have h0 := le_antisymm h C.order_nonneg
      unfold Complex.order at h0
      exact_mod_cast h0
    have := Fintype.card_eq_zero_iff.mp hn0
    simp [cubeMass] at hy
  have hlo : (1/2+2*τ)*C.order^2 ≤ ∑ u, C.redDegree φ u := by
    apply le_of_mul_le_mul_left _ hτ
    linarith only [hred,mul_le_mul_of_nonneg_right herr (sq_nonneg C.order)]
  have hu := edwards_red C hd hd₂ hφ (by linarith only [hlo,mul_pos hτ (pow_pos hn 2)])
  have hd' : 1/6+2*τ ≤ d₂ := by
    have h := le_of_mul_le_mul_right (hlo.trans hu) (pow_pos hn 2)
    linarith
  exact ⟨hd',by linarith,hlo,hu⟩

/-- A finite demand radius in the Edwards range. -/
public theorem robust_edwards {d₁ d₂ σ τ : ℝ} (hd : C.Dense d₁ d₂)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hs : 0 ≤ σ) (hr : 4*d₁ + 3*d₂ + σ ≤ 1)
    (ht : 0 < τ) (ht1 : τ ≤ 1) (hsmall : 945*σ ≤ (τ^2/64)^10*τ)
    (hcut : d₂ < 1/6+2*τ ∨ 1/8-3*τ/2 ≤ d₁)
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
  have hK : 0 < K := by unfold K; linarith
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
    obtain ⟨hy,hx,_⟩ := near_slope_density C hd hd₁ hd₂ hpos hr hφ hp
      (show 0 < τ^2/64 by positivity) ht1 ht (by linarith) hsmall (by linarith only [hfail])
    exact hcut.elim (not_lt.mpr hy) (not_le.mpr hx)
  have scale (f : Sym2 V → ℝ) : edgeTotal C f = C.edgeSum f/2 := by
    simp only [edgeTotal,Complex.nbrs,sum_filter,Complex.edgeSum]
  unfold redMass at h
  rw [scale,scale] at h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hK).mpr
  linarith only [h]

/-- Uniform asymptotic slope 1/2 up to and including d₂ = 1/6.
    The cutoff is independent of the order and of the host. -/
public theorem uniform_half_edwards {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {U : Type*} [Fintype U] [DecidableEq U]
      (H : Complex U) {d₁ d₂ σ : ℝ}, H.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      (d₂ ≤ 1/6+ε ∨ 1/8-ε ≤ d₁) →
      0 ≤ σ → σ ≤ ε → 4*d₁+3*d₂+σ ≤ 1 →
      ∀ b : Sym2 U → ℝ, (∀ u v, H.graph.Adj u v → |b s(u,v)-1| ≤ c*σ) →
      ∃ w : Finset U → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, T ∉ H.faces → w T = 0) ∧
        ∀ u v, H.graph.Adj u v →
          ∑ T ∈ H.faces with u ∈ T ∧ v ∈ T, w T = b s(u,v) := by
  let τ := (1-2*c)/7
  have ht : 0 < τ := by unfold τ; linarith
  have ht1 : τ ≤ 1 := by unfold τ; linarith
  refine ⟨min τ ((τ^2/64)^10*τ/945),lt_min ht (by positivity),?_⟩
  intro U _ _ H d₁ d₂ σ hd hd₁ hd₂ hcut hs hu hr b hb
  have hsmall : 945*σ ≤ (τ^2/64)^10*τ := by linarith only [hu.trans (min_le_right _ _)]
  have hε := min_le_left τ ((τ^2/64)^10*τ/945)
  apply robust_edwards H hd hd₁ hd₂ hs hr ht ht1 hsmall _ b
  · intro u v huv
    refine (hb u v huv).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have h : c*(2+13*τ) ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right hc'.le ht.le,ht,
        show 7*τ = 1-2*c by unfold τ; ring]
    linarith only [mul_le_mul_of_nonneg_right h hs]
  · rcases hcut with h|h
    · left; linarith
    · right; linarith

end DLP.LiuBridge

#print axioms DLP.LiuBridge.level_nn
#print axioms DLP.LiuBridge.swap_sum
#print axioms DLP.LiuBridge.sum_red
#print axioms DLP.LiuBridge.close_volume
#print axioms DLP.LiuBridge.deficit_total
#print axioms DLP.LiuBridge.red_link
#print axioms DLP.LiuBridge.row_price
#print axioms DLP.LiuBridge.light_range
#print axioms DLP.LiuBridge.light_fair
#print axioms DLP.LiuBridge.low_high
#print axioms DLP.LiuBridge.light_split
#print axioms DLP.LiuBridge.light_budget
#print axioms DLP.LiuBridge.out_range
#print axioms DLP.LiuBridge.out_count
#print axioms DLP.LiuBridge.inactive_count
#print axioms DLP.LiuBridge.pair_error
#print axioms DLP.LiuBridge.level_comparison
#print axioms DLP.LiuBridge.small_losses
#print axioms DLP.LiuBridge.inactive_exclusion
#print axioms DLP.LiuBridge.unweight
#print axioms DLP.LiuBridge.near_slope_uniform
#print axioms DLP.LiuBridge.edwards_red
#print axioms DLP.LiuBridge.near_slope_density
#print axioms DLP.LiuBridge.robust_edwards
#print axioms DLP.LiuBridge.uniform_half_edwards
-- FINAL-INACTIVE

