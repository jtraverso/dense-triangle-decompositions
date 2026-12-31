module
public import PublishedFractionalSTSLower
public import DLP.LocalCounts
public import Tripartite.Incidence
section











namespace FractionalTripartite

private theorem cubicRoot (a K : ℝ) (hK : 0 < K) :
    ∃ x : ℝ, 0 < x ∧ x^3 + 3*a^2*x = K := by
  let f : ℝ → ℝ := fun x => x^3 + 3*a^2*x
  have hR : 0 ≤ K + 1 := by linarith
  have hf : Continuous f := by unfold f; fun_prop
  have hend : K ∈ Set.Icc (f 0) (f (K+1)) := by
    change 0^3 + 3*a^2*0 ≤ K ∧ K ≤ (K+1)^3 + 3*a^2*(K+1)
    constructor
    · nlinarith
    · have h₁ : 0 ≤ 3*a^2*(K+1) := by positivity
      nlinarith [pow_nonneg hK.le 3, sq_nonneg K]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hR hf.continuousOn hend
  have hxp : 0 < x := by
    by_contra! hn
    have hx0 : x = 0 := le_antisymm hn hx.1
    subst x
    simp [f] at hfx
    linarith
  exact ⟨x, hxp, hfx⟩

private noncomputable def ratio (s : ℝ) : ℝ := 2*s^3/(1+3*s^2)

private theorem ratio_monotone {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    ratio p < ratio q := by
  have hq : 0 ≤ q := hp.trans hpq.le
  unfold ratio
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hf : 0 < 2 * (q-p) * (q^2+q*p+p^2+3*p^2*q^2) := by
    apply mul_pos (mul_pos (by norm_num) (sub_pos.mpr hpq))
    have hq2 : 0 < q^2 := pow_pos (hp.trans_lt hpq) _
    have h₁ : 0 ≤ q*p := mul_nonneg hq hp
    have h₂ : 0 ≤ 3*p^2*q^2 := by positivity
    linarith [sq_nonneg p]
  nlinarith only [hf]

private theorem ratio_two (p : ℝ) : 1 ≤ ratio p + ratio (2-p) := by
  have hd : 0 < (1+3*p^2)*(1+3*(2-p)^2) := by positivity
  have he : ratio p + ratio (2-p) - 1 =
      3*(p-1)^4/((1+3*p^2)*(1+3*(2-p)^2)) := by
    unfold ratio
    field_simp; ring
  have hn : 0 ≤ 3*(p-1)^4/((1+3*p^2)*(1+3*(2-p)^2)) :=
    div_nonneg (by positivity) hd.le
  linarith

public theorem scalar_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ a/α+b/β ≤ 2 ∧
    ∀ t : ℝ, 0 ≤ t →
      3*α*(a^2+t^2) ≤ 2*(a^3+b^3+t^3) ∧
      3*β*(b^2+t^2) ≤ 2*(a^3+b^3+t^3) := by
  have hs : 0 < a^3+b^3 := by
    rcases ha.eq_or_lt with h | h
    · have hb' : 0 < b := by linarith
      positivity
    · positivity
  obtain ⟨α,hα,hαe⟩ := cubicRoot a (2*(a^3+b^3)) (by positivity)
  obtain ⟨β,hβ,hβe⟩ := cubicRoot b (2*(a^3+b^3)) (by positivity)
  let p := a/α
  let q := b/β
  have hp : 0 ≤ p := div_nonneg ha hα.le
  have hq : 0 ≤ q := div_nonneg hb hβ.le
  have he (u v x : ℝ) (hx : 0 < x) (hs' : 0 < u^3+v^3)
      (heq : x^3+3*u^2*x = 2*(u^3+v^3)) :
      ratio (u/x) = u^3/(u^3+v^3) := by
    unfold ratio
    apply (div_eq_div_iff (by positivity) hs'.ne').mpr
    field_simp [hx.ne']
    linear_combination -u^3 * heq
  have hp' : ratio p = a^3/(a^3+b^3) := he a b α hα hs hαe
  have hq' : ratio q = b^3/(a^3+b^3) := by
    rw [show a^3+b^3=b^3+a^3 by ring]
    exact he b a β hβ (by linarith) (by linarith)
  have hsum : ratio p + ratio q = 1 := by
    rw [hp', hq', ← add_div, div_self hs.ne']
  have hp1 : ratio p ≤ 1 := by
    have : 0 ≤ ratio q := by unfold ratio; positivity
    linarith
  have hp2 : p < 2 := by
    by_contra! h
    have hh : ratio 2 ≤ ratio p := by
      rcases h.eq_or_lt with h | h
      · rw [h]
      · exact (ratio_monotone (by norm_num) h).le
    have h2 : (1 : ℝ) < ratio 2 := by norm_num [ratio]
    exact (not_lt_of_ge hp1) (h2.trans_le hh)
  refine ⟨α, β, hα, hβ, ?_, ?_⟩
  · change p+q ≤ 2
    by_contra! h
    have hh := ratio_monotone (sub_nonneg.mpr hp2.le) (show 2-p < q by linarith)
    linarith [ratio_two p]
  · intro t ht
    constructor
    · have h : 0 ≤ (t-α)^2*(2*t+α) := by positivity
      nlinarith only [h, hαe]
    · have h : 0 ≤ (t-β)^2*(2*t+β) := by positivity
      nlinarith only [h, hβe]

end FractionalTripartite

end
section






open scoped BigOperators

namespace FractionalTripartite

namespace DirectedTriangles

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

noncomputable section
open Classical

public abbrev Occ (e : E) := {p : T × Fin 3 // G.edge p.1 p.2 = e}

public theorem edgeLoad_occ (w : T → ℝ) (e : E) :
    G.edgeLoad w e = ∑ p : G.Occ e, w p.val.1 := by
  unfold edgeLoad
  rw [← Fintype.sum_prod_type (fun p : T × Fin 3 => if G.edge p.1 p.2 = e then w p.1 else 0)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

private theorem ite_sum_zero {I : Type*} [Fintype I] (p : Prop) [Decidable p] (f : I → ℝ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases h : p <;> simp [h]

public theorem tail_edgeLoad (w : T → ℝ) (v : V) :
    G.tailSum (G.edgeLoad w) v = G.vertexLoad w v := by
  unfold tailSum vertexLoad edgeLoad
  simp_rw [ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← G.tail_edge t i]
  calc
    _ = ∑ e : E, if G.edge t i = e then (if G.tail e = v then w t else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : G.edge t i = e <;> simp [h]
    _ = _ := by simp

public theorem head_edgeLoad (w : T → ℝ) (v : V) :
    G.headSum (G.edgeLoad w) v = G.vertexLoad w v := by
  unfold headSum vertexLoad edgeLoad
  simp_rw [ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin 3, if G.vertex t (i+1) = v then w t else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← G.head_edge t i]
      calc
        _ = ∑ e : E, if G.edge t i = e then (if G.head e = v then w t else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases h : G.edge t i = e <;> simp [h]
        _ = _ := by simp
    _ = _ := by
      exact Fintype.sum_equiv (Equiv.addRight (1 : Fin 3)) _ _ fun _ => rfl

@[expose] public def arcCost (x : E → ℝ) (d : V → ℝ) (e : E) : ℝ :=
    x e * (d (G.tail e)^2 + d (G.head e)^2)

@[expose] public def triangleCost (x : E → ℝ) (d : V → ℝ) (t : T) : ℝ :=
    (3/2 : ℝ) * (∑ i, G.arcCost x d (G.edge t i))

@[expose] public def cubeSum (d : V → ℝ) (t : T) : ℝ :=
    ∑ i, (d (G.vertex t i))^3

@[expose] public def triangleWeight (x : E → ℝ) (d : V → ℝ) (t : T) : ℝ :=
    G.triangleCost x d t / G.cubeSum d t

public theorem triangleWeight_nonneg {x : E → ℝ} {d : V → ℝ}
    (hx : ∀ e, 0 ≤ x e) (hd : ∀ v, 0 ≤ d v) (t : T) :
    0 ≤ G.triangleWeight x d t := by
  unfold triangleWeight triangleCost cubeSum arcCost
  apply div_nonneg
  · apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx _) (by positivity))
  · exact Finset.sum_nonneg (fun i _ => pow_nonneg (hd _) _)

public theorem rotate_three {A : Type*} [AddCommMonoid A] (f : Fin 3 → A) (i : Fin 3) :
    (∑ j, f j) = f i + f (i+1) + f (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    abel
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    abel

public theorem next_head (t : T) (i : Fin 3) :
    G.head (G.edge t (i+2)) = G.tail (G.edge t i) := by
  rw [G.head_edge, G.tail_edge]
  congr 1
  decide +revert

public theorem cost_cancel {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (t : T) :
    G.triangleWeight x (G.tailSum x) t * G.cubeSum (G.tailSum x) t =
      G.triangleCost x (G.tailSum x) t := by
  unfold triangleWeight
  by_cases h : G.cubeSum (G.tailSum x) t = 0
  · have hd (i : Fin 3) : G.tailSum x (G.vertex t i) = 0 := by
      have h₁ : (G.tailSum x (G.vertex t i))^3 ≤ G.cubeSum (G.tailSum x) t :=
        Finset.single_le_sum (fun j _ => pow_nonneg (G.tailSum_nonneg hx _) _) (Finset.mem_univ i)
      rw [h] at h₁
      by_contra hne
      nlinarith [pow_pos (show 0 < G.tailSum x (G.vertex t i) from
        lt_of_le_of_ne (G.tailSum_nonneg hx _) (Ne.symm hne)) 3] 
    have hz (i : Fin 3) : x (G.edge t i) = 0 := by
      apply le_antisymm _ (hx _)
      simpa [G.tail_edge, hd] using G.tailSum_ge hx (G.edge t i)
    simp [h, triangleCost, arcCost, hz]
  · exact div_mul_cancel₀ _ h

private theorem sum_injected_le {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (hf : Function.Injective f) (g : J → ℝ)
    (hg : ∀ j, 0 ≤ g j) :
    (∑ i, g (f i)) ≤ ∑ j, g j := by
  rw [← Finset.sum_image (f := g) (g := f) (fun a _ b _ h => hf h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hg j)

public theorem zero_edge_bound {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hc : G.Circulation x) (e : E) (he : x e = 0) :
    G.edgeLoad (G.triangleWeight x (G.tailSum x)) e ≤ 2 := by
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
  · obtain ⟨α,β,hα,hβ,hbound,ht⟩ := scalar_bound (hd _) (hd _) hab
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
      _ ≤ 2 := hbound
  · have hzeroA : a = 0 := by have := hd (G.head e); have := hd (G.tail e); change 0 ≤ b at this; have ha' : 0 ≤ a := hd _; linarith
    have hzeroB : b = 0 := by have hb' : 0 ≤ b := hd _; linarith
    have hnext0 (p : G.Occ e) : x (next p) = 0 := by
      have h := G.tailSum_ge hx (next p)
      rw [hnT] at h
      change x (next p) ≤ a at h
      linarith [hx (next p)]
    have hlast0 (p : G.Occ e) : x (last p) = 0 := by
      have h := G.headSum_ge hx (last p)
      rw [hlH, ← hc] at h
      change x (last p) ≤ b at h
      linarith [hx (last p)]
    change (∑ p : G.Occ e, G.triangleWeight x d p.val.1) ≤ 2
    simp [hformula, hnext0, hlast0]

end

end DirectedTriangles

end FractionalTripartite

end
section











open scoped BigOperators Topology
open Set Filter

namespace FractionalTripartite

noncomputable section
open Classical

/-- A direction pointing inward on zero coordinates is feasible on a right
neighborhood of zero in a finite nonnegative orthant. -/
public theorem eventually_nonneg_step {I : Type*} [Fintype I]
    {x r : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, x i = 0 → 0 ≤ r i) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ x i + s * r i := by
  apply Filter.eventually_all.2
  intro i
  by_cases hi : x i = 0
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact add_nonneg (hx i) (mul_nonneg (le_of_lt (show 0 < s from hs)) (hr i hi))
  · have hp : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
    have hcont : Continuous (fun s : ℝ => x i + s * r i) := by fun_prop
    have hev : ∀ᶠ s : ℝ in 𝓝 0, 0 < x i + s*r i :=
      hcont.continuousAt.eventually (show Ioi (0 : ℝ) ∈ 𝓝 (x i + 0*r i) by simpa using Ioi_mem_nhds hp)
    exact (hev.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

public theorem derivative_nonpos_of_eventually {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (h : ∀ᶠ s in 𝓝[>] 0, f s ≤ f 0) : d ≤ 0 := by
  have hm : IsLocalMaxOn f (Ioi 0) 0 := h
  have ht : (1 : ℝ) ∈ posTangentConeAt (Ioi 0) 0 := by
    rw [one_mem_posTangentConeAt_iff_frequently]
    exact Filter.Eventually.frequently (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
  simpa using hm.hasFDerivWithinAt_nonpos
    (hasDerivAt_iff_hasFDerivAt.1 hf).hasFDerivWithinAt ht

namespace DirectedTriangles

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

@[expose] public def potential (c x : E → ℝ) : ℝ :=
    (∑ e, c e * x e) - (∑ v, (G.tailSum x v)^4) / 4

public theorem potential_max (c : E → ℝ) :
    ∃ x : E → ℝ, (∀ e, 0 ≤ x e) ∧ G.Circulation x ∧
      ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → G.Circulation y → G.potential c y ≤ G.potential c x := by
  let K : ℝ := ∑ e, |c e|
  let R : ℝ := 4*K + 1
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR : 0 < R := by dsimp [R]; linarith
  let C : Set (E → ℝ) := {y | G.Circulation y}
  let B : Set (E → ℝ) := Set.Icc 0 (fun _ => R) ∩ C
  have htail (v : V) : Continuous (G.tailSum · v) := by
    unfold tailSum
    apply continuous_finsetSum
    intro e _
    split <;> fun_prop
  have hhead (v : V) : Continuous (G.headSum · v) := by
    unfold headSum
    apply continuous_finsetSum
    intro e _
    split <;> fun_prop
  have hC : IsClosed C := by
    change IsClosed {y : E → ℝ | ∀ v, G.tailSum y v = G.headSum y v}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (htail v) (hhead v)
  have hB : IsCompact B := isCompact_Icc.inter_right hC
  have h0 : (0 : E → ℝ) ∈ B := by
    refine ⟨⟨le_rfl, fun _ => hR.le⟩, ?_⟩
    intro v
    simp [tailSum, headSum]
  have hF : Continuous (G.potential c) := by
    unfold potential
    have h₁ : Continuous (fun x : E → ℝ => ∑ e, c e * x e) :=
      continuous_finsetSum _ (fun e _ => continuous_const.mul (continuous_apply e))
    have h₂ : Continuous (fun x : E → ℝ => ∑ v, (G.tailSum x v)^4) :=
      continuous_finsetSum _ (fun v _ => (htail v).pow 4)
    exact h₁.sub (h₂.div_const 4)
  obtain ⟨x,hx,hmax⟩ := hB.exists_isMaxOn ⟨0,h0⟩ hF.continuousOn
  have hp0 : 0 ≤ G.potential c x := by
    simpa [potential, tailSum] using hmax h0
  refine ⟨x,hx.1.1,hx.2,?_⟩
  intro y hy hcy
  by_cases h : y ≤ (fun _ => R)
  · exact hmax ⟨⟨hy,h⟩,hcy⟩
  · obtain ⟨e,he⟩ : ∃ e, R < y e := by
      by_contra! hn
      exact h hn
    obtain ⟨e₀,_,hemax⟩ := Finset.exists_max_image Finset.univ y ⟨e,Finset.mem_univ e⟩
    let M := y e₀
    have hM : R < M := he.trans_le (hemax e (Finset.mem_univ e))
    have hM0 : 0 ≤ M := hy e₀
    have hM1 : 1 ≤ M := by dsimp [R] at hM; linarith
    have hlin : (∑ e, c e * y e) ≤ K*M := by
      unfold K
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun e he' =>
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hy e)).trans
          (mul_le_mul_of_nonneg_left (hemax e he') (abs_nonneg _))
    have hquart : M^4 ≤ ∑ v, (G.tailSum y v)^4 :=
      (pow_le_pow_left₀ hM0 (G.tailSum_ge hy e₀) 4).trans
        (Finset.single_le_sum (f := fun v => (G.tailSum y v)^4) (fun v _ => pow_nonneg (G.tailSum_nonneg hy v) _) (Finset.mem_univ (G.tail e₀)))
    have hneg : K*M ≤ M^4/4 := by
      have ha : 4*K ≤ M := by dsimp [R] at hM; linarith
      have hb : M^2 ≤ M^4 := by
        have h' : 1 ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM1) hM0]
        nlinarith [mul_nonneg (sub_nonneg.mpr h') (sq_nonneg M)]
      nlinarith [mul_le_mul_of_nonneg_right ha hM0]
    exact (show G.potential c y ≤ 0 by unfold potential; linarith).trans hp0

public theorem potential_derivative (c x r : E → ℝ) :
    HasDerivAt (fun s : ℝ => G.potential c (fun e => x e + s*r e))
      ((∑ e, c e*r e) - ∑ v, (G.tailSum x v)^3 * G.tailSum r v) 0 := by
  have affine (a b : ℝ) : HasDerivAt (fun s : ℝ => a+s*b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h₁ : HasDerivAt (fun s : ℝ => ∑ e, c e*(x e+s*r e)) (∑ e,c e*r e) 0 :=
    HasDerivAt.fun_sum fun e _ => (affine (x e) (r e)).const_mul (c e)
  have h₂ : HasDerivAt
      (fun s : ℝ => ∑ v, (G.tailSum x v+s*G.tailSum r v)^4)
      (∑ v, 4*((G.tailSum x v)^3*G.tailSum r v)) 0 := by
    apply HasDerivAt.fun_sum
    intro v _
    convert (affine (G.tailSum x v) (G.tailSum r v)).pow 4 using 1; norm_num; ring
  simp only [potential, G.tail_add_smul]
  have hs : ((∑ v, 4*((G.tailSum x v)^3*G.tailSum r v)) / 4) =
      ∑ v, (G.tailSum x v)^3*G.tailSum r v := by rw [← Finset.mul_sum]; ring
  rw [← hs]
  exact h₁.sub (h₂.div_const 4)

end DirectedTriangles

end

end FractionalTripartite

end
section






open scoped BigOperators Topology
open Set Filter

namespace FractionalTripartite

noncomputable section
open Classical

namespace DirectedTriangles

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

private def loss (w : T → ℝ) : ℝ := ∑ e, (1 - G.edgeLoad w e)^2

public theorem edgeLoad_nonneg {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) (e : E) :
    0 ≤ G.edgeLoad w e := by
  rw [G.edgeLoad_occ]
  exact Finset.sum_nonneg fun _ _ => hw _

private theorem loss_min :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ z : T → ℝ, (∀ t, 0 ≤ z t) →
      G.loss w ≤ G.loss z := by
  let R : ℝ := (Fintype.card E : ℝ)+2
  have hR : 0 ≤ R := by positivity
  let B : Set (T → ℝ) := Icc 0 (fun _ => R)
  have hB : IsCompact B := isCompact_Icc
  have hb : (0 : T → ℝ) ∈ B := ⟨le_rfl, fun _ => hR⟩
  have hc : Continuous G.loss := by
    unfold loss edgeLoad
    apply continuous_finsetSum
    intro e _
    apply Continuous.pow
    apply continuous_const.sub
    refine continuous_finsetSum _ fun t _ => continuous_finsetSum _ fun i _ => ?_
    split <;> fun_prop
  obtain ⟨w, hw, hmin⟩ := hB.exists_isMinOn ⟨0,hb⟩ hc.continuousOn
  refine ⟨w,hw.1,?_⟩
  intro z hz
  by_cases h : z ≤ (fun _ => R)
  · exact hmin ⟨hz,h⟩
  · obtain ⟨t,ht⟩ : ∃ t, R < z t := by
      by_contra! hn
      exact h hn
    let e := G.edge t 0
    have hlarge : z t ≤ G.edgeLoad z e := by
      rw [G.edgeLoad_occ]
      exact Finset.single_le_sum (f := fun p : G.Occ e => z p.val.1)
        (fun _ _ => hz _) (Finset.mem_univ ⟨(t,0),rfl⟩)
    have hone : 1 < G.edgeLoad z e := by
      dsimp [R] at ht
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
    have hcard : (Fintype.card E : ℝ) ≤ (1-G.edgeLoad z e)^2 := by
      have h₁ : 1 ≤ G.edgeLoad z e - 1 := by
        dsimp [R] at ht
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
      dsimp [R] at ht
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ G.edgeLoad z e - 1 by linarith)]
    have hl : (1-G.edgeLoad z e)^2 ≤ G.loss z :=
      Finset.single_le_sum (f := fun f => (1-G.edgeLoad z f)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
    have h0 : G.loss 0 = (Fintype.card E : ℝ) := by simp [loss, edgeLoad]
    exact (hmin hb).trans (h0.symm ▸ hcard.trans hl)

public theorem load_step (w z : T → ℝ) (s : ℝ) (e : E) :
    G.edgeLoad (fun t => w t + s*z t) e = G.edgeLoad w e + s*G.edgeLoad z e := by
  simp only [G.edgeLoad_occ, Finset.mul_sum, Finset.sum_add_distrib]

private theorem neg_loss_derivative (w z : T → ℝ) :
    HasDerivAt (fun s : ℝ => - G.loss (fun t => w t+s*z t))
      (∑ e, 2*(1-G.edgeLoad w e)*G.edgeLoad z e) 0 := by
  have hc (e : E) :
      HasDerivAt (fun s : ℝ => 1-(G.edgeLoad w e+s*G.edgeLoad z e)) (-G.edgeLoad z e) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (G.edgeLoad z e)).const_add
      (G.edgeLoad w e)).const_sub 1
  simp only [loss, G.load_step, ← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro e _
  convert ((hc e).pow 2).neg using 1; norm_num

public theorem decomposition_of_dual
    (hdual : ∀ c : E → ℝ, (∀ t, ∑ i, c (G.edge t i) ≤ 0) → ∑ e, c e ≤ 0) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ e, G.edgeLoad w e = 1 := by
  obtain ⟨w,hw,hmin⟩ := G.loss_min
  let c : E → ℝ := fun e => 1-G.edgeLoad w e
  have hdir (z : T → ℝ) (hz : ∀ t, w t = 0 → 0 ≤ z t) :
      (∑ t, z t * ∑ i, c (G.edge t i)) ≤ 0 := by
    have hf := G.neg_loss_derivative w z
    have hh := derivative_nonpos_of_eventually hf (by
      filter_upwards [eventually_nonneg_step hw hz] with s hs
      simpa only [zero_mul, add_zero] using neg_le_neg (hmin _ hs))
    change (∑ e, 2*c e*G.edgeLoad z e) ≤ 0 at hh
    simp_rw [mul_assoc, ← Finset.mul_sum, G.finish_edgeLoad] at hh
    linarith
  have ht (t : T) : (∑ i, c (G.edge t i)) ≤ 0 := by
    simpa using hdir (fun u => if u=t then 1 else 0) (fun u _ => by split <;> norm_num)
  have hsum := hdual c ht
  have hn := hdir (fun t => -w t) (fun t ht => by simp [ht])
  have hp := hdir w (fun t _ => hw t)
  have hzero : (∑ e, c e * G.edgeLoad w e) = 0 := by
    rw [G.finish_edgeLoad]
    simp_rw [neg_mul, Finset.sum_neg_distrib] at hn
    linarith
  have hsq : (∑ e, (c e)^2) = ∑ e, c e := by
    calc
      _ = ∑ e, (c e - c e * G.edgeLoad w e) := by
        apply Finset.sum_congr rfl
        intro e _
        dsimp [c]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, hzero, sub_zero]
  refine ⟨w,hw,fun e => ?_⟩
  have hterm : (c e)^2 ≤ ∑ f, (c f)^2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
  rw [hsq] at hterm
  have hz : c e = 0 := by nlinarith [hterm.trans hsum]
  dsimp [c] at hz
  linarith

end DirectedTriangles

end

end FractionalTripartite

end
section





open scoped BigOperators Topology
open Filter

namespace FractionalTripartite

noncomputable section
open Classical

namespace DirectedTriangles

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

/-- The quantitative hypothesis is the one needed by the circulation argument:
every edge has at least two thirds of each endpoint's degree many completions. -/
public theorem circulation_decomposition
    (balanced : G.Circulation (fun _ => 1))
    (degTail : ∀ e, 2 * G.tailSum (fun _ => 1) (G.tail e) ≤ 3 * (Nat.card (G.Occ e) : ℝ))
    (degHead : ∀ e, 2 * G.tailSum (fun _ => 1) (G.head e) ≤ 3 * (Nat.card (G.Occ e) : ℝ)) :
    ∃ w : T → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ e, G.edgeLoad w e = 1 := by
  apply G.decomposition_of_dual
  intro c htri
  obtain ⟨x,hx,hcirc,hmax⟩ := G.potential_max c
  let d := G.tailSum x
  let D := G.tailSum (fun _ => 1)
  let w := G.triangleWeight x d
  let L := G.edgeLoad w
  let K := G.vertexLoad w
  let r : E → ℝ := fun e => 2-L e
  have hw (t : T) : 0 ≤ w t := G.triangleWeight_nonneg hx (G.tailSum_nonneg hx) t
  have hr1 (v : V) : G.tailSum r v = 2*D v-K v := by
    simp only [r, G.tail_sub, L, G.tail_edgeLoad]
    congr 1
    simp only [D, tailSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split <;> norm_num
  have hr2 (v : V) : G.headSum r v = 2*D v-K v := by
    simp only [r, G.head_sub, L, G.head_edgeLoad]
    congr 1
    rw [show D v = G.headSum (fun _ => 1) v from balanced v]
    simp only [headSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split <;> norm_num
  have hr0 (e : E) (he : x e = 0) : 0 ≤ r e := by
    exact sub_nonneg.mpr (G.zero_edge_bound hx hcirc e he)
  have hf := G.potential_derivative c x r
  have hopt := derivative_nonpos_of_eventually hf (by
    filter_upwards [eventually_nonneg_step hx hr0] with s hs
    simp only [zero_mul, add_zero]
    apply hmax _ hs
    intro v
    rw [G.tail_add_smul, G.head_add_smul, hcirc v, hr1 v, hr2 v])
  have hlin : 2*(∑ e, c e) ≤ ∑ e, c e * r e := by
    have hh := Finset.sum_nonpos fun t (_ : t ∈ Finset.univ) =>
      mul_nonpos_of_nonneg_of_nonpos (hw t) (htri t)
    simp only [r, mul_sub, Finset.sum_sub_distrib, L, G.finish_edgeLoad]
    simp_rw [mul_comm (c _) 2, ← Finset.mul_sum]
    linarith
  have hcount (e : E) : G.edgeLoad (fun _ => 1) e = (Nat.card (G.Occ e) : ℝ) := by
    rw [G.edgeLoad_occ, Nat.card_eq_fintype_card]
    simp
  have hpenalty : (∑ v, d v^3 * (2*D v)) ≤ ∑ v, d v^3 * K v := by
    rw [show (∑ v, d v^3 * K v) = ∑ t, G.triangleCost x d t by
      change (∑ v, _ * G.vertexLoad w v) = _
      rw [G.finish_vertexLoad]
      exact Finset.sum_congr rfl (fun t _ => G.cost_cancel hx t)]
    have hswap : (∑ t, G.triangleCost x d t) =
        ∑ e, (3/2 : ℝ)*G.edgeLoad (fun _ => 1) e * G.arcCost x d e := by
      unfold triangleCost
      calc
        _ = (3/2 : ℝ)*(∑ t, ∑ i, G.arcCost x d (G.edge t i)) := by rw [Finset.mul_sum]
        _ = (3/2 : ℝ)*(∑ e, G.arcCost x d e * G.edgeLoad (fun _ => 1) e) := by
          rw [G.finish_edgeLoad]
          simp
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          ring
    rw [hswap]
    have hst : (∑ v, d v^3 * (2*D v)) =
        ∑ e, x e * (D (G.tail e) * d (G.tail e)^2 + D (G.head e) * d (G.head e)^2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [← G.sum_tail x (fun v => D v*d v^2), ← G.sum_head x (fun v => D v*d v^2),
          ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      rw [← hcirc v]
      change d v^3*(2*D v) = d v*(D v*d v^2)+d v*(D v*d v^2)
      ring
    rw [hst]
    apply Finset.sum_le_sum
    intro e _
    have h₁ : D (G.tail e) ≤ (3/2 : ℝ)*G.edgeLoad (fun _ => 1) e := by
      rw [hcount]
      linarith [degTail e]
    have h₂ : D (G.head e) ≤ (3/2 : ℝ)*G.edgeLoad (fun _ => 1) e := by
      rw [hcount]
      linarith [degHead e]
    unfold arcCost
    calc
      _ ≤ x e * ((3/2 : ℝ)*G.edgeLoad (fun _ => 1) e*d (G.tail e)^2 +
                  (3/2 : ℝ)*G.edgeLoad (fun _ => 1) e*d (G.head e)^2) := by
        gcongr
        exact hx e
      _ = _ := by ring
  have hpr : (∑ v, d v^3 * G.tailSum r v) ≤ 0 := by
    simp only [hr1, mul_sub, Finset.sum_sub_distrib]
    linarith
  change (∑ e, c e*r e) - (∑ v, d v^3*G.tailSum r v) ≤ 0 at hopt
  linarith

end DirectedTriangles

end

end FractionalTripartite

end


/-!
A cyclic three-sheet lift of the bidirected skeleton. The layers distinguish
rotations. Only ordered triples coming from prescribed faces are admitted.
We project by pairing the resulting weights against the DLP dual.
-/

@[expose] public section
noncomputable section
open Finset Classical FractionalTripartite Filter
open scoped Topology

namespace DLP.LiuBridge
open Published
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

private abbrev Arc := {p : V × V // C.graph.Adj p.1 p.2}
private abbrev Cycle := {t : Fin 3 → V // C.Tri (t 0) (t 1) (t 2)}

private lemma rotate {u v w : V} (h : C.Tri u v w) : C.Tri v w u :=
  (C.tri_swap_right v u w).mp ((C.tri_swap_left u v w).mp h)

private lemma adj (t : Cycle C) (i : Fin 3) : C.graph.Adj (t.val i) (t.val (i+1)) := by
  have h := C.tri_adj t.property
  fin_cases i
  · exact h.1
  · exact h.2.2
  · exact h.2.1.symm

private def liftGraph : DirectedTriangles (Fin 3 × V) (Fin 3 × Arc C) (Cycle C) where
  tail e := (e.1, e.2.val.1)
  head e := (e.1+1, e.2.val.2)
  vertex t i := (i,t.val i)
  vertex_injective _ _ _ h := congrArg Prod.fst h
  edge t i := (i, ⟨(t.val i,t.val (i+1)), adj C t i⟩)
  edge_injective _ _ _ h := congrArg Prod.fst h
  tail_edge _ _ := rfl
  head_edge _ _ := rfl
  completionUnique := by
    rintro e ⟨t,i⟩ ht ⟨u,j⟩ hu h
    have he := ht.trans hu.symm
    have hij : i = j := congrArg Prod.fst he
    subst j
    have h0 : t.val i = u.val i :=
      congrArg (fun a : Fin 3 × Arc C => a.2.val.1) he
    have h1 : t.val (i+1) = u.val (i+1) :=
      congrArg (fun a : Fin 3 × Arc C => a.2.val.2) he
    have h2 : t.val (i+2) = u.val (i+2) := congrArg Prod.snd h
    have htu : t = u := by
      apply Subtype.ext
      funext k
      fin_cases i <;> fin_cases k <;> first | exact h0 | exact h1 | exact h2
    subst u
    rfl

private lemma occ_lower (e : Fin 3 × Arc C) :
    ((C.link e.2.val.1 e.2.val.2).card : ℝ) ≤ Nat.card ((liftGraph C).Occ e) := by
  rcases e with ⟨i, ⟨⟨u,v⟩,huv⟩⟩
  let e : Fin 3 × Arc C := (i,⟨(u,v),huv⟩)
  have h : ∀ w : ↥(C.link u v), ∃ p : (liftGraph C).Occ e,
      p.val.1.val (i+2) = w.val := by
    rintro ⟨w,hw⟩
    have ht := C.mem_link.mp hw
    have ht' := rotate C ht
    have ht'' := rotate C ht'
    unfold e
    fin_cases i
    · exact ⟨⟨(⟨![u,v,w],ht⟩,0),rfl⟩,rfl⟩
    · exact ⟨⟨(⟨![w,u,v],ht''⟩,1),rfl⟩,rfl⟩
    · exact ⟨⟨(⟨![v,w,u],ht'⟩,2),rfl⟩,rfl⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rw [← hf a, hab, hf b]
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
  exact Nat.cast_le.mpr hc

omit [DecidableEq V] in
private lemma sum_arc (f : V → V → ℝ) :
    (∑ a : Arc C, f a.val.1 a.val.2) =
      ∑ u, ∑ v, if C.graph.Adj u v then f u v else 0 := by
  rw [← Fintype.sum_prod_type (fun p : V × V =>
    if C.graph.Adj p.1 p.2 then f p.1 p.2 else 0), ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) (fun p : V × V => f p.1 p.2)).symm

private lemma out_degree (x : Fin 3 × V) :
    (liftGraph C).tailSum (fun _ => 1) x = C.degree x.2 := by
  rcases x with ⟨i,u⟩
  unfold DirectedTriangles.tailSum
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [liftGraph, Prod.mk.injEq, ite_and, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [sum_arc C (fun v _ => if v = u then 1 else 0), Finset.sum_comm]
  have swap (v w : V) :
      (if C.graph.Adj v w then (if v = u then (1 : ℝ) else 0) else 0) =
      if v = u then (if C.graph.Adj v w then 1 else 0) else 0 := by
    split_ifs <;> rfl
  simp only [swap, Finset.sum_ite_eq', mem_univ, ite_true, ← Finset.sum_filter]
  simp [Complex.degree, Complex.nbrs]

private lemma balance : (liftGraph C).Circulation (fun _ => 1) := by
  rintro ⟨i,u⟩
  let rev : (Fin 3 × Arc C) ≃ (Fin 3 × Arc C) :=
    { toFun := fun a => (a.1-1,⟨(a.2.val.2,a.2.val.1),a.2.property.symm⟩)
      invFun := fun a => (a.1+1,⟨(a.2.val.2,a.2.val.1),a.2.property.symm⟩)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  unfold DirectedTriangles.tailSum DirectedTriangles.headSum
  apply Fintype.sum_equiv rev
  intro a
  simp [rev,liftGraph]

/-- The two endpoint bounds follow from one condition on all ordered edges. -/
theorem fractional_of_local
    (h : ∀ u v, C.graph.Adj u v → 2 * C.degree u ≤ 3 * ((C.link u v).card : ℝ)) :
    Fractional C := by
  let G := liftGraph C
  have htail (e : Fin 3 × Arc C) :
      2 * G.tailSum (fun _ => 1) (G.tail e) ≤ 3 * (Nat.card (G.Occ e) : ℝ) := by
    rw [out_degree C]
    exact (h _ _ e.2.property).trans (mul_le_mul_of_nonneg_left (occ_lower C e) (by norm_num))
  have hhead (e : Fin 3 × Arc C) :
      2 * G.tailSum (fun _ => 1) (G.head e) ≤ 3 * (Nat.card (G.Occ e) : ℝ) := by
    rw [out_degree C]
    have hv := h _ _ e.2.property.symm
    rw [C.link_comm] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (occ_lower C e) (by norm_num))
  obtain ⟨w,hw,hl⟩ := G.circulation_decomposition (balance C) htail hhead
  by_contra hn
  obtain ⟨φ,hφ,hneg⟩ := (farkas_iff C).mp hn
  let c : Fin 3 × Arc C → ℝ := fun e => φ s(e.2.val.1,e.2.val.2)
  have hsum : 0 ≤ ∑ e, c e * G.edgeLoad w e := by
    rw [G.finish_edgeLoad]
    refine sum_nonneg fun t _ => mul_nonneg (hw t) ?_
    rw [Fin.sum_univ_three]
    change 0 ≤ φ s(t.val 0,t.val 1) + φ s(t.val 1,t.val 2) + φ s(t.val 2,t.val 0)
    rw [show s(t.val 2,t.val 0) = s(t.val 0,t.val 2) from Sym2.eq_swap]
    linarith [hφ _ _ _ t.property]
  have heq : (∑ a : Arc C, φ s(a.val.1,a.val.2)) = C.edgeSum φ :=
    sum_arc C (fun u v => φ s(u,v))
  simp only [hl, mul_one, Fintype.sum_prod_type, c, heq, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

/-- The closed mixed region holds without an order cutoff. -/
theorem fractional_of_region {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    (hr : 4*d₁ + 3*d₂ ≤ 1) : Fractional C := by
  apply fractional_of_local
  intro u v huv
  have hi : C.degree u + C.degree v - C.order ≤ ((C.common u v).card : ℝ) :=
    card_inter_lower (C.nbrs u) (C.nbrs v)
  have he : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card :=
    by exact_mod_cast C.missing_card_add_link u v
  linarith [hd.degree u, hd.degree v, hd.missing u v huv,
    mul_le_mul_of_nonneg_right hr C.order_nonneg]

theorem region_in_domain {d₁ d₂ : ℝ} (h₁ : d₁ ∈ Set.Ioc 0 1) (h₂ : d₂ ∈ Set.Icc 0 1)
    (hr : 4*d₁ + 3*d₂ ≤ 1) : InDomain d₁ d₂ := by
  refine ⟨h₁,h₂,0,?_⟩
  intro W _ _ K _ hd
  exact fractional_of_region K hd hr

/-- This finite criterion needs no minimum degree of the shadow. -/
theorem fractional_of_essential
    (h : ∀ u v, C.graph.Adj u v →
      (2/3 : ℝ) * (C.order - 1) ≤ ((C.link u v).card : ℝ)) : Fractional C := by
  apply fractional_of_local
  intro u v huv
  have hs : C.nbrs u ⊆ univ.erase u := by
    intro w hw
    exact mem_erase.mpr ⟨(C.mem_nbrs.mp hw).ne.symm, mem_univ _⟩
  have hu := card_le_card hs
  rw [card_erase_of_mem (mem_univ _),card_univ] at hu
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hd : C.degree u ≤ C.order - 1 := by
    unfold Complex.degree Complex.order
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]
    exact Nat.cast_le.mpr hu
  linarith [h u v huv]

theorem sts_upper (ε : ℝ) {c : ℝ} (hc : 2/3 < c) : STSBound ε c := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((2/3 : ℝ)/(c-2/3) + 2)
  refine ⟨N,?_⟩
  intro W _ _ K hn _ hl
  apply fractional_of_essential
  intro u v huv
  have hn' : (N : ℝ) ≤ K.order := by unfold Complex.order; exact_mod_cast hn
  have hg := (div_le_iff₀ (sub_pos.mpr hc)).mp
    (show (2/3 : ℝ)/(c-2/3) ≤ K.order - 2 by linarith)
  linarith [hl u v huv]

theorem fractional_threshold_eq {ε : ℝ} (he : 0 ≤ ε) :
    fractionalSTSThreshold ε = 2/3 := by
  refine le_antisymm ?_ (fractionalSTSThreshold_ge_two_thirds he)
  by_contra! h
  let c := min ((fractionalSTSThreshold ε + 2/3)/2) (1 : ℝ)
  have hc : 2/3 < c := lt_min (by linarith) (by norm_num)
  have hmem : c ∈ {x : ℝ | x ∈ Set.Icc 0 1 ∧ STSBound ε x} :=
    ⟨⟨by linarith, min_le_right _ _⟩, sts_upper ε hc⟩
  have hu : fractionalSTSThreshold ε ≤ c := csInf_le ⟨0,fun _ hx => hx.1.1⟩ hmem
  linarith [show c ≤ (fractionalSTSThreshold ε + 2/3)/2 from min_le_left _ _]

theorem actual_shadow_eq {ε : ℝ} (he : 0 ≤ ε) :
    sInf {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSShadowBound ε c} = 2/3 :=
  (fractionalSTSThreshold_eq_shadow ε).symm.trans (fractional_threshold_eq he)

theorem threshold_tendsto :
    Tendsto fractionalSTSThreshold (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (2/3)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε he
  exact (fractional_threshold_eq (Set.mem_Ioi.mp he).le).symm

theorem fractional_sts_eq : fractionalSTSLowerEnvelope = 2/3 := by
  let : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique fractionalSTSThreshold_tendsto threshold_tendsto

end DLP.LiuBridge


#print axioms FractionalTripartite.DirectedTriangles.circulation_decomposition
#print axioms DLP.Published.fractionalSTSThreshold_ge_two_thirds
#print axioms DLP.LiuBridge.fractional_of_local
#print axioms DLP.LiuBridge.fractional_of_region
#print axioms DLP.LiuBridge.region_in_domain
#print axioms DLP.LiuBridge.fractional_of_essential
#print axioms DLP.LiuBridge.sts_upper
#print axioms DLP.LiuBridge.fractional_threshold_eq
#print axioms DLP.LiuBridge.actual_shadow_eq
#print axioms DLP.LiuBridge.threshold_tendsto
#print axioms DLP.LiuBridge.fractional_sts_eq

/- Quantitative adaptation of Qingyong Liu's circulation argument, CC BY 4.0.
   See README.md for provenance and scope. -/
namespace FractionalTripartite.DirectedTriangles
variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

/-- A separate budget for each occurrence of an arc in a permitted cycle. -/
def localMass (h : T → Fin 3 → ℝ) (e : E) : ℝ :=
  ∑ t, ∑ i, if G.edge t i = e then h t i else 0

theorem weighted_dual (b : E → ℝ) (hb : ∀ e, 0 ≤ b e)
    (bal : G.Circulation b)
    (h : T → Fin 3 → ℝ) (hn : ∀ t i, 0 ≤ h t i)
    (cap : ∀ t i j, i ≠ j → h t i ≤ b (G.edge t j))
    (htail : ∀ e, 2 * G.tailSum b (G.tail e) ≤ 3 * G.localMass h e)
    (hhead : ∀ e, 2 * G.tailSum b (G.head e) ≤ 3 * G.localMass h e)
    (c : E → ℝ) (htri : ∀ t, (∑ i, c (G.edge t i)) ≤ 0) :
    (∑ e, c e * b e) ≤ 0 := by
  obtain ⟨x,hx,hcirc,hmax⟩ := G.potential_max c
  let d := G.tailSum x
  let D := G.tailSum b
  let a := G.arcCost x d
  let H := G.cubeSum d
  let A (t : T) := (3/2 : ℝ) * ∑ i, h t i * a (G.edge t i)
  let w (t : T) := A t / H t
  have ha (e : E) : 0 ≤ a e :=
    mul_nonneg (hx e) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hH (t : T) : 0 ≤ H t :=
    sum_nonneg fun i _ => pow_nonneg (G.tailSum_nonneg hx _) _
  have hw (t : T) : 0 ≤ w t :=
    div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2)
      (sum_nonneg fun i _ => mul_nonneg (hn t i) (ha _))) (hH t)
  have cancel (t : T) : w t * H t = A t := by
    by_cases hz : H t = 0
    · have hc := G.cost_cancel hx t
      change _ * H t = (3/2 : ℝ) * ∑ i, a (G.edge t i) at hc
      rw [hz,mul_zero] at hc
      have hsum : ∑ i, a (G.edge t i) = 0 := by linarith
      have hi (i : Fin 3) : a (G.edge t i) = 0 := le_antisymm
        ((single_le_sum (f := fun j => a (G.edge t j)) (fun j _ => ha _) (mem_univ i)).trans
          hsum.le) (ha _)
      simp [A,hz,hi]
    · exact div_mul_cancel₀ _ hz
  have hzload (e : E) (he : x e = 0) : G.edgeLoad w e ≤ 2*b e := by
    have hz := G.zero_edge_bound hx hcirc e he
    rw [G.edgeLoad_occ] at hz ⊢
    calc
      _ ≤ ∑ p : G.Occ e, b e * G.triangleWeight x d p.val.1 := by
        apply sum_le_sum
        rintro ⟨⟨t,j⟩,hj⟩ _
        change G.edge t j = e at hj
        change A t / H t ≤ b e * (G.triangleCost x d t / H t)
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (hH t)
        change (3/2 : ℝ) * _ ≤ b e * (3/2 * ∑ i, a (G.edge t i))
        rw [mul_left_comm (b e), Finset.mul_sum (a := b e)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro i _
        by_cases hij : i = j
        · subst i
          simp [hj,a,arcCost,he]
        · exact mul_le_mul_of_nonneg_right ((cap t i j hij).trans_eq (congrArg b hj)) (ha _)
      _ ≤ 2*b e := by
        rw [← Finset.mul_sum, mul_comm 2]
        exact mul_le_mul_of_nonneg_left hz (hb e)
  let r : E → ℝ := fun e => 2*b e - G.edgeLoad w e
  have hr1 (v : V) : G.tailSum r v = 2 * D v - G.vertexLoad w v := by
    simp only [r, G.tail_sub, G.tail_edgeLoad]
    congr 1
    simp only [D, tailSum, Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    split <;> simp
  have hr2 (v : V) : G.headSum r v = 2 * D v - G.vertexLoad w v := by
    simp only [r, G.head_sub, G.head_edgeLoad]
    congr 1
    rw [show D v = G.headSum b v from bal v]
    simp only [headSum, Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    split <;> simp
  have hr0 (e : E) (he : x e = 0) : 0 ≤ r e := sub_nonneg.mpr (hzload e he)
  have hopt := derivative_nonpos_of_eventually (G.potential_derivative c x r) (by
    filter_upwards [eventually_nonneg_step hx hr0] with s hs
    simp only [zero_mul, add_zero]
    apply hmax _ hs
    intro v
    rw [G.tail_add_smul, G.head_add_smul, hcirc v, hr1 v, hr2 v])
  have hlin : 2*(∑ e, c e * b e) ≤ ∑ e, c e * r e := by
    have hh := sum_nonpos fun t (_ : t ∈ Finset.univ) =>
      mul_nonpos_of_nonneg_of_nonpos (hw t) (htri t)
    simp only [r, mul_sub, Finset.sum_sub_distrib, G.finish_edgeLoad]
    simp_rw [mul_left_comm (c _) (2:ℝ), ← Finset.mul_sum]
    linarith
  have hcost : (∑ v, d v^3 * G.vertexLoad w v) =
      ∑ e, (3/2 : ℝ)*G.localMass h e * a e := by
    rw [G.finish_vertexLoad]
    change (∑ t, w t * H t) = _
    simp_rw [cancel]
    simp only [A,localMass,Finset.mul_sum,Finset.sum_mul]
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [mul_ite, ite_mul, mul_assoc]
  have hst : (∑ v, d v^3 * (2*D v)) =
      ∑ e, x e * (D (G.tail e) * d (G.tail e)^2 + D (G.head e) * d (G.head e)^2) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← G.sum_tail x (fun v => D v*d v^2), ← G.sum_head x (fun v => D v*d v^2),
        ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [← hcirc v]
    change d v^3*(2*D v) = d v*(D v*d v^2)+d v*(D v*d v^2)
    ring
  have hpen : (∑ v, d v^3 * (2*D v)) ≤ ∑ v, d v^3 * G.vertexLoad w v := by
    rw [hst,hcost]
    apply sum_le_sum
    intro e _
    have h₁ : D (G.tail e) ≤ (3/2 : ℝ)*G.localMass h e := by
      unfold D; linarith [htail e]
    have h₂ : D (G.head e) ≤ (3/2 : ℝ)*G.localMass h e := by
      unfold D; linarith [hhead e]
    calc
      _ ≤ x e * ((3/2 : ℝ)*G.localMass h e*d (G.tail e)^2 +
                  (3/2 : ℝ)*G.localMass h e*d (G.head e)^2) := by
        gcongr
        exact hx e
      _ = _ := by unfold a arcCost; ring
  have hpr : (∑ v, d v^3 * G.tailSum r v) ≤ 0 := by
    simp only [hr1, mul_sub, Finset.sum_sub_distrib]
    linarith
  change (∑ e, c e*r e) - (∑ v, d v^3*G.tailSum r v) ≤ 0 at hopt
  linarith

end FractionalTripartite.DirectedTriangles

#print axioms FractionalTripartite.DirectedTriangles.weighted_dual

namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

private theorem lifted_dual (b : Sym2 V → ℝ)
    (hb : ∀ u v, C.graph.Adj u v → 1 ≤ b s(u,v))
    (hB : ∀ u v, C.graph.Adj u v →
      2 * (∑ z, if C.graph.Adj u z then b s(u,z) else 0) ≤ 3 * ((C.link u v).card : ℝ))
    (φ : Sym2 V → ℝ) (hφ : C.Covered φ) :
    0 ≤ C.edgeSum (fun e => b e * φ e) := by
  let G := liftGraph C
  let B : Fin 3 × Arc C → ℝ := fun e => b s(e.2.val.1,e.2.val.2)
  let c : Fin 3 × Arc C → ℝ := fun e => -φ s(e.2.val.1,e.2.val.2)
  have hbal : G.Circulation B := by
    rintro ⟨i,u⟩
    let rev : (Fin 3 × Arc C) ≃ (Fin 3 × Arc C) :=
      { toFun := fun a => (a.1-1,⟨(a.2.val.2,a.2.val.1),a.2.property.symm⟩)
        invFun := fun a => (a.1+1,⟨(a.2.val.2,a.2.val.1),a.2.property.symm⟩)
        left_inv := fun a => by simp
        right_inv := fun a => by simp }
    unfold DirectedTriangles.tailSum DirectedTriangles.headSum
    apply Fintype.sum_equiv rev
    intro a
    simp [rev,G,liftGraph,B,show s(a.2.val.2,a.2.val.1) = s(a.2.val.1,a.2.val.2)
      from Sym2.eq_swap]
  have hsum (i : Fin 3) (u : V) :
      G.tailSum B (i,u) = ∑ z, if C.graph.Adj u z then b s(u,z) else 0 := by
    unfold DirectedTriangles.tailSum
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [G,liftGraph,B,Prod.mk.injEq,ite_and,Finset.sum_ite_eq',mem_univ,ite_true]
    rw [sum_arc C (fun v w => if v = u then b s(v,w) else 0), Finset.sum_comm]
    apply sum_congr rfl
    intro w _
    rw [sum_eq_single u]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
  have hmass (e : Fin 3 × Arc C) :
      ((C.link e.2.val.1 e.2.val.2).card : ℝ) ≤ G.localMass (fun _ _ => 1) e := by
    change _ ≤ G.edgeLoad (fun _ => 1) e
    rw [G.edgeLoad_occ]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
    exact occ_lower C e
  have h1 (e : Fin 3 × Arc C) : 1 ≤ B e := hb _ _ e.2.property
  have ht (t : Cycle C) : (∑ i, c (G.edge t i)) ≤ 0 := by
    rw [Fin.sum_univ_three]
    change -φ s(t.val 0,t.val 1) + -φ s(t.val 1,t.val 2) + -φ s(t.val 2,t.val 0) ≤ 0
    rw [show s(t.val 2,t.val 0) = s(t.val 0,t.val 2) from Sym2.eq_swap]
    linarith [hφ _ _ _ t.property]
  have htail (e : Fin 3 × Arc C) : 2 * G.tailSum B (G.tail e) ≤
      3 * G.localMass (fun _ _ => 1) e := by
    change 2 * G.tailSum B (e.1,e.2.val.1) ≤ _
    rw [hsum]
    exact (hB _ _ e.2.property).trans (mul_le_mul_of_nonneg_left (hmass e) (by norm_num))
  have hhead (e : Fin 3 × Arc C) : 2 * G.tailSum B (G.head e) ≤
      3 * G.localMass (fun _ _ => 1) e := by
    change 2 * G.tailSum B (e.1+1,e.2.val.2) ≤ _
    rw [hsum]
    have hv := hB _ _ e.2.property.symm
    rw [C.link_comm] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (hmass e) (by norm_num))
  have h := G.weighted_dual B (fun e => zero_le_one.trans (h1 e)) hbal
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ _ => h1 _) htail hhead c ht
  have heq : (∑ a : Arc C, -φ s(a.val.1,a.val.2) * b s(a.val.1,a.val.2)) =
      -C.edgeSum (fun e => b e * φ e) := by
    rw [sum_arc C (fun u v => -φ s(u,v) * b s(u,v))]
    simp only [Complex.edgeSum, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    split <;> ring
  simp only [Fintype.sum_prod_type, c, B, heq, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  linarith

theorem robust_local {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ u v, C.graph.Adj u v →
      2 * (1+k) * C.degree u ≤ 3 * ((C.link u v).card : ℝ))
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ k/(2+k)) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  apply C.weights_of_negative_dual k hk _ b hb
  intro φ hφ
  let m (e : Sym2 V) := if φ e < 0 then 1+k else 1
  have h1 (e) : 1 ≤ m e := by unfold m; split <;> linarith
  have h2 (e) : m e ≤ 1+k := by unfold m; split <;> linarith
  have hB (u v : V) (huv : C.graph.Adj u v) :
      2 * (∑ z, if C.graph.Adj u z then m s(u,z) else 0) ≤ 3 * ((C.link u v).card : ℝ) := by
    apply le_trans _ (h u v huv)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Finset.sum_filter]
    change (∑ z ∈ C.nbrs u, m s(u,z)) ≤ _
    exact (sum_le_sum (fun z (_ : z ∈ C.nbrs u) => h2 s(u,z))).trans
      (by simp only [Complex.degree,sum_const,nsmul_eq_mul]; exact (mul_comm _ _).le)
  have hh := lifted_dual C m (fun _ _ _ => h1 _) hB φ hφ
  have he : (fun e => m e * φ e) = (fun e => φ e - k * max (-φ e) 0) := by
    funext e
    unfold m
    split
    · rw [max_eq_left (by linarith : 0 ≤ -φ e)]
      ring
    · rw [max_eq_right (by linarith : -φ e ≤ 0)]
      ring
  rw [he,C.edgeSum_sub,C.edgeSum_mul] at hh
  linarith

end DLP.LiuBridge
#print axioms DLP.LiuBridge.robust_local

namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

theorem robust_mixed {d₁ d₂ σ k : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 4*d₁+3*d₂ ≤ 1-σ) (hk : 0 ≤ k) (hk' : 2*k*(1-d₁) ≤ σ)
    (hk1 : 2*k ≤ 1)
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ k/(2+k)) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  apply robust_local C hk _ b hb
  intro u v huv
  have hi : C.degree u + C.degree v - C.order ≤ ((C.common u v).card : ℝ) :=
    card_inter_lower (C.nbrs u) (C.nbrs v)
  have he : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card :=
    by exact_mod_cast C.missing_card_add_link u v
  have hu := mul_le_mul_of_nonneg_left (hd.degree u) (sub_nonneg.mpr hk1)
  linarith only [hi,he,hu,hd.degree v,hd.missing u v huv,
    mul_le_mul_of_nonneg_right hs C.order_nonneg,
    mul_le_mul_of_nonneg_right hk' C.order_nonneg]

theorem robust_region {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 4*d₁+3*d₂ ≤ 1-σ) (hd₁ : 0 ≤ d₁) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1)
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ σ/(4+σ)) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  apply robust_mixed C hd hs (k := σ/2) (by positivity)
    (by nlinarith [mul_nonneg hσ hd₁]) (by linarith) b
  intro u v huv
  rw [show σ/2/(2+σ/2) = σ/(4+σ) by
    rw [div_eq_div_iff (by positivity : 2+σ/2 ≠ 0) (by positivity : 4+σ ≠ 0)]
    ring]
  exact hb u v huv

/-- The total loss estimate for clipping the red stars only needs to be proved
    for a single price function at a time. P is red mass, B blue mass. -/
theorem clipped_margin {P B k η : ℝ} (hk : 0 ≤ k) (hη : 0 ≤ η)
    (h : k * (P-η*B) ≤ B-P) :
    (k*(1-η)/(1+k*η))*P ≤ B-P := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1+k*η)]
  linarith

end DLP.LiuBridge
#print axioms DLP.LiuBridge.robust_mixed
#print axioms DLP.LiuBridge.clipped_margin

namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

theorem robust_of_clipping {σ t η : ℝ} (hs : 0 ≤ σ) (ht : 0 < t)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hlocal : ∀ u v, C.graph.Adj u v →
      2*C.degree u + σ*C.order ≤ 3 * ((C.link u v).card : ℝ))
    (clip : ∀ φ : Sym2 V → ℝ, C.Covered φ →
      ∃ g : Sym2 V → ℝ, (∀ e, 0 ≤ g e) ∧
      (∀ u, (∑ v ∈ C.nbrs u, g s(u,v)) ≤ t * C.order) ∧
      C.edgeSum (fun e => max (-φ e) 0) - η * C.edgeSum (fun e => max (φ e) 0)
        ≤ C.edgeSum (fun e => -φ e * g e))
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ σ*(1-η)/(4*t+σ*(1+η))) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  let k := σ/(2*t)
  let a := k*(1-η)/(1+k*η)
  have hk : 0 ≤ k := by unfold k; positivity
  have hn : 0 ≤ 1-η := sub_nonneg.mpr hη1
  have ha : 0 ≤ a := by unfold a; positivity
  refine C.weights_of_negative_dual a ha ?_ b ?_
  · intro φ hφ
    obtain ⟨g,hg,hrow,hcost⟩ := clip φ hφ
    let m (e : Sym2 V) := 1 + k * g e
    have h1 (e) : 1 ≤ m e := le_add_of_nonneg_right (mul_nonneg hk (hg e))
    have hB (u v : V) (huv : C.graph.Adj u v) :
        2 * (∑ z, if C.graph.Adj u z then m s(u,z) else 0) ≤ 3 * ((C.link u v).card : ℝ) := by
      rw [← Finset.sum_filter]
      change 2 * (∑ z ∈ C.nbrs u, (1 + k * g s(u,z))) ≤ _
      rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul, mul_one]
      have hr := mul_le_mul_of_nonneg_left (hrow u) hk
      have hl := hlocal u v huv
      unfold Complex.degree at hl
      rw [← mul_assoc, show k*t = σ/2 by unfold k; field_simp] at hr
      linarith
    have hh := lifted_dual C m (fun _ _ _ => h1 _) hB φ hφ
    have he : (fun e => m e * φ e) = (fun e => φ e - k * (-φ e * g e)) := by
      funext e
      unfold m
      ring
    rw [he,C.edgeSum_sub,C.edgeSum_mul] at hh
    have hd : C.edgeSum φ =
        C.edgeSum (fun e => max (φ e) 0) - C.edgeSum (fun e => max (-φ e) 0) := by
      rw [← C.edgeSum_sub]
      congr 1
      funext e
      rcases le_total 0 (φ e) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith : -φ e ≤ 0),sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -φ e)]
        ring
    rw [hd] at hh ⊢
    exact clipped_margin (P := C.edgeSum (fun e => max (-φ e) 0))
      (B := C.edgeSum (fun e => max (φ e) 0)) hk hη
      ((mul_le_mul_of_nonneg_left hcost hk).trans (sub_nonneg.mp hh))
  · intro u v huv
    have he : a / (2+a) = σ*(1-η)/(4*t+σ*(1+η)) := by
      rw [div_eq_div_iff (by positivity : 2+a ≠ 0) (by positivity : 4*t+σ*(1+η) ≠ 0)]
      have ha' : a * (1+k*η) = k*(1-η) := div_mul_cancel₀ _ (by positivity)
      have hkt : k * (2*t) = σ := div_mul_cancel₀ _ (by positivity)
      rw [← hkt]
      linear_combination 4*t * ha'
    rw [he]
    exact hb u v huv
end DLP.LiuBridge
#print axioms DLP.LiuBridge.robust_of_clipping

namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)
private def redPrice (φ : Sym2 V → ℝ) (u v : V) :=
  if C.graph.Adj u v then max (-φ s(u,v)) 0 else 0

private theorem star_bound {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {δ : ℝ} (ha : d₁ + d₂ ≤ δ) (φ : Sym2 V → ℝ) (hc : C.Covered φ) (u : V) :
    2 * (C.redDegree φ u - δ*C.order) * (∑ v, redPrice C φ u v) ≤
      C.edgeSum (fun e => max (φ e) 0) := by
  let p := redPrice C φ u
  let f (v w : V) := if w ∈ C.redLeft φ u v then p v else 0
  have hr (v : V) : (C.redDegree φ u - δ*C.order) * p v ≤ ∑ w, f v w := by
    simp only [f, ← Finset.sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    by_cases hv : C.graph.Adj u v
    · have hp : 0 ≤ p v := by simp [p,redPrice,hv]
      exact mul_le_mul_of_nonneg_right (by
        linarith [C.redLeft_card_lower_raw φ hd hv,
          mul_le_mul_of_nonneg_right ha C.order_nonneg]) hp
    · simp [p,redPrice,hv]
  have hf (v w : V) : f v w + f w v ≤
      if C.graph.Adj v w then max (φ s(v,w)) 0 else 0 := by
    by_cases ht : C.Tri u v w
    · obtain ⟨huv,huw,hvw⟩ := C.tri_adj ht
      have ht' := (C.tri_swap_right u v w).mp ht
      have hcov := hc u v w ht
      simp only [f, C.mem_redLeft, ht, ht', true_and, p, redPrice, huv, huw, hvw, ite_true]
      have hp := le_max_left (φ s(v,w)) 0
      have hz := le_max_right (φ s(v,w)) 0
      simp only [max_def]
      split_ifs <;> linarith
    · have ht' := mt (C.tri_swap_right u v w).mpr ht
      simp only [f, C.mem_redLeft, ht, ht', false_and, ite_false, zero_add]
      split
      · exact le_max_right _ _
      · exact le_rfl
  have hrow := sum_le_sum (fun v (_ : v ∈ univ) => hr v)
  rw [← Finset.mul_sum] at hrow
  have htot := sum_le_sum (fun v (_ : v ∈ univ) =>
    sum_le_sum (fun w (_ : w ∈ univ) => hf v w))
  simp only [sum_add_distrib] at htot
  rw [show (∑ v, ∑ w, f w v) = ∑ v, ∑ w, f v w from sum_comm] at htot
  change _ ≤ C.edgeSum (fun e => max (φ e) 0) at htot
  change 2 * _ * (∑ v, p v) ≤ _
  linarith

private theorem clip_scalar {r n m P B t δ η : ℝ} (hn : 0 < n) (ht : 0 < t) (hη : 0 ≤ η)
    (hq : (n-r)*(r-t*n) ≤ η*r*(r-δ*n))
    (hr : t*n < r) (hU : m + r ≤ n) (hP : 0 ≤ P)
    (hp : 2*(r-δ*n)*P ≤ B) :
    m * (2 * ((r-t*n)/r) * P) ≤ η * B := by
  have hr0 : 0 < r := (mul_pos ht hn).trans hr
  have h1 := (mul_le_mul_of_nonneg_right (show m ≤ n-r by linarith)
    (sub_nonneg.mpr hr.le)).trans hq
  have h2 := mul_le_mul_of_nonneg_right h1 hP
  field_simp
  nlinarith only [h2,mul_le_mul_of_nonneg_right hp (mul_nonneg hη hr0.le)]

end DLP.LiuBridge

namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

private theorem clip_stars {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {t δ η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) (ha : d₁+d₂ ≤ δ)
    (hd₂ : 1+d₂ ≤ 2*t)
    (hquad : ∀ n r : ℝ, (n-r)*(r-t*n) ≤ η*r*(r-δ*n))
    (φ : Sym2 V → ℝ) (hc : C.Covered φ) :
    ∃ g : Sym2 V → ℝ, (∀ e, 0 ≤ g e) ∧
      (∀ u, (∑ v ∈ C.nbrs u, g s(u,v)) ≤ t * C.order) ∧
      C.edgeSum (fun e => max (-φ e) 0) - η * C.edgeSum (fun e => max (φ e) 0)
        ≤ C.edgeSum (fun e => -φ e * g e) := by
  let n := C.order
  let r := C.redDegree φ
  let U := univ.filter fun u => t*n < r u
  let B := C.edgeSum (fun e => max (φ e) 0)
  let p := redPrice C φ
  let P (u : V) := ∑ v, p u v
  let l (u : V) := if t*n < r u then (r u - t*n)/r u else 0
  have ln (u : V) : 0 ≤ l u := by
    have hn := C.order_pos u
    dsimp [l,n]
    have htn := mul_pos ht hn
    split
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  have lu (u : V) : l u ≤ 1 := by
    have hn := C.order_pos u
    dsimp [l,n]
    have htn := mul_pos ht hn
    split
    · rw [div_le_iff₀ (by linarith : 0 < r u)]
      linarith
    · norm_num
  have pn (u v : V) : 0 ≤ p u v := by
    unfold p redPrice
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hU (u : V) (hu : u ∈ U) : (U.card : ℝ) + r u ≤ n := by
    have hru := (mem_filter.mp hu).2
    have hdis : Disjoint U (C.redNbrs φ u) := by
      apply Finset.disjoint_left.mpr
      intro v hv hred
      have hrv := (mem_filter.mp hv).2
      obtain ⟨huv,hr⟩ := (C.mem_redNbrs φ).mp hred
      have hh := C.redDegree_add_le φ hd hc huv hr
      change r u + r v ≤ (1+d₂)*n at hh
      have haux := mul_le_mul_of_nonneg_right hd₂ C.order_nonneg
      change (1+d₂)*n ≤ 2*t*n at haux
      linarith
    have hcard := card_le_univ (U ∪ C.redNbrs φ u)
    rw [card_union_of_disjoint hdis] at hcard
    change (U.card : ℝ) + ((C.redNbrs φ u).card : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hcard
  have htotal : (∑ u, 2*l u*P u) ≤ η * B := by
    rw [← sum_subset (subset_univ U) (by
      intro u _ hnu
      have hru : ¬ t*n < r u := fun h => hnu (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [l,hru] : ∀ u ∈ univ, u ∉ U → 2*l u*P u = 0)]
    by_cases hne : U.Nonempty
    · have hm : (0 : ℝ) < U.card := by exact_mod_cast card_pos.mpr hne
      apply le_of_mul_le_mul_left _ hm
      rw [Finset.mul_sum]
      have hi (u : V) (hu : u ∈ U) : (U.card : ℝ) * (2*l u*P u) ≤ η*B := by
        have hr := (mem_filter.mp hu).2
        rw [show l u = (r u - t*n)/r u from ite_eq_left hr]
        exact clip_scalar (C.order_pos u) ht hη (hquad n (r u)) hr (hU u hu)
          (sum_nonneg (fun v _ => pn u v)) (star_bound C hd ha φ hc u)
      exact (sum_le_sum hi).trans (by rw [sum_const,nsmul_eq_mul])
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      have hb : 0 ≤ B := by
        unfold B Complex.edgeSum
        refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
        split
        · exact le_max_right _ _
        · exact le_rfl
      positivity
  let g : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v => if φ s(u,v) < 0 then max (1-(l u+l v)) 0 else 0, by
      intro u v
      dsimp only
      rw [show s(u,v) = s(v,u) from Sym2.eq_swap,add_comm (l u)]⟩
  have gval (u v : V) : g s(u,v) =
      if φ s(u,v) < 0 then max (1-(l u+l v)) 0 else 0 := rfl
  refine ⟨g,?_,?_,?_⟩
  · intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [gval]
      split
      · exact le_max_right _ _
      · exact le_rfl
  · intro u
    have hrow : (∑ v ∈ C.nbrs u, g s(u,v)) ≤
        ∑ v ∈ C.nbrs u, if φ s(u,v) < 0 then 1-l u else 0 := by
      apply sum_le_sum
      intro v _
      rw [gval]
      split
      · exact max_le (by linarith [ln v]) (by linarith [lu u])
      · exact le_rfl
    apply hrow.trans
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    change r u * (1-l u) ≤ t*n
    unfold l
    split
    · have hn : 0 < n := C.order_pos u
      have hr : 0 < r u := by linarith [mul_pos ht hn]
      field_simp
      linarith
    · linarith
  · have he (u v : V) : p u v -
        (if C.graph.Adj u v then -φ s(u,v) * g s(u,v) else 0) ≤
          l u * p u v + l v * p v u := by
      have hsym : p v u = p u v := by
        unfold p redPrice
        rw [show s(v,u) = s(u,v) from Sym2.eq_swap,C.graph.adj_comm v u]
      rw [hsym,gval]
      by_cases huv : C.graph.Adj u v
      · simp only [p,redPrice,huv,ite_true]
        split
        · rename_i h
          rw [max_eq_left (by linarith : 0 ≤ -φ s(u,v))]
          linarith [mul_le_mul_of_nonneg_left (le_max_left (1-(l u+l v)) 0)
            (show 0 ≤ -φ s(u,v) by linarith)]
        · rw [max_eq_right (by linarith : -φ s(u,v) ≤ 0)]
          ring_nf
          exact le_rfl
      · simp [p,redPrice,huv]
    have hall := sum_le_sum (fun u (_ : u ∈ univ) =>
      sum_le_sum (fun v (_ : v ∈ univ) => he u v))
    simp only [sum_sub_distrib,sum_add_distrib] at hall
    rw [show (∑ u, ∑ v, l v * p v u) = ∑ u, ∑ v, l u * p u v from sum_comm] at hall
    simp only [← Finset.mul_sum] at hall
    simp only [mul_assoc, ← Finset.mul_sum] at htotal
    change C.edgeSum (fun e => max (-φ e) 0) - C.edgeSum (fun e => -φ e * g e)
      ≤ (∑ u, l u * P u) + ∑ u, l u * P u at hall
    change _ - η * B ≤ _
    linarith

end DLP.LiuBridge

namespace DLP.LiuBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)

/-- A clipping level t and a homogeneous quadratic certificate for the price loss. -/
theorem robust_parametric {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 4*d₁+3*d₂ ≤ 1-σ) (hσ : 0 ≤ σ)
    {t δ η : ℝ} (ht : 0 < t) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (ha : d₁+d₂ ≤ δ) (hd₂ : 1+d₂ ≤ 2*t)
    (hquad : ∀ n r : ℝ, (n-r)*(r-t*n) ≤ η*r*(r-δ*n))
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ σ*(1-η)/(4*t+σ*(1+η))) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  refine robust_of_clipping C hσ ht hη hη1 ?_ (clip_stars C hd ht hη ha hd₂ hquad) b hb
  intro u v huv
  have hi : C.degree u + C.degree v - C.order ≤ ((C.common u v).card : ℝ) :=
    card_inter_lower (C.nbrs u) (C.nbrs v)
  have he : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card :=
    by exact_mod_cast C.missing_card_add_link u v
  linarith [hd.degree u,hd.degree v,hd.missing u v huv,
    mul_le_mul_of_nonneg_right hs C.order_nonneg]

/-- A uniform radius throughout the strict mixed triangle. -/
theorem robust_clipped_region {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (hs : 4*d₁+3*d₂ ≤ 1-σ) (hd₁ : 0 ≤ d₁) (hσ : 0 ≤ σ)
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ 174*σ/(500+201*σ)) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  refine robust_parametric C hd hs hσ (t := 2/3) (δ := 1/3) (η := 9/125)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) ?_ b ?_
  · intro n r
    nlinarith only [sq_nonneg (402*r-317*n),sq_nonneg n]
  · intro u v huv
    rw [show σ*(1-9/125)/(4*(2/3)+σ*(1+9/125)) = 174*σ/(500+201*σ) by
      rw [div_eq_div_iff (by positivity : 4*(2/3)+σ*(1+9/125) ≠ 0)
        (by positivity : 500+201*σ ≠ 0)]
      ring]
    exact hb u v huv

/-- Explicit certificate at the original mixed point. -/
theorem robust_at_twelve_percent (hd : C.Dense (3/25) (1/6))
    (b : Sym2 V → ℝ) (hb : ∀ u v, C.graph.Adj u v → |b s(u,v)-1| ≤ 2631/353369) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ t, t ∉ C.faces → w t = 0) ∧
      ∀ u v, C.graph.Adj u v →
        ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, w t = b s(u,v) := by
  refine robust_parametric C hd (σ := 1/50) (by norm_num) (by norm_num)
    (t := 7/12) (δ := 43/150) (η := 123/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ b ?_
  · intro n r
    nlinarith only [sq_nonneg (336900*r-242789*n),sq_nonneg n]
  · intro u v huv
    exact (hb u v huv).trans (by norm_num)

end DLP.LiuBridge
#print axioms DLP.LiuBridge.robust_region
#print axioms DLP.LiuBridge.robust_clipped_region
#print axioms DLP.LiuBridge.robust_parametric
#print axioms DLP.LiuBridge.robust_at_twelve_percent
