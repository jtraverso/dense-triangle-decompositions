import FixedPacking
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset
namespace Response
variable {E : Type*} [Fintype E] [DecidableEq E]

noncomputable section

def act (M : E → E → ℝ) (x : E → ℝ) (i : E) := ∑ j, M i j * x j

/-- N can be taken as twice the order. S i contains i and its line-graph
neighbors. A disjoint edge has at most four neighbors in S i. -/
structure Local (M : E → E → ℝ) (S : E → Finset E) (N K : ℝ) : Prop where
  pos : 0 < N
  nn : 0 ≤ K
  size : (Fintype.card E : ℝ) ≤ N^2
  mem : ∀ i, i ∈ S i
  small : ∀ i, ((S i).card : ℝ) ≤ N
  sym : ∀ i j, M i j = M j i
  diag : ∀ i, 1 ≤ M i i
  off : ∀ i j, i ≠ j → |M i j| ≤ K/N
  supp : ∀ i j, j ∉ S i → M i j = 0
  boundary : ∀ i j, j ∉ S i → ∑ k ∈ S i, |M k j| ≤ 4*K/N
  coerc : ∀ x : E → ℝ, ∑ i, (x i)^2 ≤ ∑ i, x i * act M x i

variable {M : E → E → ℝ} {S : E → Finset E} {N K : ℝ}
def Column (M : E → E → ℝ) (f : E) (x : E → ℝ) :=
  ∀ i, act M x i = if i = f then 1 else 0

omit [DecidableEq E] in
private theorem energy (h : Local M S N K) (x : E → ℝ) :
    ∑ i, (x i)^2 ≤ ∑ i, (act M x i)^2 := by
  have hr : ∑ i, 2 * (x i * act M x i) ≤ ∑ i, ((x i)^2 + (act M x i)^2) :=
    sum_le_sum fun i _ => by nlinarith only [sq_nonneg (x i - act M x i)]
  rw [← mul_sum, sum_add_distrib] at hr
  linarith only [hr,h.coerc x]

omit [Fintype E] [DecidableEq E] in
private theorem mass (I : Finset E) (x : E → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hc : (I.card : ℝ) * (∑ i ∈ I, (x i)^2) ≤ b^2) :
    ∑ i ∈ I, |x i| ≤ b := by
  have ht := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => |x i|)
  simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one] at ht
  exact le_of_sq_le_sq (ht.trans hc) hb

private theorem subtract_diag (h : Local M S N K) {f : E} {x : E → ℝ}
    (hx : Column M f x) :
    ∀ i, ∑ j ∈ S i, |x j| ≤ 1+K := by
  have hn := h.pos
  have hk := h.nn
  let a := 1/M f f
  have ha : |a| ≤ 1 := by
    have hp : 0 < M f f := by linarith [h.diag f]
    rw [abs_of_pos (show 0 < a by unfold a; positivity)]
    exact div_le_self (by norm_num) (h.diag f)
  let d (i : E) := if i = f then a else 0
  let z (i : E) := x i - d i
  have eq (i : E) : act M z i = (if i = f then 1 else 0) - M i f * a := by
    simp only [act,z,mul_sub,sum_sub_distrib]
    rw [show (∑ j, M i j*x j) = _ from hx i]
    simp [d]
  have pt (i : E) : (act M z i)^2 ≤ if i ∈ S f then (K/N)^2 else 0 := by
    rw [eq]
    by_cases hi : i = f
    · subst i
      have hp : 0 < M f f := by linarith [h.diag f]
      simp [h.mem,a, hp.ne', sq_nonneg]
    rw [ite_eq_right hi, zero_sub, neg_sq]
    split
    · apply sq_le_sq.mpr
      rw [abs_mul,abs_of_nonneg (show 0 ≤ K/N by positivity)]
      simpa using mul_le_mul (h.off i f hi) ha (abs_nonneg _) (by positivity)
    · rename_i hi'
      rw [h.sym i f, h.supp f i hi']
      norm_num
  have hz : ∑ j, (z j)^2 ≤ N*(K/N)^2 := by
    apply (energy h z).trans
    apply (sum_le_sum (fun i _ => pt i)).trans
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h.small f) (sq_nonneg _)
  intro i
  have hi : ∑ j ∈ S i, |z j| ≤ K := by
    apply mass _ _ hk
    have hs := (sum_le_sum_of_subset_of_nonneg (subset_univ (S i))
      (fun j _ _ => sq_nonneg (z j))).trans hz
    apply (mul_le_mul (h.small i) hs (by positivity) hn.le).trans
    field_simp
    exact le_rfl
  have hd : ∑ j ∈ S i, |d j| ≤ 1 := by
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ (S i))
      (fun j _ _ => abs_nonneg (d j))).trans
    simpa [d,apply_ite abs] using ha
  apply le_trans _ (show (∑ j ∈ S i, |d j|) + ∑ j ∈ S i, |z j| ≤ 1+K from add_le_add hd hi)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  calc |x j| = |d j + z j| := by unfold z; ring_nf
       _ ≤ _ := abs_add_le _ _

private theorem entry (h : Local M S N K) {f : E} {x : E → ℝ}
    (hx : Column M f x) (i : E) (hi : i ≠ f) :
    |x i| ≤ K/N*(1+K) := by
  have hn := h.pos
  have hk := h.nn
  have hzero : (∑ j ∈ S i, M i j*x j) = 0 := by
    rw [sum_subset (subset_univ (S i)) (fun j _ hj => by rw [h.supp i j hj, zero_mul])]
    exact (hx i).trans (ite_eq_right hi)
  rw [← add_sum_erase _ _ (h.mem i)] at hzero
  calc
    |x i| ≤ |M i i*x i| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) ((h.diag i).trans (le_abs_self _))
    _ = |∑ j ∈ (S i).erase i, M i j*x j| := by rw [eq_neg_of_add_eq_zero_left hzero,abs_neg]
    _ ≤ ∑ j ∈ (S i).erase i, |M i j*x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (S i).erase i, K/N * |x j| := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h.off i j (mem_erase.mp hj).1.symm) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun j _ _ => abs_nonneg (x j))).trans (subtract_diag h hx i)) (by positivity)
-- Global column estimate

def leak (K : ℝ) := 4*K^2*(1+K)
def total (K : ℝ) := 1+K+leak K

private theorem across (h : Local M S N K) {f : E} {x : E → ℝ}
    (hx : Column M f x) (i j : E) (hj : j ∉ S i) (hf : f = i ∨ f ∉ S i) :
    |∑ k ∈ S i, x k * M k j| ≤ leak K / N^2 := by
  have hn := h.pos
  have hk := h.nn
  calc
    _ ≤ ∑ k ∈ S i, |x k * M k j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ S i, K/N*(1+K) * |M k j| := by
      apply sum_le_sum
      intro k hki
      by_cases hkf : k = f
      · have hi : k = i := hkf.trans (hf.resolve_right (fun hh => hh (hkf ▸ hki)))
        rw [hi,h.supp i j hj]
        simp
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (entry h hx k hkf) (abs_nonneg _)
    _ ≤ K/N*(1+K) * (4*K/N) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.boundary i j hj) (by positivity)
    _ = _ := by unfold leak; ring

private theorem column_mass (h : Local M S N K) {f : E} {x : E → ℝ}
    (hx : Column M f x) : ∑ i, |x i| ≤ total K := by
  have hn := h.pos
  have hk := h.nn
  have hl : 0 ≤ leak K := by unfold leak; positivity
  let z (i : E) := if i ∈ S f then 0 else x i
  have hb (i : E) : z i * act M z i ≤ |z i| * (leak K/N^2) := by
    by_cases hi : i ∈ S f
    · simp [z,hi]
    have hi' : i ≠ f := fun he => hi (he.symm ▸ h.mem f)
    have he : act M z i = -(∑ j ∈ S f, x j * M j i) := by
      apply eq_neg_of_add_eq_zero_left
      have hall : act M z i + (∑ j ∈ S f, x j * M j i) = act M x i := by
        have hsum : (∑ j ∈ S f, x j * M j i) =
            ∑ j, if j ∈ S f then x j*M j i else 0 := by
          rw [← sum_filter,filter_mem_eq_inter,univ_inter]
        unfold act
        rw [hsum,← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [h.sym j i]
        by_cases hj : j ∈ S f <;> simp [z,hj,mul_comm]
      rw [hall,hx i,ite_eq_right hi']
    apply (le_abs_self _).trans
    rw [abs_mul,he,abs_neg]
    exact mul_le_mul_of_nonneg_left (across h hx f i hi (Or.inl rfl)) (abs_nonneg _)
  have hm : (∑ i, |z i|) ≤ leak K := by
    have ha := (h.coerc z).trans (sum_le_sum (fun i _ => hb i))
    rw [← sum_mul] at ha
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : E => (1:ℝ)) (fun i => |z i|)
    simp only [one_mul,one_pow,sq_abs,sum_const,nsmul_eq_mul,mul_one,card_univ] at hcs
    have hh := hcs.trans (mul_le_mul h.size ha (by positivity) (sq_nonneg _))
    rw [show N^2*((∑ i, |z i|)*(leak K/N^2)) = (∑ i, |z i|)*leak K by field_simp] at hh
    by_contra! hbad
    nlinarith only [hh,mul_pos (hl.trans_lt hbad) (sub_pos.mpr hbad)]
  rw [← sum_add_sum_compl (S f)]
  apply add_le_add (subtract_diag h hx f)
  apply le_trans _ hm
  calc
    _ = ∑ i ∈ (S f)ᶜ, |z i| := sum_congr rfl fun i hi => by simp [z,mem_compl.mp hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => abs_nonneg _

-- Cancellation across the boundary of an edge neighborhood

private def flux (M : E → E → ℝ) (x y : E → ℝ) (I : Finset E) :=
  ∑ j ∈ Iᶜ, (∑ k ∈ I, x k * M k j) * y j

private theorem flux_bound (h : Local M S N K) {f g : E} {x y : E → ℝ}
    (hx : Column M f x) (hy : Column M g y) (i : E) (hf : f = i ∨ f ∉ S i) :
    |flux M x y (S i)| ≤ leak K / N^2 * total K := by
  have hk := h.nn
  have hn := h.pos
  unfold flux
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ (S i)ᶜ, leak K / N^2 * |y j| := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (across h hx i j (mem_compl.mp hj) hf) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun j _ _ => abs_nonneg (y j))).trans (column_mass h hy)) (by unfold leak; positivity)

private theorem decomp (M : E → E → ℝ) (x y : E → ℝ) (I : Finset E) :
    (∑ i ∈ I, x i*act M y i) =
      (∑ i ∈ I, ∑ j ∈ I, x i * M i j * y j) + flux M x y I := by
  unfold act flux
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm (s := Iᶜ) (t := I),← sum_add_distrib]
  exact sum_congr rfl fun i _ => (sum_add_sum_compl _ _).symm

theorem inverse_locality (h : Local M S N K) {f : E} {x : E → ℝ}
    (hx : Column M f x) (cols : ∀ i, ∃ y, Column M i y) :
    |x f| ≤ 1 ∧ (∀ i, i ≠ f → |x i| ≤ K/N*(1+K)) ∧
    ∀ i, f ∉ S i → |x i| ≤ 2*(leak K / N^2 * total K) := by
  refine ⟨?_, entry h hx, ?_⟩
  · have hem := energy h x
    unfold Column at hx
    simp [hx] at hem
    exact le_of_sq_le_sq (by simpa using (single_le_sum (f := fun i => (x i)^2)
      (fun i _ => sq_nonneg _) (mem_univ f)).trans hem) (by norm_num)
  intro i hi
  obtain ⟨y,hy⟩ := cols i
  have hxy := decomp M x y (S i)
  have hyx := decomp M y x (S i)
  have hc : (∑ k ∈ S i, ∑ j ∈ S i, y k * M k j * x j) =
      ∑ k ∈ S i, ∑ j ∈ S i, x k * M k j * y j := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [h.sym j k]
    ring
  rw [hc] at hyx
  unfold Column at hx hy
  simp [hy, h.mem] at hxy
  simp [hx, hi] at hyx
  have he : x i = flux M x y (S i) - flux M y x (S i) := by linarith
  rw [he,two_mul]
  exact (abs_sub _ _).trans (add_le_add (flux_bound h hx hy i (Or.inr hi))
    (flux_bound h hy hx i (Or.inl rfl)))

omit [DecidableEq E] in
private theorem solve 
    (hc : ∀ x : E → ℝ, ∑ i, (x i)^2 ≤ ∑ i, x i * act M x i) (z : E → ℝ) :
    ∃ y, act M y = z := by
  let L : (E → ℝ) →ₗ[ℝ] (E → ℝ) := {
    toFun := act M
    map_add' := by intros; funext i; simp [act,mul_add,sum_add_distrib]
    map_smul' := by intros; funext i; simp [act,mul_sum,mul_left_comm] }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    have he := hc x
    change act M x = 0 at hx
    simp [hx] at he
    funext i
    have ha := (single_le_sum (f := fun j => (x j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans he
    simp
    nlinarith
  exact LinearMap.injective_iff_surjective.mp inj z

theorem columns_exist (h : Local M S N K) : ∀ i, ∃ y, Column M i y := by
  intro i
  obtain ⟨x,hx⟩ := solve h.coerc (fun j => if j = i then 1 else 0)
  exact ⟨x,fun j => congrFun hx j⟩

#print axioms Response.inverse_locality
#print axioms Response.columns_exist
-- Entropy expansion

variable {T : Type*}

private theorem exp3 {x δ : ℝ} (hx : |x| ≤ δ) (hd : δ ≤ 1) :
    |x^2 - 2*(Real.exp x-1-x)| ≤ δ*x^2 := by
  have h := Real.exp_bound (hx.trans hd) (n := 3) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at h
  have ht : |x|^3 ≤ δ*x^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have ha := abs_le.mp h
  apply abs_le.mpr
  constructor <;> linarith only [ha.1,ha.2,ht,pow_nonneg (abs_nonneg x) 3]

private theorem scalar {p u r s δ : ℝ} (hp : 0 < p) (hu : 0 < u)
    (hr : r = Real.log (p/u)) (hd : |r| ≤ δ) (hd1 : δ ≤ 1) :
    |2*(p*r-p+u) - (2*((p-u)*r)-u*r^2)| ≤ δ*(u*r^2) ∧
    2*(p-u-u*r)*(s-r) ≤ u*(s-r)^2 + δ^2*(u*r^2) ∧
    (1-δ)*(u*r^2) ≤ (p-u)*r := by
  have he : p = u * Real.exp r := by
    rw [hr,Real.exp_log (div_pos hp hu)]
    field_simp
  have h1 : |p-u-u*r| ≤ δ*(u*|r|) := by
    rw [show p-u-u*r = u*(Real.exp r-1-r) by rw [he]; ring,abs_mul,abs_of_pos hu]
    apply (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le (hd.trans hd1)) hu.le).trans
    rw [show r^2 = |r| * |r| by rw [← pow_two,sq_abs]]
    nlinarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ u*|r| by positivity)]
  refine ⟨?_,?_,?_⟩
  · rw [show 2*(p*r-p+u) - (2*((p-u)*r)-u*r^2) = u*(r^2-2*(Real.exp r-1-r)) by
          rw [he]; ring,abs_mul,abs_of_pos hu]
    exact (mul_le_mul_of_nonneg_left (exp3 hd hd1) hu.le).trans (by apply le_of_eq; ring)
  · have h := mul_le_mul_of_nonneg_right h1 (abs_nonneg (s-r))
    rw [← abs_mul] at h
    have h2 := mul_nonneg hu.le (sq_nonneg (|s-r|-δ*|r|))
    rw [sub_sq,sq_abs,mul_pow,sq_abs] at h2
    nlinarith only [(le_abs_self _).trans h,h2]
  · have h := mul_le_mul_of_nonneg_right h1 (abs_nonneg r)
    rw [← abs_mul, mul_assoc δ, mul_assoc u, ← pow_two,sq_abs] at h
    linarith only [(neg_le_abs _).trans h]

/-- r is the exact log ratio, s the linearized log ratio. The two normal
equations are tested only against r and s. -/
theorem quadratic_cost (I : Finset T) (p u r s : T → ℝ) (δ : ℝ)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1/2)
    (hp : ∀ t ∈ I, 0 < p t) (hu : ∀ t ∈ I, 0 < u t)
    (hr : ∀ t ∈ I, r t = Real.log (p t/u t)) (hsmall : ∀ t ∈ I, |r t| ≤ δ)
    (test : ∀ v ∈ ({r,s} : Set (T → ℝ)),
      ∑ t ∈ I, (p t-u t)*v t = ∑ t ∈ I, u t*s t*v t) :
    |(∑ t ∈ I, (p t * Real.log (p t/u t)-p t+u t)) - (∑ t ∈ I, u t*(s t)^2)/2|
      ≤ 3*δ*(∑ t ∈ I, u t*(s t)^2) := by
  have aux (t) (ht : t ∈ I) := scalar (s := s t) (hp t ht) (hu t ht)
    (hr t ht) (hsmall t ht) (by linarith)
  have h1 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => (aux t ht).1)
  have h3 := sum_le_sum fun t ht => (aux t ht).2.2
  have hr' := test r (by simp)
  have hs' := test s (by simp)
  have h4 : ∑ t ∈ I, u t*(r t)^2 ≤ 4*(∑ t ∈ I, u t*(s t)^2) := by
    have h5 : ∑ t ∈ I, u t*(s t)*(r t) ≤
        ∑ t ∈ I, (u t*(s t)^2 + (1/4)* (u t*(r t)^2)) :=
      sum_le_sum fun t ht => by nlinarith only [mul_nonneg (hu t ht).le (sq_nonneg (2*s t-r t))]
    rw [← mul_sum, hr'] at h3
    rw [sum_add_distrib, ← mul_sum] at h5
    have hn : 0 ≤ ∑ t ∈ I, u t*(r t)^2 :=
      sum_nonneg fun t ht => mul_nonneg (hu t ht).le (sq_nonneg _)
    nlinarith only [h3,h5,mul_le_mul_of_nonneg_right hd1 hn]
  have hv : (∑ t ∈ I, (p t * Real.log (p t/u t)-p t+u t)) =
      ∑ t ∈ I, (p t*r t-p t+u t) := sum_congr rfl fun t ht => by rw [hr t ht]
  rw [hv]
  have ha : ∀ t ∈ I, 2*((p t-u t)*s t) - 2*((p t-u t)*r t) -
        (u t*(s t)^2-u t*(r t)^2) ≤ δ^2*(u t*(r t)^2) := by
    intro t ht
    linarith only [(aux t ht).2.1]
  have hb := sum_le_sum ha
  simp only [sum_sub_distrib, ← mul_sum,hs',hr'] at hb
  have hdif : (∑ t ∈ I, u t*(r t)^2) + (∑ t ∈ I, u t*(s t)^2) -
        2*(∑ t ∈ I, u t*s t*r t) ≥ 0 := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_nonneg fun t ht => by nlinarith only [mul_nonneg (hu t ht).le (sq_nonneg (r t-s t))]
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib] at h1
  simp only [← mul_sum,hr'] at h1
  simp only [mul_assoc, ← pow_two] at hb h1 hdif
  have hq : 0 ≤ ∑ t ∈ I, u t*(r t)^2 :=
    sum_nonneg fun t ht => mul_nonneg (hu t ht).le (sq_nonneg _)
  have hsq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 hd) hq
  have hlin := mul_le_mul_of_nonneg_left h4 hd
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,hb,hdif,hsq,hlin,mul_nonneg hd hq]

#print axioms Response.quadratic_cost
-- Transfer to the fixed packing formula

def pull (A : E → T → ℝ) (x : E → ℝ) (t : T) := ∑ i, A i t * x i
def push (I : Finset T) (A : E → T → ℝ) (x : T → ℝ) (i : E) :=
  ∑ t ∈ I, A i t * x t

omit [DecidableEq E] in
private theorem adjoint (I : Finset T) (A : E → T → ℝ) (x : E → ℝ) (w : T → ℝ) :
    ∑ t ∈ I, w t * pull A x t = ∑ i, push I A w i * x i := by
  simp only [pull,push,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring

omit [DecidableEq E] in
theorem normal_cost (I : Finset T) (A : E → T → ℝ) (p u : T → ℝ) (y θ z : E → ℝ)
    (δ : ℝ) (hd : 0 ≤ δ) (hd1 : δ ≤ 1/2)
    (hp : ∀ t ∈ I, 0 < p t) (hu : ∀ t ∈ I, 0 < u t)
    (hr : ∀ t ∈ I, pull A θ t = Real.log (p t/u t))
    (hsmall : ∀ t ∈ I, |pull A θ t| ≤ δ)
    (hz : push I A (fun t => p t-u t) = z)
    (hy : push I A (fun t => u t*pull A y t) = z) :
    |(∑ t ∈ I, (p t * Real.log (p t/u t)-p t+u t)) - (∑ i, z i*y i)/2|
      ≤ 3*δ*(∑ i, z i*y i) := by
  have he (x : E → ℝ) :
      ∑ t ∈ I, (p t-u t)*pull A x t = ∑ t ∈ I, u t*pull A y t*pull A x t := by
    rw [adjoint I A x (fun t => p t-u t),adjoint I A x (fun t => u t*pull A y t),hz,hy]
  have hq : ∑ t ∈ I, u t*(pull A y t)^2 = ∑ i, z i*y i := by
    simp only [pow_two, ← mul_assoc]
    rw [adjoint I A y (fun t => u t*pull A y t),hy]
  rw [← hq]
  apply quadratic_cost I p u (pull A θ) (pull A y) δ hd hd1 hp hu hr hsmall
  intro v hv
  rcases hv with h | h
  · rw [h]
    exact he θ
  · rw [Set.mem_singleton_iff.mp h]
    exact he y

omit [DecidableEq E] in
theorem quadratic_bound (z y : E → ℝ) (κ : ℝ) (hk : 0 < κ)
    (hc : κ * (∑ i, (y i)^2) ≤ ∑ i, z i*y i) :
    (∑ i, z i*y i) ≤ (∑ i, (z i)^2)/κ := by
  rw [le_div_iff₀ hk]
  have hz : 0 ≤ ∑ i, (z i)^2 := by positivity
  have hm : 0 ≤ ∑ i, z i*y i := le_trans (by positivity) hc
  rcases eq_or_lt_of_le hm with h|h
  · rw [← h,zero_mul]; exact hz
  apply le_of_mul_le_mul_left _ h
  nlinarith only [mul_le_mul_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ z y) hk.le,
    mul_le_mul_of_nonneg_left hc hz]

#print axioms Response.normal_cost
-- Geometry

variable {V : Type*} [Fintype V] [DecidableEq V]

def neighborhood (P : E → Finset V) (i : E) : Finset E :=
  univ.filter fun j => ¬ Disjoint (P i) (P j)

omit [DecidableEq E] [Fintype E] [Fintype V] in
private theorem pair_count (P : E → Finset V) (inj : Function.Injective P)
    (two : ∀ i, (P i).card = 2) (I : Finset E) (A B : Finset V)
    (cover : ∀ i ∈ I, ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a ∈ P i ∧ b ∈ P i) :
    I.card ≤ A.card * B.card := by
  let F : V × V → Finset V := fun p => {p.1,p.2}
  have sub : I.image P ⊆ (A ×ˢ B).image F := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨a,ha,b,hb,hab,h1,h2⟩ := cover i hi
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, ?_⟩
    change ({a,b} : Finset V) = P i
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_insert.mp hx with hh|hh
      · exact hh.symm ▸ h1
      · exact (mem_singleton.mp hh).symm ▸ h2
    · simp [two,hab]
  rw [← card_image_of_injective I inj,← card_product]
  exact (card_le_card sub).trans card_image_le

omit [DecidableEq E] in
private theorem adjacent_bound (P : E → Finset V) (inj : Function.Injective P)
    (two : ∀ i, (P i).card = 2) (i : E) :
    (neighborhood P i).card ≤ 2 * Fintype.card V := by
  rw [← two i, ← card_univ]
  apply pair_count P inj two
  intro j hj
  obtain ⟨a,ha,haj⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
  obtain ⟨b,hb⟩ : ((P j).erase a).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem haj,two]; decide)
  exact ⟨a,ha,b,mem_univ _,(mem_erase.mp hb).1.symm,haj,(mem_erase.mp hb).2⟩

/-- Locality for a coercive matrix on the edges of an arbitrary simple
graph. The diagonal and all boundary bounds are consequences. -/
theorem graph_matrix (P : E → Finset V) (inj : Function.Injective P)
    (two : ∀ i, (P i).card = 2) (hn : 0 < (Fintype.card V : ℝ))
    (hk : 0 ≤ K) (sym : ∀ i j, M i j = M j i)
    (off : ∀ i j, i ≠ j → |M i j| ≤ K/(2*Fintype.card V))
    (zero : ∀ i j, Disjoint (P i) (P j) → M i j = 0)
    (coerc : ∀ x : E → ℝ, ∑ i, (x i)^2 ≤ ∑ i, x i * act M x i) :
    Local M (neighborhood P) (2*Fintype.card V) K := by
  have mem (i : E) : i ∈ neighborhood P i := by
    have hne : (P i).Nonempty := card_pos.mp (by rw [two]; decide)
    obtain ⟨a,ha⟩ := hne
    exact mem_filter.mpr ⟨mem_univ _,not_disjoint_iff.mpr ⟨a,ha,ha⟩⟩
  have dis (i j : E) (hj : j ∉ neighborhood P i) : Disjoint (P i) (P j) :=
    Classical.byContradiction fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨by positivity,hk,?_,mem,fun i => by exact_mod_cast adjacent_bound P inj two i,
    sym,?_,off,fun i j hj => zero i j (dis i j hj),?_,coerc⟩
  · have hc := pair_count P inj two univ univ univ (by
      intro i _
      obtain ⟨a,b,hab,h⟩ := card_eq_two.mp (two i)
      exact ⟨a,mem_univ _,b,mem_univ _,hab,by simp [h],by simp [h]⟩)
    rw [card_univ,card_univ] at hc
    have hh : (Fintype.card E : ℝ) ≤ (Fintype.card V : ℝ)*Fintype.card V := by exact_mod_cast hc
    nlinarith
  · intro i
    have ht := coerc (fun j => if j = i then 1 else 0)
    simpa [act,ite_pow] using ht
  · intro i j hj
    let I := neighborhood P i ∩ neighborhood P j
    have hc : I.card ≤ 4 := by
      have hh := pair_count P inj two I (P i) (P j) (by
        intro k h
        obtain ⟨a,ha,hak⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_inter.mp h).1).2
        obtain ⟨b,hb,hbk⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_inter.mp h).2).2
        exact ⟨a,ha,b,hb,fun he => disjoint_left.mp (dis i j hj) ha (he.symm ▸ hb),hak,hbk⟩)
      simpa [two] using hh
    have hr : (I.card : ℝ) ≤ 4 := by exact_mod_cast hc
    rw [← sum_subset (show I ⊆ neighborhood P i from inter_subset_left) (by
      intro k hk' hnk
      have hn' : k ∉ neighborhood P j := fun h => hnk (mem_inter.mpr ⟨hk',h⟩)
      rw [sym,zero j k (dis j k hn'),abs_zero] : ∀ k ∈ neighborhood P i, k ∉ I → |M k j| = 0)]
    apply (sum_le_sum (fun k (h : k ∈ I) => off k j (fun he => hj (he ▸ (mem_inter.mp h).1)))).trans
    rw [sum_const,nsmul_eq_mul,mul_div_assoc 4]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
-- Entropy transfer

/- G is the unweighted face Gram matrix and B the endpoint Gram matrix.
Off the diagonal G ≤ B. The row excess is 3q(uv)-D(u)-D(v). -/
omit [DecidableEq E] in
theorem row_gap (G B : E → E → ℝ) {κ : ℝ}
    (g : ∀ i j, G i j = G j i) (b : ∀ i j, B i j = B j i)
    (psd : ∀ x, 0 ≤ ∑ i, x i * act B x i)
    (off : ∀ i j, i ≠ j → G i j ≤ B i j)
    (gap : ∀ i, κ ≤ ∑ j, (G i j-B i j)) (x : E → ℝ) :
    κ * (∑ i, (x i)^2) ≤ ∑ i, x i * act G x i := by
  let D (i j : E) := G i j-B i j
  have hp (i j : E) : (x i)^2*D i j + (x j)^2*D j i ≤ 2*(x i*(D i j*x j)) := by
    by_cases he : i = j
    · subst j; exact le_of_eq (by ring)
    have h : D j i = D i j := by unfold D; rw [g j i,b j i]
    rw [h]
    have hd : D i j ≤ 0 := sub_nonpos.mpr (off i j he)
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg (x i-x j))]
  have hh := sum_le_sum (fun i (_ : i ∈ univ) =>
    sum_le_sum (fun j (_ : j ∈ univ) => hp i j))
  simp only [sum_add_distrib] at hh
  rw [show (∑ i, ∑ j, x j ^ 2 * D j i) = ∑ i, ∑ j, x i ^ 2 * D i j from sum_comm] at hh
  have hl : κ * (∑ i, (x i)^2) ≤ ∑ i, ∑ j, x i ^ 2 * D i j := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum,mul_comm κ]
    exact mul_le_mul_of_nonneg_left (gap i) (sq_nonneg _)
  have hr : (∑ i, ∑ j, 2*(x i*(D i j*x j))) =
      2*((∑ i, x i*act G x i)-(∑ i, x i*act B x i)) := by
    simp only [D,act,sub_mul,mul_sub,mul_sum,sum_sub_distrib]
  linarith only [hr,hl,hh,psd x]

#print axioms Response.row_gap
#print axioms Response.graph_matrix
-- Final transfer

omit [DecidableEq E] in
theorem entropy_second_order (I : Finset T) (A : E → T → ℝ)
    (p u : T → ℝ) (y θ z : E → ℝ) (S L b m lost δ κ : ℝ)
    (hp : ∀ t ∈ I, 0 < p t) (hu : ∀ t ∈ I, 0 < u t)
    (massP : ∑ t ∈ I, p t = b-m) (massU : ∑ t ∈ I, u t = b-lost)
    (stat : -(∑ t ∈ I, p t * Real.log (u t)) = S+L)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1/2) (hk : 0 < κ)
    (hr : ∀ t ∈ I, pull A θ t = Real.log (p t/u t))
    (hsmall : ∀ t ∈ I, |pull A θ t| ≤ δ)
    (hz : push I A (fun t => p t-u t) = z)
    (hy : push I A (fun t => u t*pull A y t) = z)
    (hc : κ * (∑ i, (y i)^2) ≤ ∑ i, z i*y i) :
    |((-(∑ t ∈ I, p t*Real.log (p t))-2*(b-m))-(S-2*b)-L)
      - (3*m-lost-(∑ i, z i*y i)/2)| ≤ 3*δ*((∑ i, (z i)^2)/κ) := by
  rw [FixedPacking.entropy_response I p u S L b m lost hp hu massP massU stat,
    sub_sub_sub_cancel_left,abs_sub_comm]
  exact (normal_cost I A p u y θ z δ hd hd1 hp hu hr hsmall hz hy).trans
    (mul_le_mul_of_nonneg_left (quadratic_bound z y κ hk hc) (by positivity))

end
end Response
#print axioms Response.entropy_second_order

namespace Response
open Finset
noncomputable section
variable {E T V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

theorem sup_response {M : E → E → ℝ} {S : E → Finset E} {N K Z : ℝ}
    (h : Local M S N K) (x : E → ℝ) (hZ : 0 ≤ Z)
    (hz : ∀ i, |act M x i| ≤ Z) (i : E) : |x i| ≤ total K * Z := by
  obtain ⟨y,hy⟩ := columns_exist h i
  have hpair : (∑ j, y j * act M x j) = ∑ j, x j * act M y j := by
    unfold act
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [h.sym k j]
    ring
  have he : (∑ j, x j * act M y j) = x i := by unfold Column at hy; simp [hy]
  rw [← he, ← hpair]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (column_mass h hy) hZ)
  rw [sum_mul]
  exact sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)

def gram (I : Finset T) (A : E → T → ℝ) (w : T → ℝ) (i j : E) :=
  ∑ t ∈ I, w t * (A i t * A j t)

omit [DecidableEq E] in
theorem gram_act (I : Finset T) (A : E → T → ℝ) (w : T → ℝ) (x : E → ℝ) :
    act (gram I A w) x = push I A (fun t => w t * pull A x t) := by
  funext i
  simp only [act,gram,push,pull,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq E] in
theorem gram_form (I : Finset T) (A : E → T → ℝ) (w : T → ℝ) (x : E → ℝ) :
    (∑ i, x i * act (gram I A w) x i) = ∑ t ∈ I, w t*(pull A x t)^2 := by
  rw [gram_act]
  simp only [pow_two,← mul_assoc]
  rw [adjoint I A x (fun t => w t*pull A x t)]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq E] in
theorem gram_lower (I : Finset T) (A : E → T → ℝ) (w : T → ℝ)
    {a : ℝ} (hw : ∀ t ∈ I, a ≤ w t)
    (gap : ∀ x : E → ℝ, ∑ i, (x i)^2 ≤ a * (∑ t ∈ I, (pull A x t)^2))
    (x : E → ℝ) : ∑ i, (x i)^2 ≤ ∑ i, x i * act (gram I A w) x i := by
  rw [gram_form]
  apply (gap x).trans
  rw [mul_sum]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hw t ht) (sq_nonneg _)

private theorem logmean {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    ∃ w, min p u ≤ w ∧ w ≤ max p u ∧ w*Real.log (p/u) = p-u := by
  have aux (x y : ℝ) (hy : 0 < y) (h : y < x) :
      ∃ w, y ≤ w ∧ w ≤ x ∧ w*Real.log (x/y) = x-y := by
    have hx := hy.trans h
    have hr := Real.log_pos ((one_lt_div hy).mpr h)
    refine ⟨(x-y)/Real.log (x/y), (le_div_iff₀ hr).mpr ?_, (div_le_iff₀ hr).mpr ?_,
      div_mul_cancel₀ _ hr.ne'⟩
    · have hi := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hx hy)) hy.le
      rwa [sub_mul,div_mul_cancel₀ _ hy.ne',one_mul,mul_comm] at hi
    · have hi := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
      rw [sub_mul,div_mul_cancel₀ _ hx.ne',one_mul,Real.log_div hy.ne' hx.ne'] at hi
      rw [Real.log_div hx.ne' hy.ne']
      linarith
  rcases lt_trichotomy p u with h|h|h
  · obtain ⟨w,ha,hb,he⟩ := aux u p hp h
    refine ⟨w,by simpa [min_eq_left h.le],by simpa [max_eq_right h.le],?_⟩
    rw [Real.log_div hu.ne' hp.ne'] at he
    rw [Real.log_div hp.ne' hu.ne']
    linarith
  · subst p
    exact ⟨u,by simp,by simp,by simp [hu.ne']⟩
  · obtain ⟨w,ha,hb,he⟩ := aux p u hu h
    exact ⟨w,by simpa [min_eq_right h.le],by simpa [max_eq_left h.le],he⟩

#print axioms Response.sup_response
-- Weighted graph matrices

theorem local_gram (P : E → Finset V) (inj : Function.Injective P)
    (two : ∀ i, (P i).card = 2) (hn : 0 < (Fintype.card V : ℝ))
    (I : Finset T) (A : E → T → ℝ)
    (nn : ∀ i t, 0 ≤ A i t)
    (linear : ∀ i j, i ≠ j → ∑ t ∈ I, A i t * A j t ≤ 1)
    (dis : ∀ i j, Disjoint (P i) (P j) → ∀ t ∈ I, A i t * A j t = 0)
    {a K : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ K)
    (gap : ∀ x : E → ℝ, ∑ i, (x i)^2 ≤ a * (∑ t ∈ I, (pull A x t)^2))
    (w : T → ℝ) (hw : ∀ t ∈ I, a ≤ w t ∧ w t ≤ K/(2*Fintype.card V)) :
    Local (gram I A w) (neighborhood P) (2*Fintype.card V) K := by
  apply graph_matrix P inj two hn hk
  · intro i j
    exact sum_congr rfl fun t _ => by rw [mul_comm (A i t)]
  · intro i j hij
    unfold gram
    rw [abs_of_nonneg (sum_nonneg fun t ht => mul_nonneg (ha.trans (hw t ht).1)
      (mul_nonneg (nn i t) (nn j t)))]
    calc
      _ ≤ ∑ t ∈ I, (K/(2*Fintype.card V)) * (A i t * A j t) :=
        sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hw t ht).2
          (mul_nonneg (nn i t) (nn j t))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) (linear i j hij)
  · intro i j hij
    exact sum_eq_zero fun t ht => by rw [dis i j hij t ht,mul_zero]
  · exact gram_lower I A w (fun t ht => (hw t ht).1) gap

omit [DecidableEq E] in
private theorem unscale (I : Finset T) (A : E → T → ℝ) (w : T → ℝ)
    (y : E → ℝ) (κ : ℝ) (i : E) :
    act (gram I A (fun t => w t/κ)) y i =
      push I A (fun t => w t*pull A y t) i / κ := by
  rw [gram_act]
  unfold push
  rw [sum_div]
  exact sum_congr rfl fun t _ => by ring

#print axioms Response.local_gram
-- Application to a pair of maximum entropy solutions

/-- A finite error bound with the logarithmic smallness and the linearized
solution both derived from the input loads. Here a is a lower face weight,
κ the lower bound on the Gram matrix, and Z a uniform bound on lost load. -/
theorem incidence_response (P : E → Finset V) (inj : Function.Injective P)
    (two : ∀ i, (P i).card = 2) (hn : 0 < (Fintype.card V : ℝ))
    (I : Finset T) (A : E → T → ℝ)
    (nn : ∀ i t, 0 ≤ A i t) (three : ∀ t ∈ I, ∑ i, A i t = 3)
    (linear : ∀ i j, i ≠ j → ∑ t ∈ I, A i t * A j t ≤ 1)
    (dis : ∀ i j, Disjoint (P i) (P j) → ∀ t ∈ I, A i t * A j t = 0)
    (a K κ Z : ℝ) (ha : 0 < a) (hk : 0 ≤ K) (hc : 0 < κ) (hZ : 0 ≤ Z)
    (gap : ∀ x : E → ℝ, κ * (∑ i, (x i)^2) ≤ a * (∑ t ∈ I, (pull A x t)^2))
    (p u : T → ℝ) (θ z : E → ℝ) (S L b m lost : ℝ)
    (bounds : ∀ t ∈ I, a ≤ min (p t) (u t) ∧ max (p t) (u t)/κ ≤ K/(2*Fintype.card V))
    (massP : ∑ t ∈ I, p t = b-m) (massU : ∑ t ∈ I, u t = b-lost)
    (stat : -(∑ t ∈ I, p t * Real.log (u t)) = S+L)
    (hr : ∀ t ∈ I, pull A θ t = Real.log (p t/u t))
    (hz : push I A (fun t => p t-u t) = z) (hz' : ∀ i, |z i| ≤ Z)
    (small : 3*(total K*(Z/κ)) ≤ 1/2) :
    ∃ y : E → ℝ, push I A (fun t => u t*pull A y t) = z ∧
      (∀ i, |θ i| ≤ total K*(Z/κ)) ∧
      |((-(∑ t ∈ I, p t*Real.log (p t))-2*(b-m))-(S-2*b)-L)
        - (3*m-lost-(∑ i, z i*y i)/2)| ≤ 9*(total K*(Z/κ))*((∑ i, (z i)^2)/κ) := by
  classical
  have hp (t) (ht : t ∈ I) := ha.trans_le (le_min_iff.mp (bounds t ht).1).1
  have hu (t) (ht : t ∈ I) := ha.trans_le (le_min_iff.mp (bounds t ht).1).2
  have hg (x : E → ℝ) : (∑ i, (x i)^2) ≤ a/κ * (∑ t ∈ I, (pull A x t)^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
    exact gap x
  have hm : ∀ t, ∃ w : ℝ, t ∈ I → min (p t) (u t) ≤ w ∧
      w ≤ max (p t) (u t) ∧ w * pull A θ t = p t-u t := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨w,h₁,h₂,h₃⟩ := logmean (hp t ht) (hu t ht)
      exact ⟨w,fun _ => ⟨h₁,h₂,by rw [hr t ht]; exact h₃⟩⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose w hw using hm
  have hM := local_gram P inj two hn I A nn linear dis (div_pos ha hc).le hk hg
    (fun t => w t/κ) (fun t ht =>
      ⟨div_le_div_of_nonneg_right ((bounds t ht).1.trans (hw t ht).1) hc.le,
       (div_le_div_of_nonneg_right (hw t ht).2.1 hc.le).trans (bounds t ht).2⟩)
  have hθ : ∀ i, |θ i| ≤ total K*(Z/κ) := by
    apply sup_response hM θ (by positivity)
    intro i
    rw [unscale I A w θ κ]
    have he : push I A (fun t => w t*pull A θ t) i = z i := by
      rw [← hz]
      exact sum_congr rfl fun t ht => congrArg (fun q => A i t*q) (hw t ht).2.2
    rw [he,abs_div,abs_of_pos hc]
    exact div_le_div_of_nonneg_right (hz' i) hc.le
  have ht : 0 ≤ total K := by unfold total leak; positivity
  have hlog (t) (h : t ∈ I) : |pull A θ t| ≤ 3*(total K*(Z/κ)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← three t h,sum_mul]
    exact sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (nn i t)]
      exact mul_le_mul_of_nonneg_left (hθ i) (nn i t)
  have hlo := gram_lower I A (fun t => u t/κ) (fun t ht =>
    div_le_div_of_nonneg_right (le_min_iff.mp (bounds t ht).1).2 hc.le) hg
  obtain ⟨y,hy⟩ := solve hlo (fun i => z i/κ)
  have he : push I A (fun t => u t*pull A y t) = z := by
    funext i
    have hh := congrFun hy i
    rw [unscale I A u y κ] at hh
    exact (div_left_inj' hc.ne').mp hh
  refine ⟨y,he,hθ,?_⟩
  have hco : κ * (∑ i, (y i)^2) ≤ ∑ i, z i*y i := by
    rw [← he, ← adjoint I A y (fun t => u t*pull A y t)]
    apply (gap y).trans
    rw [mul_sum]
    exact sum_le_sum fun t ht => by
      rw [mul_assoc,← pow_two]
      exact mul_le_mul_of_nonneg_right (le_min_iff.mp (bounds t ht).1).2 (sq_nonneg _)
  apply (entropy_second_order I A p u y θ z S L b m lost _ κ hp hu massP massU stat
    (by positivity) small hc hr hlog hz he hco).trans
  exact le_of_eq (by ring)
end
end Response
#print axioms Response.incidence_response
