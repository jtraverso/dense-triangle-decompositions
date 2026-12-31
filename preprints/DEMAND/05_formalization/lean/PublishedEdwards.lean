module

public import PublishedDLP

@[expose] public section

/-! Edwards' book bound, using the double count in Bollobás–Nikiforov.
The counts here use ordered edges and ordered triangles. -/

noncomputable section
namespace DLP.Published.Edwards
open Finset Classical

variable {V : Type*} [Fintype V]

def bit (G : SimpleGraph V) (u v : V) : ℝ := if G.Adj u v then 1 else 0

omit [Fintype V] in
theorem bit_symm (G : SimpleGraph V) (u v : V) : bit G u v = bit G v u := by
  simp [bit, G.adj_comm u v]

def degree (G : SimpleGraph V) (u : V) : ℝ := ∑ v, bit G u v

def arcs (G : SimpleGraph V) : ℝ := ∑ u, degree G u

def common (G : SimpleGraph V) (u v : V) : ℝ := ∑ w, bit G u w * bit G v w

private def agree (G : SimpleGraph V) (u v : V) : ℝ :=
  ∑ x, (bit G u x * bit G v x + (1 - bit G u x) * (1 - bit G v x))

private theorem agree_nonneg (G : SimpleGraph V) (u v : V) : 0 ≤ agree G u v := by
  apply sum_nonneg
  intro x _
  unfold bit
  split_ifs <;> norm_num

private theorem agree_identity (G : SimpleGraph V) (u v : V) :
    agree G u v = 2 * common G u v + Fintype.card V - degree G u - degree G v := by
  unfold agree common degree
  simp_rw [show ∀ a b : ℝ, a*b+(1-a)*(1-b) = 2*(a*b)+1-a-b by intros; ring,
    sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp

private theorem agreement_on_triple (G : SimpleGraph V) (u v w : V) :
    (Fintype.card V : ℝ) ≤ agree G u v + agree G u w + agree G v w := by
  unfold agree
  rw [← sum_add_distrib, ← sum_add_distrib]
  have hn : (Fintype.card V : ℝ) = ∑ _ : V, (1 : ℝ) := by simp
  rw [hn]
  apply sum_le_sum
  intro x _
  unfold bit
  split_ifs <;> norm_num

private theorem common_nonneg (G : SimpleGraph V) (u v : V) : 0 ≤ common G u v := by
  apply sum_nonneg
  intro w _
  unfold bit
  split_ifs <;> norm_num

theorem book_bound (G : SimpleGraph V) [Nonempty V] (β : ℝ)
    (hβ : 0 ≤ β) (hdense : arcs G > (Fintype.card V : ℝ)^2 / 2)
    (hbook : ∀ u v, G.Adj u v → common G u v ≤ β) :
    arcs G / (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / 3 ≤ β := by
  let n : ℝ := Fintype.card V
  let m := arcs G
  let D := ∑ u, degree G u ^ 2
  let T := ∑ u, ∑ v, bit G u v * common G u v
  let A := ∑ u, ∑ v, bit G u v * agree G u v
  let tri := fun u v w => bit G u v * bit G u w * bit G v w
  have htri (u v w : V) : 0 ≤ tri u v w := by
    dsimp [tri, bit]
    split_ifs <;> norm_num
  have hswap (u v w : V) : tri u v w = tri u w v := by
    dsimp [tri]
    rw [bit_symm G v w]
    ring
  have hrot (u v w : V) : tri u v w = tri v w u := by
    dsimp [tri]
    rw [bit_symm G v u, bit_symm G w u]
    ring
  have hcollapse (u v : V) : (∑ w, tri u v w) = bit G u v * common G u v := by
    unfold common
    rw [mul_sum]
    exact sum_congr rfl fun w _ => mul_assoc .. 
  have hT : (∑ u, ∑ v, ∑ w, tri u v w) = T := by simp_rw [hcollapse]; rfl
  let B := ∑ u, ∑ v, ∑ w, tri u v w * agree G u v
  have hB : B = ∑ u, ∑ v, bit G u v * common G u v * agree G u v := by
    dsimp [B]
    simp_rw [← sum_mul, hcollapse]
  have hvw : (∑ u, ∑ v, ∑ w, tri u v w * agree G v w) = B := by
    conv_lhs => arg 2; ext u; rw [sum_comm]
    rw [sum_comm]
    conv_lhs => arg 2; ext w; rw [sum_comm]
    rw [sum_comm]
    dsimp [B]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
      rw [hrot]
  have huw : (∑ u, ∑ v, ∑ w, tri u v w * agree G u w) = B := by
    conv_lhs => arg 2; ext u; rw [sum_comm]
    dsimp [B]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
      rw [hswap]
  have hnT : n * T ≤ 3 * B := by
    have h := sum_le_sum (s := (univ : Finset V)) fun u _ =>
      sum_le_sum (s := (univ : Finset V)) fun v _ =>
      sum_le_sum (s := (univ : Finset V)) fun w _ =>
        mul_le_mul_of_nonneg_left (agreement_on_triple G u v w) (htri u v w)
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hT, huw, hvw] at h
    simp_rw [hcollapse, ← hB] at h
    change T * n ≤ B + B + B at h
    linarith
  have hBA : B ≤ β * A := by
    rw [hB]
    dsimp [A]
    simp_rw [mul_sum]
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    by_cases huv : G.Adj u v
    · simpa [bit, huv] using mul_le_mul_of_nonneg_right (hbook u v huv) (agree_nonneg G u v)
    · simp [bit, huv]
  have hrow (u : V) : (∑ v, bit G u v * degree G u) = degree G u ^ 2 := by
    rw [← sum_mul]
    change degree G u * degree G u = _
    exact (pow_two _).symm
  have hcol : (∑ u, ∑ v, bit G u v * degree G v) = D := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ =>
      (sum_congr rfl fun u _ => congrArg (fun x => x * degree G v) (bit_symm G u v)).trans (hrow v)
  have hTw : (∑ u, ∑ v, bit G u v * (2 * common G u v)) = 2*T := by
    simp_rw [show ∀ a b : ℝ, a * (2*b) = 2*(a*b) by intros; ring, ← mul_sum]
    rfl
  have hNm : (∑ u, ∑ v, bit G u v * (Fintype.card V : ℝ)) = m*n := by
    simp_rw [← sum_mul]
    rfl
  have hA : A = 2*T+n*m-2*D := by
    unfold A
    simp_rw [agree_identity, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    rw [hTw, hNm, hcol]
    simp_rw [hrow]
    change 2*T+m*n-D-D = _
    ring
  have hTm : T ≤ β*m := by
    unfold T m arcs degree
    simp_rw [mul_sum]
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    by_cases huv : G.Adj u v
    · simpa [bit, huv] using hbook u v huv
    · simp [bit, huv]
  have hT0 : 0 ≤ T := by
    apply sum_nonneg
    intro u _
    apply sum_nonneg
    intro v _
    have hb : 0 ≤ bit G u v := by unfold bit; split_ifs <;> norm_num
    exact mul_nonneg hb (common_nonneg G u v)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hm : n^2/2 < m := hdense
  have hm0 : 0 < m := (by positivity : 0 ≤ n^2/2).trans_lt hm
  have hC : m^2 ≤ n*D := by
    simpa [m, n, D, arcs] using
      (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := degree G))
  have hD : n*m < 2*D := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hn.le, mul_pos (sub_pos.mpr hm) hm0]
  have hmain : n*T ≤ 3*β*(2*T+n*m-2*D) := by
    rw [← hA]
    linarith
  have hb : 0 < β := by
    by_contra! h
    have he : β = 0 := le_antisymm h hβ
    have hzero : T ≤ 0 := by simpa [he] using hTm
    have hA0 : 0 ≤ A := by
      apply sum_nonneg
      intro u _
      apply sum_nonneg
      intro v _
      have hbit : 0 ≤ bit G u v := by unfold bit; split_ifs <;> norm_num
      exact mul_nonneg hbit (agree_nonneg G u v)
    linarith
  have hcoef : 0 < 6*β-n := by
    by_contra! hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc hT0, mul_pos hb (sub_pos.mpr hD)]
  have hproduct : (6*β-n)*T ≤ (6*β-n)*(β*m) :=
    mul_le_mul_of_nonneg_left hTm hcoef.le
  have hcancel : 3*(2*D-n*m) ≤ (6*β-n)*m := by
    apply le_of_not_gt
    intro h
    nlinarith [mul_pos hb (sub_pos.mpr h)]
  have hbound : m ≤ n*β+n^2/3 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left hcancel hn.le
    nlinarith [mul_pos (sub_pos.mpr h) hm0]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ hn).mpr
  linarith

#print axioms DLP.Published.Edwards.book_bound


variable [DecidableEq V] [Nonempty V]

/-- DLP §4.1. A negative covered certificate taking only the two stated
values can occur only on or above the stated line. -/
theorem two_weight_boundary (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (h₁ : d₁ ≤ 1/4) (h₂ : 0 ≤ d₂)
    (hweights : ∀ u v, C.graph.Adj u v → φ s(u,v) = 2 ∨ φ s(u,v) = -1)
    (hcovered : C.Covered φ) (hnegative : C.edgeSum φ < 0) :
    1 < 2*d₁+3*d₂ := by
  let R : SimpleGraph V :=
    { Adj := fun u v => C.graph.Adj u v ∧ φ s(u,v) = -1
      symm := ⟨fun u v h => ⟨h.1.symm, by exact (congrArg φ (Sym2.eq_swap (a := v) (b := u))).trans h.2⟩⟩
      loopless := ⟨fun u h => C.graph.irrefl h.1⟩ }
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have edgeTerm (u v : V) :
      (if C.graph.Adj u v then φ s(u,v) else 0) =
        2 * bit C.graph u v - 3 * bit R u v := by
    by_cases hadj : C.graph.Adj u v
    · rcases hweights u v hadj with h | h <;> norm_num [R, bit, hadj, h]
    · simp [R, bit, hadj]
  have hsum : C.edgeSum φ = 2*arcs C.graph-3*arcs R := by
    simp only [Complex.edgeSum, edgeTerm, sum_sub_distrib, ← mul_sum, arcs, degree]
  have hmin (u : V) : (1-d₁)*n ≤ degree C.graph u := by
    simpa [n, degree, bit, Complex.order, Complex.degree, Complex.nbrs, sum_ite] using hd.degree u
  have hminSum : n*((1-d₁)*n) ≤ arcs C.graph := by
    simpa [n, arcs] using sum_le_sum (s := (univ : Finset V)) (fun u _ => hmin u)
  have hred : 2*(1-d₁)*n^2 < 3*arcs R := by
    rw [hsum] at hnegative
    nlinarith
  have hR : arcs R > n^2/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg n)]
  have hm (u v : V) (huv : R.Adj u v) : common R u v ≤ d₂*n := by
    have hsub : (univ.filter fun w => R.Adj u w ∧ R.Adj v w) ⊆ C.missing u v := by
      intro w hw
      obtain ⟨huw, hvw⟩ := (mem_filter.mp hw).2
      refine mem_sdiff.mpr ⟨C.mem_common.mpr ⟨huw.1, hvw.1⟩, ?_⟩
      intro h
      have hc := hcovered u v w (C.mem_link.mp h)
      rw [huv.2, huw.2, hvw.2] at hc
      norm_num at hc
    have hcard : common R u v = ((univ.filter fun w => R.Adj u w ∧ R.Adj v w).card : ℝ) := by
      unfold common
      rw [card_filter]
      push_cast
      apply sum_congr rfl
      intro w _
      by_cases hu : R.Adj u w <;> by_cases hv : R.Adj v w <;> simp [bit, hu, hv]
    rw [hcard]
    exact (by exact_mod_cast card_le_card hsub : _ ≤ (↑(C.missing u v).card : ℝ)).trans
      (hd.missing u v huv.1)
  have hb := book_bound R (d₂*n) (mul_nonneg h₂ hn.le) hR hm
  change arcs R/n-n/3 ≤ d₂*n at hb
  have hupper : arcs R ≤ (d₂*n+n/3)*n := (div_le_iff₀ hn).mp (by linarith)
  by_contra! hcontra
  have hh := mul_nonneg (sub_nonneg.mpr hcontra) (sq_nonneg n)
  nlinarith

#print axioms DLP.Published.Edwards.two_weight_boundary

