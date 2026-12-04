module

public import S10GraphRows
public import S10Frobenius

/-!
# Actual signed graph correlations and a present twin edge

The signed matrix is zero precisely on missing pairs. Correlation estimates
are obtained from actual common-neighbour and forbidden-completion counts.
-/

@[expose] public section

namespace DLP.S10TwinExistence

open scoped BigOperators Matrix
open DLP.S10MixedCore DLP.S10Frobenius DLP.S10GraphRows

theorem paritySign_xor (a b : Bool) :
    paritySign (Bool.xor a b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> norm_num [paritySign]

theorem paritySign_square (a : Bool) : (paritySign a)^2 = 1 := by
  cases a <;> norm_num [paritySign]

theorem paritySign_triangle_product (a b c pu pv px : Bool) :
    paritySign b * paritySign px * paritySign c =
      paritySign (Bool.xor a (Bool.xor pu pv)) *
        paritySign (DLP.S10FractionalCover.triangleBit a b c pu pv px) := by
  cases a <;> cases b <;> cases c <;> cases pu <;> cases pv <;> cases px <;>
    norm_num [paritySign, DLP.S10FractionalCover.triangleBit,
      DLP.S10FractionalCover.signTriangle]

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (f : V → V → Bool) (p : V → Bool)

def signedMatrix : Matrix V V ℝ := fun u v =>
  if G.Adj u v then paritySign (f u v) else 0

theorem signedMatrix_symmetric (h : MixedData G f p) :
    (signedMatrix G f).IsSymm := by
  unfold Matrix.IsSymm
  ext u v
  simp only [Matrix.transpose_apply, signedMatrix, G.adj_comm v u, h.symmetric v u]

theorem signedMatrix_square_entry (h : MixedData G f p) (u v : V) :
    (signedMatrix G f * signedMatrix G f) u v =
      ∑ x ∈ commonNeighbors G u v, paritySign (rowProduct f u v x) := by
  rw [Matrix.mul_apply]
  unfold commonNeighbors
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;>
    simp [signedMatrix, hu, hv, G.adj_comm x v, h.symmetric x v,
      rowProduct, paritySign_xor]

theorem signedMatrix_square_parts (h : MixedData G f p) (u v : V) :
    (signedMatrix G f * signedMatrix G f) u v =
      ((rowPart G f u v false).card : ℝ) - (rowPart G f u v true).card := by
  have hs (b : Bool) : paritySign b =
      (if b = false then (1 : ℝ) else 0) - (if b = true then 1 else 0) := by
    cases b <;> norm_num [paritySign]
  rw [signedMatrix_square_entry G f p h u v]
  simp_rw [hs, Finset.sum_sub_distrib, Finset.sum_boole]
  rfl

theorem signedMatrix_parity_entry [DecidableEq V]
    (h : MixedData G f p) (u v : V) :
    (signedMatrix G f * Matrix.diagonal (paritySign ∘ p) * signedMatrix G f) u v =
      paritySign (Bool.xor (f u v) (Bool.xor (p u) (p v))) *
        ∑ x ∈ commonNeighbors G u v, paritySign (badBit f p u v x) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Function.comp_apply]
  unfold commonNeighbors
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x
  · simp only [signedMatrix, hu, hv, G.adj_comm x v, h.symmetric x v,
      ite_true, and_self, badBit]
    exact paritySign_triangle_product (f u v) (f u x) (f v x) (p u) (p v) (p x)
  all_goals simp [signedMatrix, hu, hv, G.adj_comm x v]

theorem bad_sign_sum (u v : V) :
    (∑ x ∈ commonNeighbors G u v, paritySign (badBit f p u v x)) =
      ((commonNeighbors G u v).card : ℝ) - 2 * (badNeighbors G f p u v).card := by
  have hs (b : Bool) : paritySign b =
      1 - 2 * (if b = true then (1 : ℝ) else 0) := by
    cases b <;> norm_num [paritySign]
  have hfilter : (commonNeighbors G u v).filter (fun x => badBit f p u v x = true) =
      badNeighbors G f p u v := by
    ext x
    simp [and_assoc]
  simp_rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  rw [hfilter]
  simp

/-- The parity correlation is exactly a signed common-minus-twice-bad count. -/
theorem signedMatrix_parity_count [DecidableEq V]
    (h : MixedData G f p) (u v : V) :
    (signedMatrix G f * Matrix.diagonal (paritySign ∘ p) * signedMatrix G f) u v =
      paritySign (Bool.xor (f u v) (Bool.xor (p u) (p v))) *
        (((commonNeighbors G u v).card : ℝ) - 2 * (badNeighbors G f p u v).card) := by
  rw [signedMatrix_parity_entry G f p h u v, bad_sign_sum G f p u v]

/-- Every actual edge has a large parity correlation in the mixed region. -/
theorem parity_correlation_lower [DecidableEq V]
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (u v : V) (huv : G.Adj u v) :
    ((Fintype.card V : ℝ) - 2 * ((h.D : ℝ) + h.M))^2 ≤
      ((signedMatrix G f * Matrix.diagonal (paritySign ∘ p) * signedMatrix G f) u v)^2 := by
  have hcommon : (Fintype.card V : ℝ) ≤ (commonNeighbors G u v).card + 2 * (h.D : ℝ) := by
    exact_mod_cast commonNeighbors_card_lower G h u v
  have hbad : ((badNeighbors G f p u v).card : ℝ) ≤ h.M := by
    exact_mod_cast h.bad u v huv
  have hsmall : 2 * ((h.D : ℝ) + h.M) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 2 * (h.D + h.M) < Fintype.card V by omega)
  have hgap : 0 ≤
      (((commonNeighbors G u v).card : ℝ) - 2 * (badNeighbors G f p u v).card) -
        ((Fintype.card V : ℝ) - 2 * ((h.D : ℝ) + h.M)) := by linarith
  have hsum : 0 ≤
      (((commonNeighbors G u v).card : ℝ) - 2 * (badNeighbors G f p u v).card) +
        ((Fintype.card V : ℝ) - 2 * ((h.D : ℝ) + h.M)) := by linarith
  have hsquare := mul_nonneg hgap hsum
  rw [signedMatrix_parity_count G f p h u v, mul_pow, paritySign_square, one_mul]
  nlinarith

theorem square_correlation_bounds (h : MixedData G f p) (u v : V) :
    -(Fintype.card V : ℝ) ≤ (signedMatrix G f * signedMatrix G f) u v ∧
      (signedMatrix G f * signedMatrix G f) u v ≤ Fintype.card V := by
  have hf : (rowPart G f u v false).card ≤ Fintype.card V := by
    simpa using Finset.card_le_card (Finset.subset_univ (rowPart G f u v false))
  have ht : (rowPart G f u v true).card ≤ Fintype.card V := by
    simpa using Finset.card_le_card (Finset.subset_univ (rowPart G f u v true))
  have hf' : ((rowPart G f u v false).card : ℝ) ≤ Fintype.card V := by exact_mod_cast hf
  have ht' : ((rowPart G f u v true).card : ℝ) ≤ Fintype.card V := by exact_mod_cast ht
  have hf0 : (0 : ℝ) ≤ (rowPart G f u v false).card := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ (rowPart G f u v true).card := Nat.cast_nonneg _
  rw [signedMatrix_square_parts G f p h u v]
  constructor <;> linarith

theorem square_correlation_square_le (h : MixedData G f p) (u v : V) :
    ((signedMatrix G f * signedMatrix G f) u v)^2 ≤ (Fintype.card V : ℝ)^2 := by
  obtain ⟨hl, hu⟩ := square_correlation_bounds G f p h u v
  have hp := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ (Fintype.card V : ℝ) + (signedMatrix G f * signedMatrix G f) u v by linarith)
  nlinarith

/-- On non-twin pairs, the two actual row-part bounds give the smaller cap. -/
theorem nonTwin_correlation_bounds (h : MixedData G f p)
    (u v : V) (hnt : ¬Twin G f p u v) :
    -(4 * ((h.D : ℝ) + h.M) - Fintype.card V) ≤
        (signedMatrix G f * signedMatrix G f) u v ∧
      (signedMatrix G f * signedMatrix G f) u v ≤
        4 * ((h.D : ℝ) + h.M) - Fintype.card V := by
  have hf : ((rowPart G f u v false).card : ℝ) ≤ 2 * h.M + (h.D : ℝ) := by
    exact_mod_cast nonTwin_rowPart_card_le G f p h u v hnt false
  have ht : ((rowPart G f u v true).card : ℝ) ≤ 2 * h.M + (h.D : ℝ) := by
    exact_mod_cast nonTwin_rowPart_card_le G f p h u v hnt true
  have hs : ((rowPart G f u v false).card : ℝ) + (rowPart G f u v true).card =
      (commonNeighbors G u v).card := by exact_mod_cast rowPart_card_sum G f u v
  have hc : (Fintype.card V : ℝ) ≤ (commonNeighbors G u v).card + 2 * (h.D : ℝ) := by
    exact_mod_cast commonNeighbors_card_lower G h u v
  rw [signedMatrix_square_parts G f p h u v]
  constructor <;> linarith

theorem nonTwin_correlation_square_le (h : MixedData G f p)
    (u v : V) (hnt : ¬Twin G f p u v) :
    ((signedMatrix G f * signedMatrix G f) u v)^2 ≤
      (4 * ((h.D : ℝ) + h.M) - Fintype.card V)^2 := by
  obtain ⟨hl, hu⟩ := nonTwin_correlation_bounds G f p h u v hnt
  have hp := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ (4 * ((h.D : ℝ) + h.M) - Fintype.card V) +
      (signedMatrix G f * signedMatrix G f) u v by linarith)
  nlinarith

/-- Summing the actual-edge parity estimate gives the Frobenius lower bound. -/
theorem parity_frobenius_lower [DecidableEq V]
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - h.D) *
        ((Fintype.card V : ℝ) - 2 * ((h.D : ℝ) + h.M))^2 ≤
      frobeniusSq (signedMatrix G f * Matrix.diagonal (paritySign ∘ p) * signedMatrix G f) := by
  let L : ℝ := (Fintype.card V : ℝ) - 2 * ((h.D : ℝ) + h.M)
  let T := signedMatrix G f * Matrix.diagonal (paritySign ∘ p) * signedMatrix G f
  have hrow (u : V) : ((Fintype.card V : ℝ) - h.D) * L^2 ≤ ∑ v, (T u v)^2 := by
    have hcount := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun v => G.Adj u v)
    have hmiss := h.missing u
    have hdegree : Fintype.card V ≤
        (Finset.univ.filter fun v => G.Adj u v).card + h.D := by
      simp only [Finset.card_univ] at hcount
      change (Finset.univ.filter fun v => ¬G.Adj u v).card ≤ h.D at hmiss
      omega
    have hdegree' : (Fintype.card V : ℝ) - h.D ≤
        (Finset.univ.filter fun v => G.Adj u v).card := by
      have hr : (Fintype.card V : ℝ) ≤
          (Finset.univ.filter fun v => G.Adj u v).card + (h.D : ℝ) := by exact_mod_cast hdegree
      linarith
    calc
      ((Fintype.card V : ℝ) - h.D) * L^2 ≤
          ((Finset.univ.filter fun v => G.Adj u v).card : ℝ) * L^2 :=
        mul_le_mul_of_nonneg_right hdegree' (sq_nonneg L)
      _ = ∑ v : V, if G.Adj u v then L^2 else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ ∑ v, (T u v)^2 := by
        apply Finset.sum_le_sum
        intro v _
        by_cases huv : G.Adj u v
        · simp only [huv, ite_true]
          exact parity_correlation_lower G f p h hregion u v huv
        · simp only [huv, ite_false]
          exact sq_nonneg (T u v)
  have hh := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset V)) => hrow u)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, L, T, frobeniusSq,
    mul_assoc] using hh

/-- If no present pair is twin, all large ordinary correlations are confined
to missing pairs, of which there are at most `n * D` ordered pairs. -/
theorem ordinary_frobenius_upper_of_no_twin
    (h : MixedData G f p)
    (hnot : ∀ u v, G.Adj u v → ¬Twin G f p u v) :
    frobeniusSq (signedMatrix G f * signedMatrix G f) ≤
      (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) * (4 * ((h.D : ℝ) + h.M) - Fintype.card V)^2 +
          (h.D : ℝ) * (Fintype.card V : ℝ)^2) := by
  let N : ℝ := Fintype.card V
  let C : ℝ := 4 * ((h.D : ℝ) + h.M) - Fintype.card V
  let T := signedMatrix G f * signedMatrix G f
  have hrow (u : V) : (∑ v, (T u v)^2) ≤ N * C^2 + h.D * N^2 := by
    have hp (v : V) : (T u v)^2 ≤ C^2 + (if ¬G.Adj u v then N^2 else 0) := by
      by_cases huv : G.Adj u v
      · simp only [huv, not_true_eq_false, ite_false, add_zero]
        exact nonTwin_correlation_square_le G f p h u v (hnot u v huv)
      · simp only [huv, not_false_eq_true, ite_true]
        have hh := square_correlation_square_le G f p h u v
        have hc := sq_nonneg C
        change (T u v)^2 ≤ N^2 at hh
        linarith
    have hm : ((Finset.univ.filter fun v => ¬G.Adj u v).card : ℝ) ≤ h.D := by
      exact_mod_cast h.missing u
    calc
      (∑ v, (T u v)^2) ≤ Finset.univ.sum
          (fun v : V => C^2 + (if ¬G.Adj u v then N^2 else 0)) :=
        Finset.sum_le_sum fun v _ => hp v
      _ = N * C^2 + ((Finset.univ.filter fun v => ¬G.Adj u v).card : ℝ) * N^2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [N]
      _ ≤ N * C^2 + h.D * N^2 := by
        linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg N)]
  have hh := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset V)) => hrow u)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, C, T, frobeniusSq] using hh

/-- The previously certified normalized Frobenius margin, rescaled without
rounding to the actual finite parameters. -/
theorem mixed_scalar_gap (N D M : ℝ)
    (hN : 0 < N) (hD : 0 < D)
    (hbudget : N ≤ 4 * (D + M)) (hregion : 3 * M + 6 * D < N) :
    N * (4 * (D + M) - N)^2 + D * N^2 <
      (N - D) * (N - 2 * (D + M))^2 := by
  have hd : 0 < D / N := div_pos hD hN
  have hs : (1 : ℝ) / 4 ≤ D / N + M / N := by
    rw [← add_div]
    apply (le_div_iff₀ hN).mpr
    linarith
  have hr : M / N + 2 * (D / N) < (1 : ℝ) / 3 := by
    rw [← mul_div_assoc, ← add_div]
    apply (div_lt_iff₀ hN).mpr
    linarith
  have hp := twin_margin_gt (D / N) (M / N) hd hs hr
  have hm : 0 < (1 - D / N) * (1 - 2 * (D / N + M / N))^2 - D / N -
      (4 * (D / N + M / N) - 1)^2 :=
    lt_trans (show (0 : ℝ) < 7 * (D / N) / 4 by positivity) hp
  have hscaled := mul_pos (pow_pos hN 3) hm
  have hid : N^3 *
      ((1 - D / N) * (1 - 2 * (D / N + M / N))^2 - D / N -
        (4 * (D / N + M / N) - 1)^2) =
      (N - D) * (N - 2 * (D + M))^2 - D * N^2 - N * (4 * (D + M) - N)^2 := by
    field_simp [ne_of_gt hN]
  rw [hid] at hscaled
  linarith

/-- An actual adjacent twin pair follows from the graph hypotheses alone.
Even nonconstancy of the parity function is unnecessary for this endpoint:
if every actual edge were non-twin, its row bounds would supply the needed
density lower bound for the Frobenius contradiction. -/
theorem exists_adjacent_twin
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V) :
    ∃ u v : V, G.Adj u v ∧ Twin G f p u v := by
  classical
  have hN : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hN
  let u : V := Classical.choice inferInstance
  have hD : 0 < h.D := by
    have hm := h.missing u
    have hs : (DLP.S11Density.closedMissing G u).Nonempty := by
      exact ⟨u, DLP.S11Density.self_mem_closedMissing G u⟩
    have hp := Finset.card_pos.mpr hs
    omega
  have hdense : h.D < Fintype.card V := by omega
  have hlt : (DLP.S11Density.closedMissing G u).card < (Finset.univ : Finset V).card := by
    simpa only [Finset.card_univ] using lt_of_le_of_lt (h.missing u) hdense
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have huv : G.Adj u v := by simpa using hv
  by_contra hnone
  have hnot (x y : V) (hxy : G.Adj x y) : ¬Twin G f p x y :=
    fun ht => hnone ⟨x, y, hxy, ht⟩
  have hbudget : Fintype.card V ≤ 4 * (h.D + h.M) := by
    have hf := nonTwin_rowPart_card_le G f p h u v (hnot u v huv) false
    have ht := nonTwin_rowPart_card_le G f p h u v (hnot u v huv) true
    have hs := rowPart_card_sum G f u v
    have hc := commonNeighbors_card_lower G h u v
    omega
  have hNr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  have hDr : (0 : ℝ) < h.D := by exact_mod_cast hD
  have hbr : (Fintype.card V : ℝ) ≤ 4 * ((h.D : ℝ) + h.M) := by exact_mod_cast hbudget
  have hrr : 3 * (h.M : ℝ) + 6 * h.D < Fintype.card V := by exact_mod_cast hregion
  have hgap := mixed_scalar_gap (Fintype.card V) h.D h.M hNr hDr hbr hrr
  have hstrict := mul_lt_mul_of_pos_left hgap hNr
  have hlower := parity_frobenius_lower G f p h hregion
  have hupper := ordinary_frobenius_upper_of_no_twin G f p h hnot
  have hF := signed_frobenius_le (signedMatrix G f) (signedMatrix_symmetric G f p h) p
  have hchain :
      (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) - h.D) *
        ((Fintype.card V : ℝ) - 2 * ((h.D : ℝ) + h.M))^2) ≤
      (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) * (4 * ((h.D : ℝ) + h.M) - Fintype.card V)^2 +
          (h.D : ℝ) * (Fintype.card V : ℝ)^2) := by
    rw [← mul_assoc]
    exact hlower.trans (hF.trans hupper)
  exact (not_le_of_gt hstrict) hchain

end DLP.S10TwinExistence
