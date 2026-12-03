module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# S2: the canonical Lee target under uniform colour degrees

This file proves the graph-to-target part of the S2 equality statement.
It does **not** assume the desired target value or aggregate edge counts.
Its inputs say that the four colour classes have the same size and that
every vertex has the same number of closed non-neighbours in each colour.

The earlier implication from equality in the density bound to these
uniformity hypotheses is a separate structural obligation.
-/

@[expose] public section

namespace DLP.Structural

open scoped BigOperators

/-- Integer representatives of the canonical Lee potential. -/
def leeWeight (i j : Fin 4) : ℤ :=
  if i = 0 then if j = 0 then 2 else -1
  else if j = 0 then -1 else if i = j then 0 else 2

theorem leeWeight_symm (i j : Fin 4) : leeWeight i j = leeWeight j i := by
  fin_cases i <;> fin_cases j <;> norm_num [leeWeight]

theorem leeWeight_total : (∑ i : Fin 4, ∑ j : Fin 4, leeWeight i j) = 8 := by
  norm_num [Fin.sum_univ_succ, leeWeight]

section FiniteGraph

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (colour : V → Fin 4)

/-- Integer-valued cardinality of a colour class. -/
def colourCount (i : Fin 4) : ℤ := ∑ v : V, if colour v = i then 1 else 0

/-- Number of neighbours in a specified colour. -/
def colourDegree (u : V) (i : Fin 4) : ℤ :=
  ∑ v : V, if colour v = i ∧ G.Adj u v then 1 else 0

/-- Number of non-neighbours in a specified colour, including the vertex itself. -/
def colourMissing (u : V) (i : Fin 4) : ℤ :=
  ∑ v : V, if colour v = i ∧ ¬G.Adj u v then 1 else 0

theorem colourCount_eq_card (i : Fin 4) :
    colourCount colour i = ((Finset.univ.filter fun v => colour v = i).card : ℤ) := by
  simp [colourCount]

theorem colourDegree_eq_card (u : V) (i : Fin 4) :
    colourDegree G colour u i =
      ((Finset.univ.filter fun v => colour v = i ∧ G.Adj u v).card : ℤ) := by
  simp [colourDegree]

theorem colourMissing_eq_card (u : V) (i : Fin 4) :
    colourMissing G colour u i =
      ((Finset.univ.filter fun v => colour v = i ∧ ¬G.Adj u v).card : ℤ) := by
  simp [colourMissing]

theorem colourDegree_add_missing (u : V) (i : Fin 4) :
    colourDegree G colour u i + colourMissing G colour u i = colourCount colour i := by
  unfold colourDegree colourMissing colourCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hc : colour v = i <;> by_cases ha : G.Adj u v <;> simp [hc, ha]

theorem sum_by_colour (f : Fin 4 → ℤ) :
    (∑ v : V, f (colour v)) = ∑ i : Fin 4, f i * colourCount colour i := by
  unfold colourCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [mul_ite]

/-- Sum of the potential over all ordered adjacent pairs. -/
def orderedLeeTarget : ℤ :=
  ∑ u : V, ∑ v : V, if G.Adj u v then leeWeight (colour u) (colour v) else 0

theorem weightedDegree_by_colour (u : V) :
    (∑ v : V, if G.Adj u v then leeWeight (colour u) (colour v) else 0) =
      ∑ i : Fin 4, leeWeight (colour u) i * colourDegree G colour u i := by
  unfold colourDegree
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases ha : G.Adj u v <;> simp [ha, mul_ite]

/-- The uniform colour data determine the ordered target directly from G. -/
theorem orderedLeeTarget_of_uniform_missing (m r : ℤ)
    (hsize : ∀ i, colourCount colour i = m)
    (hmissing : ∀ u i, colourMissing G colour u i = r) :
    orderedLeeTarget G colour = 8 * m * (m - r) := by
  have hdegree (u : V) (i : Fin 4) : colourDegree G colour u i = m - r := by
    have h := colourDegree_add_missing G colour u i
    rw [hmissing, hsize] at h
    linarith
  unfold orderedLeeTarget
  simp_rw [weightedDegree_by_colour, hdegree, ← Finset.sum_mul]
  rw [sum_by_colour colour (fun i => ∑ j : Fin 4, leeWeight i j)]
  simp_rw [hsize]
  rw [← Finset.sum_mul, leeWeight_total]

section OrderedVertices

variable [LinearOrder V]

/-- The canonical target over each unordered graph edge exactly once. -/
def leeTarget : ℤ :=
  ∑ u : V, ∑ v : V,
    if u < v then if G.Adj u v then leeWeight (colour u) (colour v) else 0 else 0

theorem orderedLeeTarget_eq_two_mul :
    orderedLeeTarget G colour = 2 * leeTarget G colour := by
  let F : V → V → ℤ := fun u v =>
    if G.Adj u v then leeWeight (colour u) (colour v) else 0
  have hsymm (u v : V) : F u v = F v u := by
    dsimp [F]
    simp only [G.adj_comm u v, leeWeight_symm (colour u) (colour v)]
  have hdiag (u : V) : F u u = 0 := by simp [F]
  have hsplit (u v : V) :
      F u v = (if u < v then F u v else 0) + (if v < u then F u v else 0) := by
    rcases lt_trichotomy u v with h | h | h
    · simp [h, not_lt_of_ge (le_of_lt h)]
    · subst v
      simp [hdiag]
    · simp [h, not_lt_of_ge (le_of_lt h)]
  change (∑ u : V, ∑ v : V, F u v) =
    2 * ∑ u : V, ∑ v : V, if u < v then F u v else 0
  have hreverse :
      (∑ u : V, ∑ v : V, if v < u then F u v else 0) =
        ∑ u : V, ∑ v : V, if u < v then F u v else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [hsymm]
  calc
    (∑ u : V, ∑ v : V, F u v) =
        ∑ u : V, ∑ v : V,
          ((if u < v then F u v else 0) + (if v < u then F u v else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact hsplit u v
    _ = (∑ u : V, ∑ v : V, if u < v then F u v else 0) +
        (∑ u : V, ∑ v : V, if v < u then F u v else 0) := by
      simp_rw [Finset.sum_add_distrib]
    _ = 2 * ∑ u : V, ∑ v : V, if u < v then F u v else 0 := by
      rw [hreverse]
      ring

/-- S2 equality target: the uniform colour data imply an integer multiple of four. -/
theorem leeTarget_of_uniform_missing (m r : ℤ)
    (hsize : ∀ i, colourCount colour i = m)
    (hmissing : ∀ u i, colourMissing G colour u i = r) :
    leeTarget G colour = 4 * m * (m - r) := by
  have hordered := orderedLeeTarget_of_uniform_missing G colour m r hsize hmissing
  have htwice := orderedLeeTarget_eq_two_mul G colour
  linarith

theorem leeTarget_mod_four_of_uniform_missing (m r : ℤ)
    (hsize : ∀ i, colourCount colour i = m)
    (hmissing : ∀ u i, colourMissing G colour u i = r) :
    (leeTarget G colour : ZMod 4) = 0 := by
  rw [leeTarget_of_uniform_missing G colour m r hsize hmissing]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  rw [show (4 : ZMod 4) = 0 from by decide]
  simp

end OrderedVertices
end FiniteGraph

/-!
The coercivity step from S2, written as an exact three-variable statement.
The hypotheses are the symmetric positive-colour equations obtained there.
No spectral theorem, eigenvalue oracle, or numerical approximation is used.
-/

theorem three_colour_laplacian_rigidity
    (d a b c s12 s13 s23 : ℝ)
    (hd : d < 1 / 2)
    (h12 : s12 ≤ 1 / 2) (h13 : s13 ≤ 1 / 2) (h23 : s23 ≤ 1 / 2)
    (ha : (2 - d) * a = s12 * (a - b) + s13 * (a - c))
    (hb : (2 - d) * b = s12 * (b - a) + s23 * (b - c))
    (hc : (2 - d) * c = s13 * (c - a) + s23 * (c - b)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha' := congrArg (fun x : ℝ => x * a) ha
  have hb' := congrArg (fun x : ℝ => x * b) hb
  have hc' := congrArg (fun x : ℝ => x * c) hc
  have henergy :
      (2 - d) * (a ^ 2 + b ^ 2 + c ^ 2) =
        s12 * (a - b) ^ 2 + s13 * (a - c) ^ 2 + s23 * (b - c) ^ 2 := by
    nlinarith only [ha', hb', hc']
  have h12' := mul_le_mul_of_nonneg_right h12 (sq_nonneg (a - b))
  have h13' := mul_le_mul_of_nonneg_right h13 (sq_nonneg (a - c))
  have h23' := mul_le_mul_of_nonneg_right h23 (sq_nonneg (b - c))
  have hsum :
      (a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2 ≤
        3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith only [sq_nonneg (a + b + c)]
  have hupper :
      (2 - d) * (a ^ 2 + b ^ 2 + c ^ 2) ≤
        (3 / 2 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith only [henergy, h12', h13', h23', hsum]
  have hQnon : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  have hQ : a ^ 2 + b ^ 2 + c ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 := lt_of_le_of_ne hQnon (Ne.symm hne)
    have hprod := mul_pos (show 0 < (1 / 2 : ℝ) - d by linarith) hpos
    nlinarith only [hupper, hprod]
  constructor
  · nlinarith only [hQ, sq_nonneg b, sq_nonneg c, sq_nonneg a]
  constructor
  · nlinarith only [hQ, sq_nonneg a, sq_nonneg c, sq_nonneg b]
  · nlinarith only [hQ, sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-! Integer scalar identities used in the S11 finite lower/upper comparison. -/

theorem reciprocal_budget_saturates (D M t r : ℤ)
    (hD : D ≤ 4 * r) (hM : M ≤ (t - 2) * r)
    (hboundary : 4 * t * r ≤ 2 * D + 4 * M) :
    D = 4 * r ∧ M = (t - 2) * r := by
  constructor <;> nlinarith

theorem reciprocal_rigidity_margin (D M t r : ℤ)
    (ht : 19 ≤ t) (hr : 0 < r)
    (hD : D ≤ 4 * r) (hM : M ≤ (t - 2) * r) :
    3 * M + 6 * D < 4 * t * r := by
  have hprod : 0 < (t - 18) * r := mul_pos (by omega) hr
  nlinarith

theorem two_recolourings_target_change (t r : ℤ) :
    -2 * (4 * r * (t - 1)) + 2 * (4 * r * (t - 1) + 1) = 2 := by ring

theorem reciprocal_obstruction_excess (t r : ℤ) :
    2 * (4 * r) + 4 * ((t - 2) * r + 1) - 4 * t * r = 4 := by ring

theorem reciprocal_DLP_margin (t r : ℤ) :
    137 * (4 * t * r) - 637 * (4 * r) - 500 * ((t - 2) * r + 1) =
      4 * (r * (12 * t - 387) - 125) := by ring

end DLP.Structural
