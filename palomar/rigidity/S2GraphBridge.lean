module

public import S2CouplingAdapter
public import Mathlib.Tactic

@[expose] public section

/-!
# S2: the graph produces the equality averages

The base input consists of actual graph counts: the closed missing-degree
budget, four large colour classes, and bad completion counts on present edges.
It implies the necessary mixed boundary. Equality is an additional hypothesis
only for the later rigidity and target theorems. Uniformity of any counts is
a conclusion.
-/

namespace DLP.S2GraphBridge

open scoped BigOperators
open DLP.Structural

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (colour : V → Fin 4)

abbrev ColourClass (i : Fin 4) := {v : V // colour v = i}

noncomputable def classCount (i : Fin 4) : ℝ :=
  Fintype.card (ColourClass colour i)

noncomputable def missingCount (u : V) (j : Fin 4) : ℝ :=
  ∑ v : ColourClass colour j, if ¬G.Adj u v.val then 1 else 0

noncomputable def missingMean (i j : Fin 4) : ℝ :=
  finiteMean (fun u : ColourClass colour i => missingCount G colour u.val j)

/-- Concrete graph hypotheses for the Lee mixed-boundary inequality. -/
structure LeeData where
  D : ℕ
  M : ℕ
  large : ∀ i, 2 * D < Fintype.card (ColourClass colour i)
  missing : ∀ u : V, (Finset.univ.filter fun v => ¬G.Adj u v).card ≤ D
  completion : ∀ i j (u : ColourClass colour i) (v : ColourClass colour j),
    G.Adj u.val v.val →
    (Finset.univ.filter fun w : ColourClass colour (leeCompletion i j) =>
      G.Adj u.val w.val ∧ G.Adj v.val w.val).card ≤ M

/-- Equality is imposed only after the necessary boundary has been proved. -/
structure LeeBoundaryData extends LeeData G colour where
  boundary : 2 * D + 4 * M = Fintype.card V

theorem classCount_pos (h : LeeData G colour) (i : Fin 4) :
    0 < classCount colour i := by
  have hp : 0 < Fintype.card (ColourClass colour i) := by
    have hh := h.large i
    omega
  unfold classCount
  exact_mod_cast hp

theorem class_nonempty (h : LeeData G colour) (i : Fin 4) :
    Nonempty (ColourClass colour i) :=
  Fintype.card_pos_iff.mp (by have hh := h.large i; omega)

theorem order_pos (h : LeeData G colour) :
    0 < (Fintype.card V : ℝ) := by
  have : Nonempty (ColourClass colour 0) := class_nonempty G colour h 0
  have : Nonempty V := ⟨(Classical.choice inferInstance : ColourClass colour 0).val⟩
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)

theorem sum_classCount : (∑ i, classCount colour i) = (Fintype.card V : ℝ) := by
  have hf := Fintype.sum_fiberwise colour (fun _ : V => (1 : ℝ))
  simpa [classCount] using hf

theorem missingCount_nonneg (u : V) (j : Fin 4) :
    0 ≤ missingCount G colour u j := by
  apply Finset.sum_nonneg
  intro v _
  split_ifs <;> norm_num

theorem missingCount_eq_card (u : V) (j : Fin 4) :
    missingCount G colour u j =
      ((Finset.univ.filter fun v : ColourClass colour j => ¬G.Adj u v.val).card : ℝ) := by
  exact Finset.sum_boole (fun v : ColourClass colour j => ¬G.Adj u v.val) Finset.univ

theorem sum_missingCount (u : V) :
    (∑ j, missingCount G colour u j) =
      ∑ v : V, if ¬G.Adj u v then (1 : ℝ) else 0 := by
  exact Fintype.sum_fiberwise colour (fun v : V => if ¬G.Adj u v then (1 : ℝ) else 0)

theorem sum_missingCount_le (h : LeeData G colour) (u : V) :
    (∑ j, missingCount G colour u j) ≤ h.D := by
  rw [sum_missingCount]
  have hc : ((Finset.univ.filter fun v => ¬G.Adj u v).card : ℝ) ≤ (h.D : ℝ) := by
    exact_mod_cast h.missing u
  rw [Finset.sum_boole]
  exact hc

theorem missingCount_le (h : LeeData G colour) (u : V) (j : Fin 4) :
    missingCount G colour u j ≤ h.D := by
  exact le_trans
    (Finset.single_le_sum (f := fun k => missingCount G colour u k)
      (fun k _ => missingCount_nonneg G colour u k) (Finset.mem_univ j))
    (sum_missingCount_le G colour h u)

theorem missingMean_nonneg (i j : Fin 4) : 0 ≤ missingMean G colour i j := by
  unfold missingMean finiteMean
  apply div_nonneg
  · exact Finset.sum_nonneg (fun u _ => missingCount_nonneg G colour u.val j)
  · positivity

theorem missingMean_row_budget (h : LeeData G colour) (i : Fin 4) :
    (∑ j, missingMean G colour i j) ≤ h.D := by
  have hpos : 0 < (Fintype.card (ColourClass colour i) : ℝ) := classCount_pos G colour h i
  unfold missingMean finiteMean
  rw [← Finset.sum_div, Finset.sum_comm]
  apply (div_le_iff₀ hpos).mpr
  calc
    (∑ u : ColourClass colour i, ∑ j, missingCount G colour u.val j) ≤
        ∑ _u : ColourClass colour i, (h.D : ℝ) := by
      exact Finset.sum_le_sum (fun u _ => sum_missingCount_le G colour h u.val)
    _ = (h.D : ℝ) * Fintype.card (ColourClass colour i) := by simp; ring

theorem missingMean_reciprocity (h : LeeData G colour) (i j : Fin 4) :
    classCount colour i * missingMean G colour i j =
      classCount colour j * missingMean G colour j i := by
  have hi := ne_of_gt (classCount_pos G colour h i)
  have hj := ne_of_gt (classCount_pos G colour h j)
  unfold missingMean finiteMean
  change classCount colour i * ((∑ u : ColourClass colour i, missingCount G colour u.val j) /
      classCount colour i) = classCount colour j *
    ((∑ v : ColourClass colour j, missingCount G colour v.val i) / classCount colour j)
  rw [mul_div_cancel₀ _ hi, mul_div_cancel₀ _ hj]
  unfold missingCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  simp only [G.adj_comm]

theorem completion_pair_bound (h : LeeData G colour)
    (i j : Fin 4) (u : ColourClass colour i) (v : ColourClass colour j)
    (huv : G.Adj u.val v.val) :
    classCount colour (leeCompletion i j) - h.M ≤
      missingCount G colour u.val (leeCompletion i j) +
        missingCount G colour v.val (leeCompletion i j) := by
  let k := leeCompletion i j
  have hp (w : ColourClass colour k) : (1 : ℝ) ≤
      (if ¬G.Adj u.val w.val then 1 else 0) +
      (if ¬G.Adj v.val w.val then 1 else 0) +
      (if G.Adj u.val w.val ∧ G.Adj v.val w.val then 1 else 0) := by
    by_cases hu : G.Adj u.val w.val <;> by_cases hv : G.Adj v.val w.val <;> simp [hu, hv]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (ColourClass colour k)))
    (fun w _ => hp w)
  have hb : (∑ w : ColourClass colour k,
      if G.Adj u.val w.val ∧ G.Adj v.val w.val then (1 : ℝ) else 0) ≤ h.M := by
    have hb' : ((Finset.univ.filter fun w : ColourClass colour k =>
        G.Adj u.val w.val ∧ G.Adj v.val w.val).card : ℝ) ≤ (h.M : ℝ) := by
      exact_mod_cast h.completion i j u v huv
    simpa using hb'
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hs
  change (Fintype.card (ColourClass colour k) : ℝ) ≤
    missingCount G colour u.val k + missingCount G colour v.val k + _ at hs
  change (Fintype.card (ColourClass colour k) : ℝ) - h.M ≤ _
  linarith

theorem completion_mean_bound (h : LeeData G colour) (i j : Fin 4) :
    classCount colour (leeCompletion i j) - h.M ≤
      missingMean G colour i (leeCompletion i j) +
        missingMean G colour j (leeCompletion i j) := by
  classical
  have : Nonempty (ColourClass colour i) := class_nonempty G colour h i
  let R : ColourClass colour i → ColourClass colour j → Prop := fun u v => G.Adj u.val v.val
  have hrow (u : ColourClass colour i) :
      (Finset.univ.filter fun v : ColourClass colour j => ¬R u v).card ≤ h.D := by
    have hb := missingCount_le G colour h u.val j
    rw [missingCount_eq_card] at hb
    exact_mod_cast hb
  have hcol (v : ColourClass colour j) :
      (Finset.univ.filter fun u : ColourClass colour i => ¬R u v).card ≤ h.D := by
    have hb := missingCount_le G colour h v.val i
    rw [missingCount_eq_card] at hb
    have hb' : (Finset.univ.filter fun u : ColourClass colour i => ¬G.Adj v.val u.val).card ≤ h.D := by
      exact_mod_cast hb
    simpa only [R, G.adj_comm] using hb'
  obtain ⟨q⟩ := fullSupportUniformCoupling_of_missing_bound R h.D
    (h.large i) (h.large j) hrow hcol
  exact q.mean_bound
    (fun u => missingCount G colour u.val (leeCompletion i j))
    (fun v => missingCount G colour v.val (leeCompletion i j))
    (classCount colour (leeCompletion i j) - h.M)
    (completion_pair_bound G colour h i j)

/-- The ten distinct completion inequalities and four row budgets imply the
necessary mixed boundary. No equality or uniformity hypothesis is used. -/
theorem necessary_mixed_boundary (h : LeeData G colour) :
    Fintype.card V ≤ 2 * h.D + 4 * h.M := by
  have hm := sum_classCount colour
  have r0 := missingMean_row_budget G colour h 0
  have r1 := missingMean_row_budget G colour h 1
  have r2 := missingMean_row_budget G colour h 2
  have r3 := missingMean_row_budget G colour h 3
  have p00 := completion_mean_bound G colour h 0 0
  have p11 := completion_mean_bound G colour h 1 1
  have p22 := completion_mean_bound G colour h 2 2
  have p33 := completion_mean_bound G colour h 3 3
  have p01 := completion_mean_bound G colour h 0 1
  have p02 := completion_mean_bound G colour h 0 2
  have p03 := completion_mean_bound G colour h 0 3
  have p12 := completion_mean_bound G colour h 1 2
  have p13 := completion_mean_bound G colour h 1 3
  have p23 := completion_mean_bound G colour h 2 3
  norm_num [Fin.sum_univ_succ, leeCompletion] at hm r0 r1 r2 r3 p00 p11 p22 p33 p01 p02 p03 p12 p13 p23
  have hbound : (Fintype.card V : ℝ) ≤ 2 * (h.D : ℝ) + 4 * (h.M : ℝ) := by
    linarith
  exact_mod_cast hbound

/-- The normalized matrix is built from actual class means, not postulated. -/
noncomputable def equalityAverages (h : LeeBoundaryData G colour) : EqualityAverages where
  a i := classCount colour i / Fintype.card V
  x i j := missingMean G colour i j / Fintype.card V
  d := (h.D : ℝ) / Fintype.card V
  b := (h.M : ℝ) / Fintype.card V
  d_nonneg := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  mass_sum := by
    rw [← Finset.sum_div, sum_classCount, div_self (ne_of_gt (order_pos G colour h.toLeeData))]
  large := by
    intro i
    have hi : 2 * (h.D : ℝ) < classCount colour i := by
      unfold classCount
      exact_mod_cast h.large i
    have hn := order_pos G colour h.toLeeData
    have hh := (div_lt_div_iff_of_pos_right hn).mpr hi
    simpa only [mul_div_assoc] using hh
  nonneg := fun i j => div_nonneg (missingMean_nonneg G colour i j) (Nat.cast_nonneg _)
  row_budget := by
    intro i
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (missingMean_row_budget G colour h.toLeeData i) (Nat.cast_nonneg _)
  reciprocity := by
    intro i j
    have hh := missingMean_reciprocity G colour h.toLeeData i j
    rw [div_mul_div_comm, div_mul_div_comm, hh]
  completion_bound := by
    intro i j
    have hh := div_le_div_of_nonneg_right (completion_mean_bound G colour h.toLeeData i j)
      (show 0 ≤ (Fintype.card V : ℝ) by positivity)
    simpa only [sub_div, add_div] using hh
  boundary := by
    have hh : 2 * (h.D : ℝ) + 4 * h.M = Fintype.card V := by exact_mod_cast h.boundary
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hh,
      div_self (ne_of_gt (order_pos G colour h.toLeeData))]

/-- Both averaged equality conclusions now follow from the original graph
hypotheses alone. -/
theorem balanced_and_uniform (h : LeeBoundaryData G colour) :
    (∀ i, classCount colour i / Fintype.card V = (1 / 4 : ℝ)) ∧
    (∀ i j, missingMean G colour i j / Fintype.card V =
      ((h.D : ℝ) / Fintype.card V) / 4) :=
  (equalityAverages G colour h).uniform

/-- The ordered edge count between two colour classes; the diagonal counts
each internal undirected edge twice. -/
def orderedEdgeCount (i j : Fin 4) : ℤ :=
  ∑ u : ColourClass colour i, ∑ v : ColourClass colour j,
    if G.Adj u.val v.val then 1 else 0

theorem orderedEdgeCount_add_missing (h : LeeBoundaryData G colour) (i j : Fin 4) :
    (orderedEdgeCount G colour i j : ℝ) +
        classCount colour i * missingMean G colour i j =
      classCount colour i * classCount colour j := by
  have hi := ne_of_gt (classCount_pos G colour h.toLeeData i)
  unfold missingMean finiteMean
  change (orderedEdgeCount G colour i j : ℝ) + classCount colour i *
    ((∑ u : ColourClass colour i, missingCount G colour u.val j) / classCount colour i) = _
  rw [mul_div_cancel₀ _ hi]
  unfold orderedEdgeCount missingCount
  push_cast
  rw [← Finset.sum_add_distrib]
  calc
    (∑ u : ColourClass colour i,
        ((∑ v : ColourClass colour j, if G.Adj u.val v.val then (1 : ℝ) else 0) +
          ∑ v : ColourClass colour j, if ¬G.Adj u.val v.val then (1 : ℝ) else 0)) =
        ∑ _u : ColourClass colour i, ∑ _v : ColourClass colour j, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases ha : G.Adj u.val v.val <;> simp [ha]
    _ = classCount colour i * classCount colour j := by simp [classCount]

/-- Averaged uniformity already makes all sixteen integer edge counts equal.
No pointwise regularity theorem is needed for this consequence. -/
theorem orderedEdgeCount_eq (h : LeeBoundaryData G colour) (i j : Fin 4) :
    orderedEdgeCount G colour i j = orderedEdgeCount G colour 0 0 := by
  obtain ⟨hsize, hmean⟩ := balanced_and_uniform G colour h
  have hn := ne_of_gt (order_pos G colour h.toLeeData)
  have hs (i : Fin 4) : classCount colour i = classCount colour 0 :=
    (div_left_inj' hn).mp ((hsize i).trans (hsize 0).symm)
  have hm (i j : Fin 4) : missingMean G colour i j = missingMean G colour 0 0 :=
    (div_left_inj' hn).mp ((hmean i j).trans (hmean 0 0).symm)
  have hij := orderedEdgeCount_add_missing G colour h i j
  have hzero := orderedEdgeCount_add_missing G colour h 0 0
  rw [hs i, hs j, hm i j] at hij
  have heq : (orderedEdgeCount G colour i j : ℝ) =
      (orderedEdgeCount G colour 0 0 : ℝ) := by linarith
  exact_mod_cast heq

omit [DecidableRel G.Adj] in
theorem sum_by_colour₂ (f : V → V → ℤ) :
    (∑ u : V, ∑ v : V, f u v) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ u : ColourClass colour i,
        ∑ v : ColourClass colour j, f u.val v.val := by
  rw [← Fintype.sum_fiberwise colour (fun u : V => ∑ v : V, f u v)]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ u : ColourClass colour i, ∑ v : V, f u.val v) =
        ∑ u : ColourClass colour i, ∑ j : Fin 4,
          ∑ v : ColourClass colour j, f u.val v.val := by
      apply Finset.sum_congr rfl
      intro u _
      exact (Fintype.sum_fiberwise colour (fun v : V => f u.val v)).symm
    _ = ∑ j : Fin 4, ∑ u : ColourClass colour i,
        ∑ v : ColourClass colour j, f u.val v.val := Finset.sum_comm

theorem orderedLeeTarget_by_colour :
    orderedLeeTarget G colour =
      ∑ i : Fin 4, ∑ j : Fin 4, leeWeight i j * orderedEdgeCount G colour i j := by
  unfold orderedLeeTarget
  rw [sum_by_colour₂ colour]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold orderedEdgeCount
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp [u.property, v.property, mul_ite]

theorem orderedLeeTarget_eq_eight_mul (h : LeeBoundaryData G colour) :
    orderedLeeTarget G colour = 8 * orderedEdgeCount G colour 0 0 := by
  rw [orderedLeeTarget_by_colour]
  simp_rw [orderedEdgeCount_eq G colour h]
  simp_rw [← Finset.sum_mul]
  rw [leeWeight_total]

/-- The equality case of the mixed Lee boundary has canonical target
divisible by four, derived entirely from concrete graph hypotheses. -/
theorem leeTarget_eq_four_mul [LinearOrder V] (h : LeeBoundaryData G colour) :
    leeTarget G colour = 4 * orderedEdgeCount G colour 0 0 := by
  have htwo := orderedLeeTarget_eq_two_mul G colour
  have height := orderedLeeTarget_eq_eight_mul G colour h
  omega

theorem leeTarget_mod_four [LinearOrder V] (h : LeeBoundaryData G colour) :
    (leeTarget G colour : ZMod 4) = 0 := by
  rw [leeTarget_eq_four_mul G colour h]
  push_cast
  have hfour : (4 : ZMod 4) = 0 := by decide
  rw [hfour, zero_mul]

end DLP.S2GraphBridge
